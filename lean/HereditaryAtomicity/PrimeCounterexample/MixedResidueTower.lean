import HereditaryAtomicity.PrimeCounterexample.MixedSpecialization

/-!
# Stage-dependent reservations in the mixed tower

At the time a sheet is protected, its coordinates and roots are already
known, whereas later constant fields have yet to be chosen. The prime
schedule below therefore allows the reservation and all bounds to depend
on the current stage. The second part identifies the union of any tail
with the original field of constants and applies the residue estimates there.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedSpecialization

open Module IntermediateField
open scoped Polynomial
open HereditaryAtomicity.CharTwoCounterexample

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- Given admissible stage constructions for sufficiently large new prime
indices, iterate them while respecting every earlier reservation. The data of
each stage can include its labelled points and splitting fields. -/
theorem exists_adaptive_constant_tower [Finite k] {S : Type*}
    (field : S → IntermediateField k (AlgebraicClosure k)) (hfinite : ∀ s, FiniteDimensional k (field s))
    (s₀ : S) (reserve : ℕ → S → Finset ℕ) (bound period : ℕ → S → ℕ)
    (hp : ∀ n s, period n s ≠ 0) (valid : ℕ → S → S → Prop)
    (extendStage : ∀ n s (B : IntermediateField k (AlgebraicClosure k)), FiniteDimensional k B →
      ∀ h : field s ≤ B, let q := relativeDegree h
        bound n s < q → q.Prime → q ≡ 1 [MOD period n s] → q ∉ reserve n s →
          ∃ t : S, field t = B ∧ valid n s t) :
    ∃ (s : ℕ → S) (hC : Monotone (field ∘ s)), s 0 = s₀ ∧ ∀ n,
      valid n (s n) (s (n+1)) ∧ let q := relativeDegree (hC (Nat.le_succ n))
      bound n (s n) < q ∧ q.Prime ∧ q ≡ 1 [MOD period n (s n)] ∧ ∀ j ≤ n, q ∉ reserve j (s j) := by
  classical
  let State := S × Finset ℕ
  have step (n : ℕ) (A : State) : ∃ B : State, ∃ h : field A.1 ≤ field B.1,
      B.2 = A.2 ∪ reserve n A.1 ∧ valid n A.1 B.1 ∧ let q := relativeDegree h
      bound n A.1 < q ∧ q.Prime ∧ q ≡ 1 [MOD period n A.1] ∧ q ∉ B.2 := by
    obtain ⟨q, hlarge, hprime, hcong, havoid⟩ := exists_prime_degree_avoiding
      (period n A.1) (bound n A.1) (hp n A.1) (A.2 ∪ reserve n A.1)
    let : FiniteDimensional k (field A.1) := hfinite _
    obtain ⟨K,hK,hAK,hq⟩ := exists_next_constant_field (field A.1) q hprime.ne_zero
    obtain ⟨t,ht,hvalid⟩ := extendStage n A.1 K hK hAK (hq ▸ hlarge) (hq ▸ hprime) (hq ▸ hcong)
      (hq ▸ (fun e => havoid (Finset.mem_union_right _ e)))
    subst K
    exact ⟨(t, _), hAK, rfl, hvalid, hq ▸ hlarge, hq ▸ hprime, hq ▸ hcong, hq ▸ havoid⟩
  choose next inc book checked large prime cong avoid using step
  let stages (n : ℕ) : State := Nat.rec (s₀, ∅) next n
  let s (n : ℕ) := (stages n).1
  have hC : Monotone (field ∘ s) := monotone_nat_of_le_succ fun n => inc n (stages n)
  have cumulative : Monotone (fun n => (stages n).2) := by
    apply monotone_nat_of_le_succ
    intro n
    change (stages n).2 ⊆ (next n (stages n)).2
    rw [book]
    exact Finset.subset_union_left
  refine ⟨s, hC, rfl, fun n => ⟨checked n (stages n), large n (stages n), prime n (stages n),
    cong n (stages n), fun j hj hf => avoid n (stages n) ?_⟩⟩
  apply cumulative (Nat.succ_le_succ hj)
  change _ ∈ (next j (stages j)).2
  rw [book]
  exact Finset.mem_union_right _ hf

/-- View the future fields as extensions of the constants at the registration
stage. Their underlying elements are unchanged. -/
def constantsFrom (C : ℕ → IntermediateField k Ω) (hC : Monotone C) (j n : ℕ) :
    IntermediateField (C j) Ω :=
  extendScalars (hC (Nat.le_add_right j n))

theorem constantsFrom_mono (C : ℕ → IntermediateField k Ω) (hC : Monotone C) (j : ℕ) :
    Monotone (constantsFrom C hC j) :=
  fun _ _ h => hC (Nat.add_le_add_left h j)

/-- Taking any tail gives the identical field of final constants in the
common algebraic closure. -/
theorem restrictScalars_iSup_constantsFrom (C : ℕ → IntermediateField k Ω) (hC : Monotone C) (j : ℕ) :
    (⨆ n, constantsFrom C hC j n).restrictScalars k = ⨆ n, C n := by
  ext x
  change x ∈ (⨆ n, constantsFrom C hC j n) ↔ x ∈ ⨆ n, C n
  rw [← SetLike.mem_coe, coe_iSup_of_directed (constantsFrom_mono C hC j).directed_le,
    Set.mem_iUnion, ← SetLike.mem_coe, coe_iSup_of_directed hC.directed_le, Set.mem_iUnion]
  exact ⟨fun ⟨n, hn⟩ => ⟨j+n, hn⟩, fun ⟨n, hn⟩ => ⟨n, hC (Nat.le_add_left n j) hn⟩⟩

/-- A sheet protected at stage j has the same irreducible polynomial after
base change to the final constants, and retains its lower residue-degree
bound over the enlarged common coordinate field. Only subsequent indices
are constrained. -/
theorem preserve_from_registration (C : ℕ → IntermediateField k Ω) (hC : Monotone C) (j : ℕ)
    (J A E : IntermediateField (C j) Ω) [FiniteDimensional (C j) J]
    (hAE : A ≤ E) (hE : E ≤ J) {r : Ω} (hr : r ∈ J) {P : A[X]}
    (hm : P.Monic) (hirr : Irreducible P) (hz : Polynomial.aeval r P = 0) (cutoff : ℕ)
    (hlarge : relativeDegree hAE * cutoff < P.natDegree)
    (hstep : ∀ n ≥ j, let q := relativeDegree (hC (Nat.le_succ n))
      q.Prime ∧ q ∉ (finrank (C j) J).primeFactors) :
    let K := ⨆ n, constantsFrom C hC j n
    P.map (labelInclusion A K) = minpoly (adjoin K (A : Set Ω)) r ∧
      Irreducible (P.map (labelInclusion A K)) ∧
      (minpoly (adjoin K (A : Set Ω)) r).natDegree = P.natDegree ∧
      cutoff < (minpoly (adjoin K (E : Set Ω)) r).natDegree := by
  let U := constantsFrom C hC j
  have hmU := constantsFrom_mono C hC j
  have h0 : U 0 = ⊥ := IntermediateField.extendScalars_self (C j)
  have hU (n : ℕ) : let q := relativeDegree (hmU (Nat.le_succ n))
      q.Prime ∧ q ∉ (finrank (C j) J).primeFactors :=
    hstep (j+n) (Nat.le_add_right j n)
  have hpoly := irreducible_after_constants J A (hAE.trans hE) hr hm hirr hz U hmU h0 hU
  exact ⟨hpoly.1, hpoly.2, preserve_protected_root J A E hAE hE r hr P hm hirr hz cutoff hlarge U hmU h0 hU⟩

end HereditaryAtomicity.PrimeCounterexample.MixedSpecialization

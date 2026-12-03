import HereditaryAtomicity.CharP.FrobeniusCore
import HereditaryAtomicity.PrimeCounterexample.BalancedWildFrobenius

/-! # Reflection of Frobenius powers by a field embedding

If the image of a basis over the Frobenius subfield stays independent over
the target Frobenius subfield, comparing the coordinate at one recovers
every old element whose image is a Frobenius power.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open HereditaryAtomicity.CharP Module

variable {K L : Type*} [Field K] [Field L] (p : ℕ) [ExpChar K p] [ExpChar L p]
    (φ : K →+* L)

private theorem map_pthPower_mem {x : K} (hx : x ∈ pthPowers K p) :
    φ x ∈ pthPowers L p := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨φ y, (map_pow φ y p).symm⟩

/-- Independence of the images of a Frobenius basis containing one
reflects p-th powers. The basis may have infinitely many elements. -/
theorem mem_pthPowers_iff_of_basis_independent {ι : Type*}
    (B : Basis ι (pthPowers K p) K) (j : ι) (hj : B j = 1)
    (hind : LinearIndependent (pthPowers L p) (fun i => φ (B i))) (x : K) :
    φ x ∈ pthPowers L p ↔ x ∈ pthPowers K p := by
  classical
  refine ⟨fun hx => ?_, map_pthPower_mem p φ⟩
  let s := insert j (B.repr x).support
  have hjmem : j ∈ s := Finset.mem_insert_self _ _
  let f (i : ι) : pthPowers L p := ⟨φ (B.repr x i : K), map_pthPower_mem p φ (B.repr x i).property⟩
  let g (i : ι) : pthPowers L p := if i = j then ⟨φ x, hx⟩ else 0
  have hrepr : ∑ i ∈ s, (B.repr x i : K) * B i = x := by
    calc
      _ = ∑ i ∈ (B.repr x).support, (B.repr x i : K) * B i :=
        (Finset.sum_subset (Finset.subset_insert _ _) fun i _ hi => by
          rw [Finsupp.notMem_support_iff.mp hi]; simp).symm
      _ = x := B.linearCombination_repr x
  have hsumf : ∑ i ∈ s, f i • φ (B i) = φ x := by
    change ∑ i ∈ s, (f i : L) * φ (B i) = φ x
    simpa only [map_sum, map_mul] using congrArg φ hrepr
  have hsumg : ∑ i ∈ s, g i • φ (B i) = φ x := by
    rw [Finset.sum_eq_single j]
    · change (g j : L) * φ (B j) = φ x
      simp [g, hj]
    · intro i _ hij
      simp [g, hij]
    · exact fun h => (h hjmem).elim
  have eqj := linearIndependent_iff'ₛ.mp hind s f g (hsumf.trans hsumg.symm) j hjmem
  have hvalue : φ (B.repr x j : K) = φ x := by
    simpa [f, g] using congrArg (fun a : pthPowers L p => (a : L)) eqj
  exact φ.injective hvalue ▸ (B.repr x j).property

/-- In a one-variable source over perfect constants it suffices for a single
separating coordinate to stay outside the p-th powers of the target. -/
theorem curve_mem_pthPowers_iff_of_coordinate {k : Type*} [Field k] [PerfectField k]
    [Algebra k K] [ExpChar k p] [Algebra.EssFiniteType k K]
    (hp : p.Prime) (hdim : Algebra.trdeg k K = 1) (π : K)
    (hπ : φ π ∉ pthPowers L p) (x : K) : φ x ∈ pthPowers L p ↔ x ∈ pthPowers K p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hsource : π ∉ pthPowers K p := fun h => hπ (map_pthPower_mem p φ h)
  obtain ⟨hgen, _⟩ := finiteFunctionField_frobeniusBasis k hp hdim hsource
  let B := frobeniusBasis hp π hsource hgen
  have hi : IsIntegral (pthPowers L p) (φ π) := IsPurelyInseparable.isIntegral' _ _
  have hd : (minpoly (pthPowers L p) (φ π)).natDegree = p := by
    rw [← IntermediateField.adjoin.finrank hi]
    exact finrank_adjoin_pthPowers_of_not_mem hp hπ
  have hlin := linearIndependent_pow (K := pthPowers L p) (φ π)
  rw [hd] at hlin
  apply mem_pthPowers_iff_of_basis_independent p φ B (0 : Fin p) (by simp [B])
  simpa only [B, frobeniusBasis_apply, map_pow] using hlin

/-- An embedded local parameter with nonzero linear Laurent coefficient
prevents any primitive curve function from becoming a p-th power. -/
theorem curve_mem_laurent_pthPowers_iff {F k : Type*} [Field F] [Field k] [PerfectField k]
    [Algebra k K] [ExpChar k p] [Algebra.EssFiniteType k K] [hp : Fact p.Prime]
    [CharP F p] (ι : K →+* LaurentSeries F) (hdim : Algebra.trdeg k K = 1) (π : K)
    (hπ : (ι π).coeff 1 ≠ 0) (x : K) :
    (∃ y : LaurentSeries F, y ^ p = ι x) ↔ x ∈ pthPowers K p := by
  let : CharP (LaurentSeries F) p :=
    charP_of_injective_algebraMap (algebraMap F (LaurentSeries F)).injective p
  apply curve_mem_pthPowers_iff_of_coordinate (k := k) p ι hp.out hdim π
  rintro ⟨b, hb⟩
  apply hπ
  rw [← hb]
  apply laurent_coeff_pow_eq_zero_of_not_dvd
  intro h
  have hd : p ∣ 1 := by exact_mod_cast h
  exact hp.out.ne_one (Nat.dvd_one.mp hd)

end HereditaryAtomicity.PrimeCounterexample.BalancedCover

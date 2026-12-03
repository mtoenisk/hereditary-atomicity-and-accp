import HereditaryAtomicity.DVRBase.UniformFamilyReturn
import HereditaryAtomicity.FiniteNormalization
import HereditaryAtomicity.SeminormalLocalization
import HereditaryAtomicity.SeminormalBranches

/-! Actual finite birational conductors and normalization Jacobson return
for the selected finite branches, without a conductor for the full normalization. -/

noncomputable section
namespace HereditaryAtomicity.DVRBase

/-- Descent of Jacobson membership through an injective integral map. -/
theorem mem_jacobson_of_integral_map_mem
    {A E : Type*} [CommRing A] [CommRing E] (f : A →+* E)
    (hf : f.IsIntegral) (hinj : Function.Injective f) (x : A)
    (hx : f x ∈ (⊥ : Ideal E).jacobson) : x ∈ (⊥ : Ideal A).jacobson := by
  let : Algebra A E := f.toAlgebra
  let : Algebra.IsIntegral A E := ⟨hf⟩
  apply Ideal.mem_sInf.mpr
  rintro P ⟨_, hP⟩
  let : P.IsMaximal := hP
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := E) P
    (by change RingHom.ker f ≤ P; rw [(RingHom.injective_iff_ker_eq_bot f).mp hinj]; exact bot_le)
  have hxQ : f x ∈ Q := (sInf_le ⟨bot_le, hQ⟩ : (⊥ : Ideal E).jacobson ≤ Q) hx
  rw [← hQP]
  exact hxQ

variable {K : Type*} [Field K]

/-- The literal conductor ideal of an intermediate algebra into the source. -/
def sourceConductor (A : Subring K) (E : Subalgebra A K) : Ideal E where
  carrier := {a | ∀ b : E, (a : K) * (b : K) ∈ A}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb c
    simpa only [Subalgebra.coe_add, add_mul] using A.add_mem (ha c) (hb c)
  smul_mem' := by
    intro a b hb c
    change ((a : K) * (b : K)) * (c : K) ∈ A
    simpa only [Subalgebra.coe_mul, mul_left_comm, mul_assoc] using hb (a * c)

theorem sourceConductor_mem_source (A : Subring K) (E : Subalgebra A K)
    (x : E) (hx : x ∈ sourceConductor A E) : (x : K) ∈ A := by
  simpa only [Subalgebra.coe_one, mul_one] using hx 1

theorem sourceConductor_ne_bot (A : Subring K) [IsFractionRing A K]
    (E : Subalgebra A K) [Module.Finite A E] : sourceConductor A E ≠ ⊥ := by
  obtain ⟨c, hc0, hc⟩ := exists_nonzero_conductor_of_finite_subalgebra A K E
  have hcI : algebraMap A E c ∈ sourceConductor A E := by
    intro x
    obtain ⟨r, hr⟩ := hc x
    change (c : K) * (x : K) ∈ A
    exact hr ▸ r.property
  intro h
  have hz : algebraMap A E c = 0 := by simpa only [h, Ideal.mem_bot] using hcI
  apply hc0
  apply Subtype.ext
  exact congrArg (fun x : E => (x : K)) hz

/-- Every sufficiently large power of a Jacobson element of a finite birational
algebra lies in its actual conductor. -/
theorem exists_all_pow_mem_sourceConductor (A : Subring K) [IsFractionRing A K]
    [Ring.KrullDimLE 1 A] (E : Subalgebra A K) [Module.Finite A E]
    (x : E) (hx : x ∈ (⊥ : Ideal E).jacobson) :
    ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n → x ^ n ∈ sourceConductor A E := by
  let : Ring.KrullDimLE 1 E := krullDimLE_one_of_integral A E
  obtain ⟨N, hN, hxN⟩ := exists_pos_pow_mem_of_mem_jacobson
    (sourceConductor A E) (sourceConductor_ne_bot A E) hx
  exact ⟨N, hN, fun n hn => (sourceConductor A E).pow_mem_of_pow_mem hxN hn⟩

/-- Finite conductor return, with no finite normalization or global normalization conductor:
all sufficiently large powers of a normalization Jacobson element return to
literal source Jacobson elements. -/
theorem normalization_jacobson_eventually_pow_mem (A : Subring K)
    [IsFractionRing A K] [Ring.KrullDimLE 1 A]
    (x : integralClosure A K) (hx : x ∈ (⊥ : Ideal (integralClosure A K)).jacobson) :
    ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n → ∃ a : A,
      (a : K) = (x : K) ^ n ∧ a ∈ (⊥ : Ideal A).jacobson := by
  let E := Algebra.adjoin A {(x : K)}
  let : Module.Finite A E := Algebra.finite_adjoin_simple_of_isIntegral x.property
  have hEB : E ≤ integralClosure A K :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr x.property)
  let g : E →+* integralClosure A K := (Subalgebra.inclusion hEB).toRingHom
  have hgcomp : g.comp (algebraMap A E) = algebraMap A (integralClosure A K) := by
    ext a
    rfl
  have hg : g.IsIntegral := RingHom.IsIntegral.tower_top (algebraMap A E) g
    (hgcomp.symm ▸ Algebra.IsIntegral.isIntegral)
  have hginj : Function.Injective g := fun a b h => Subtype.ext (congrArg (fun z : integralClosure A K => (z : K)) h)
  let xE : E := ⟨(x : K), Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hxE : xE ∈ (⊥ : Ideal E).jacobson :=
    mem_jacobson_of_integral_map_mem g hg hginj xE hx
  obtain ⟨N, hN, hpow⟩ := exists_all_pow_mem_sourceConductor A E xE hxE
  refine ⟨N, hN, fun n hn => ?_⟩
  have ha : (x : K) ^ n ∈ A := sourceConductor_mem_source A E (xE ^ n) (hpow n hn)
  let a : A := ⟨(x : K) ^ n, ha⟩
  refine ⟨a, rfl, mem_jacobson_of_integral_map_mem (algebraMap A (integralClosure A K))
    Algebra.IsIntegral.isIntegral ?_ a ?_⟩
  · intro b c h
    apply Subtype.ext
    exact congrArg (fun z : integralClosure A K => (z : K)) h
  · have hpos : 0 < n := hN.trans_le hn
    have he : algebraMap A (integralClosure A K) a = x ^ n := by
      apply Subtype.ext
      rfl
    rw [he]
    exact Ideal.pow_mem_of_mem _ hx n hpos

/-- The Frobenius-exponent consequence of finite conductor return. The return itself is
characteristic-free; choosing a prime-power exponent uses only p>1. -/
theorem normalization_jacobson_exists_primePower_mem (A : Subring K)
    [IsFractionRing A K] [Ring.KrullDimLE 1 A]
    (x : integralClosure A K) (hx : x ∈ (⊥ : Ideal (integralClosure A K)).jacobson)
    (p : ℕ) (hp : 1 < p) :
    ∃ e : ℕ, ∃ a : A, (a : K) = (x : K) ^ (p ^ e) ∧
      a ∈ (⊥ : Ideal A).jacobson := by
  obtain ⟨N, _, hN⟩ := normalization_jacobson_eventually_pow_mem A x hx
  have hbound : ∀ n : ℕ, n ≤ p ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        have hpos : 0 < p ^ n := pow_pos (by omega) n
        nlinarith
  exact ⟨N, hN (p ^ N) (hbound N)⟩

end HereditaryAtomicity.DVRBase

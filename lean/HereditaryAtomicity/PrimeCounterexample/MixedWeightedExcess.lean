import HereditaryAtomicity.PrimeCounterexample.MixedProtectedSupport

/-!
# Summing the local ordinary norm estimates in every dimension

The content at an affine divisor may depend on that divisor. Its weighted
sum still bounds the leading coefficient globally. Relative norm degree
and the common dividend support then turn the DVR inequalities into the
ordinary residual inequality.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedWeightedExcess

open AffinePerfection MixedHeightOne MixedDivisorDegree MixedAffineDivisors MixedAffineFormula
open MixedProtectedSupport MixedPrincipalSize UniqueFactorizationMonoid

noncomputable section
attribute [local instance] Classical.decEq UniqueFactorizationMonoid.strongNormalizationMonoid
attribute [local instance] FractionRing.liftAlgebra

variable {ι k : Type*} [Field k] [Finite ι]
variable (A : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]

local notation "S" => Seed ι k

/-- Positive weighted sum on the protected affine divisors of a stage. -/
def sumOnZeros (f : A) : (HeightOnePoint A → ℝ) →ₗ[ℝ] ℝ := by
  classical
  let total (u : HeightOnePoint A → ℝ) : ℝ :=
    ∑ p : MixedAffineFormula.support (ι := ι) (k := k) A f,
      let hp := prime_of_normalized_factor p.val (Multiset.mem_toFinset.mp p.property)
      let q := hypersurface p.val hp
      ∑ Q : Fibre q A with f ∈ (originalPoint q Q).val.asIdeal,
        weight A p.val (originalPoint q Q) * u (originalPoint q Q)
  exact
    { toFun := total
      map_add' := fun u v => by simp [total, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [total, Finset.mul_sum, mul_left_comm] }

omit [IsNoetherianRing A] in
/-- Pointwise inequalities are only needed at the affine zeros of f. -/
theorem mono_onZeros (f : A) {u v : HeightOnePoint A → ℝ}
    (h : ∀ P, f ∈ P.val.asIdeal → u P ≤ v P) :
    sumOnZeros (ι := ι) (k := k) A f u ≤ sumOnZeros (ι := ι) (k := k) A f v := by
  classical
  unfold sumOnZeros
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro Q hQ
  apply mul_le_mul_of_nonneg_left (h _ (Finset.mem_filter.mp hQ).2)
  unfold weight
  positivity

theorem sumOnZeros_order (f z : A) :
    sumOnZeros (ι := ι) (k := k) A f (fun P => (affineOrder A P z : ℝ)) =
      protectedDegree (ι := ι) (k := k) A f z := rfl

variable (B : Type*) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra A B] [Algebra (Seed ι k) B] [IsScalarTower (Seed ι k) A B]
    [Module.Finite A B] [FaithfulSMul A B]
    [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]

local notation "M" => (Module.finrank (FractionRing A) (FractionRing B) : ℝ)

/-- The full ordinary bound, also allowing a bounded total contribution
from nonzero sheets. Each local scalar is chosen independently. -/
theorem protected_excess_with_error (f lead constant : A) (z : B) (hf : f ≠ 0)
    (hlead : lead ≠ 0) (hconstant : constant ≠ 0) (hz : z ∣ algebraMap A B f)
    (J T : ℝ) (hT : 0 ≤ T)
    (hlocal : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal → ∃ s : ℝ,
      s ≤ affineOrder A P lead ∧ (affineOrder A P (Algebra.intNorm A B z) : ℝ) - M * s ≤
        J * affineOrder A P f + T * ((affineOrder A P constant : ℝ) - s)) :
    ∃ s : ℝ, s ≤ size (ι := ι) (k := k) A lead ∧
      M * (size (ι := ι) (k := k) B z - s) ≤ J * size (ι := ι) (k := k) A f +
        T * (size (ι := ι) (k := k) A constant - s) := by
  classical
  let s (P : HeightOnePoint A) : ℝ := if h : f ∈ P.val.asIdeal then (hlocal P h).choose else 0
  let a (x : A) (P : HeightOnePoint A) : ℝ := affineOrder A P x
  let H := sumOnZeros (ι := ι) (k := k) A f
  have ha (x : A) : H (a x) = protectedDegree (ι := ι) (k := k) A f x := rfl
  have hs (P) (h : f ∈ P.val.asIdeal) : s P = (hlocal P h).choose := by simp [s, h]
  refine ⟨H s, ?_, ?_⟩
  · apply le_trans (mono_onZeros (ι := ι) (k := k) A f (u := s) (v := a lead)
        (fun P h => (hs P h).symm ▸ (hlocal P h).choose_spec.1))
    rw [ha]
    exact protectedDegree_le_size A f lead hlead
  · have hle : H (a (Algebra.intNorm A B z) - M • s) ≤ H (J • a f + T • (a constant - s)) := by
      apply mono_onZeros
      intro P h
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, a, hs P h]
        using (hlocal P h).choose_spec.2
    rw [map_sub, map_smul, map_add, map_smul, map_smul, map_sub, ha, ha, ha,
      protectedDegree_relative_norm A B f hf z hz, ← size_eq_protectedDegree A f f hf (dvd_refl f)] at hle
    have hb := protectedDegree_le_size (ι := ι) (k := k) A f constant hconstant
    simp only [smul_eq_mul] at hle
    nlinarith [mul_le_mul_of_nonneg_left hb hT]

/-- When the nonzero sheets cannot vanish, the weighted excess has only
the zero-sheet term used in the ideal-endpoint descent. -/
theorem protected_excess (f lead constant : A) (z : B) (hf : f ≠ 0)
    (hlead : lead ≠ 0) (hconstant : constant ≠ 0) (hz : z ∣ algebraMap A B f)
    (T : ℝ) (hT : 0 ≤ T)
    (hlocal : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal → ∃ s : ℝ,
      s ≤ affineOrder A P lead ∧ (affineOrder A P (Algebra.intNorm A B z) : ℝ) - M*s ≤
        T * ((affineOrder A P constant : ℝ) - s)) :
    ∃ s : ℝ, s ≤ size (ι := ι) (k := k) A lead ∧ M * (size (ι := ι) (k := k) B z - s) ≤
      T * (size (ι := ι) (k := k) A constant - s) := by
  simpa using protected_excess_with_error (ι := ι) (k := k) A B f lead constant z hf hlead hconstant hz
    0 T hT (by simpa using hlocal)

end
end HereditaryAtomicity.PrimeCounterexample.MixedWeightedExcess

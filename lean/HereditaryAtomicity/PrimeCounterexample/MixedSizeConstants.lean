import HereditaryAtomicity.PrimeCounterexample.MixedPrincipalSize
import HereditaryAtomicity.AffinePerfection.IntegralConstants

/-!
# The size-zero constants on a finite mixed stage

An affine element regular at the single divisor over the hyperplane is
integral over both complementary models of the seed field. Their
intersection is the constant field.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedSizeConstants

open AffinePerfection MixedHeightOne MixedInfinityNorm MixedDivisorDegree MixedPrincipalSize
open IsDedekindDomain CharTwoCounterexample.SmallDivisorDescent
open scoped nonZeroDivisors WithZero

noncomputable section
attribute [local instance] FractionRing.liftAlgebra

variable {ι k : Type*} [Field k] [Finite ι] [Nonempty ι]
variable (B : Type*) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Seed ι k) B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
    [Algebra k B] [IsScalarTower k (Seed ι k) B]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B)]

local notation "S" => Seed ι k
local notation "K₀" => FractionRing S
local notation "L₀" => FractionRing B
local notation "V" => BoundaryBase ι k (K := K₀)
local notation "W" => integralClosure V L₀
local notation "P" => IsDiscreteValuationRing.maximalIdeal V

local instance : FiniteDimensional K₀ L₀ := .of_isLocalization S B S⁰
local instance : IsDedekindDomain W := integralClosure.isDedekindDomain V K₀ L₀
local instance : IsFractionRing W L₀ := IsIntegralClosure.isFractionRing_of_finite_extension V K₀ L₀ W
local instance : Module.Finite V W := IsIntegralClosure.finite V K₀ L₀ W
local instance : Module.IsTorsionFree V L₀ := Module.IsTorsionFree.trans_faithfulSMul V K₀ L₀
local instance : Module.IsTorsionFree V W := IsIntegralClosure.isTorsionFree V L₀

omit [Finite ι] in
theorem isAlgebraic_of_size_zero (Q : BoundaryFibre (ι := ι) (k := k) B)
    (hunique : ∀ q : BoundaryFibre (ι := ι) (k := k) B, q = Q) (z : B)
    (hz : z ≠ 0) (hsize : size (ι := ι) (k := k) B z = 0) : IsAlgebraic k z := by
  have hzL : algebraMap B L₀ z ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L₀)).mpr hz
  have hpos : (Q.val.ramificationIdx V : ℝ) ≠ 0 := by exact_mod_cast (Q.val.ramificationIdx_pos V).ne'
  have hlog : boundaryPole B Q z = 0 := by
    rw [size_eq_boundary B Q hunique z hz] at hsize
    exact_mod_cast (mul_eq_zero.mp ((div_eq_zero_iff.mp hsize).resolve_right hpos)).resolve_left (by norm_num)
  have hreg : (above P Q).valuation L₀ (algebraMap B L₀ z) ≤ 1 := by
    have hne := ((above P Q).valuation L₀).ne_zero_iff.mpr hzL
    change ((above P Q).valuation L₀ (algebraMap B L₀ z)).log = 0 at hlog
    rw [← WithZero.exp_log hne, hlog, WithZero.exp_zero]
  have hW : algebraMap B L₀ z ∈ (algebraMap W L₀).range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro t
    have H : t.asIdeal.LiesOver (P).asIdeal := by
      have ht : (t.asIdeal.under V).IsMaximal :=
        (t.isPrime.comap (algebraMap V W)).isMaximal (Ideal.under_ne_bot V t.ne_bot)
      exact ⟨(IsLocalRing.eq_maximalIdeal ht).symm⟩
    let T : BoundaryFibre (ι := ι) (k := k) B := ⟨t.asIdeal, t.isPrime, H⟩
    have hT : t = above P Q := by
      apply HeightOneSpectrum.ext
      exact congrArg Subtype.val (hunique T)
    exact hT ▸ hreg
  obtain ⟨w,hw⟩ := hW
  have hi : IsIntegral k (algebraMap B L₀ z) := by
    refine isIntegral_of_integral_models k S V ?_ (algebraMap k K₀).injective ?_ ?_
    · intro t ht
      obtain ⟨v, hv⟩ := ht.2
      exact range_inf_degreeInfinity_le_constants ι k ⟨ht.1, hv ▸ v.property⟩
    · exact (Algebra.IsIntegral.isIntegral (R := S) z).map (IsScalarTower.toAlgHom S B L₀)
    · rw [← hw]
      exact w.property
  exact ((isIntegral_algHom_iff (IsScalarTower.toAlgHom k B L₀) (IsFractionRing.injective B L₀)).mp hi).isAlgebraic

end
end HereditaryAtomicity.PrimeCounterexample.MixedSizeConstants

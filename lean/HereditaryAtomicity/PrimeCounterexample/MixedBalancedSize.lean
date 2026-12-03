import HereditaryAtomicity.PrimeCounterexample.MixedBalancedBoundary
import HereditaryAtomicity.PrimeCounterexample.MixedSizeTower

/-! # The intrinsic affine norm floor on a mixed balanced successor -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedBalanced

open CharTwoCounterexample MixedPrincipalSize MixedInfinityNorm MixedDivisorDegree IsDedekindDomain
open CharTwoCounterexample.SmallDivisorDescent
open scoped nonZeroDivisors WithZero

attribute [local instance] FractionRing.liftAlgebra

variable {ι k : Type} [Field k] [Nonempty ι]
variable (A C : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing C] [IsDomain C] [IsIntegrallyClosed C]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra A C] [Module.Finite A C] [FaithfulSMul A C]
    [Algebra (Seed ι k) C] [Module.Finite (Seed ι k) C] [FaithfulSMul (Seed ι k) C]
    [IsScalarTower (Seed ι k) A C]
variable [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]
    [Algebra.IsSeparable (FractionRing A) (FractionRing C)]

local notation "R₀" => Seed ι k
local notation "K₀" => FractionRing R₀
local notation "K₁" => FractionRing A
local notation "K₂" => FractionRing C
local notation "V₀" => BoundaryBase ι k (K := K₀)
local notation "V₁" => integralClosure V₀ K₁
local notation "P₀" => IsDiscreteValuationRing.maximalIdeal V₀

local instance mixedSizeOldFinite : FiniteDimensional K₀ K₁ := .of_isLocalization R₀ A R₀⁰
local instance mixedSizeNewFinite : FiniteDimensional K₁ K₂ := .of_isLocalization A C A⁰
local instance mixedSizeVOld : IsDedekindDomain V₁ := integralClosure.isDedekindDomain V₀ K₀ K₁
local instance mixedSizeOldFraction : IsFractionRing V₁ K₁ := IsIntegralClosure.isFractionRing_of_finite_extension V₀ K₀ K₁ V₁
local instance mixedSizeOldIntFinite : Module.Finite V₀ V₁ := IsIntegralClosure.finite V₀ K₀ K₁ V₁
local instance mixedSizeSeedTorsion : Module.IsTorsionFree V₀ K₁ := Module.IsTorsionFree.trans_faithfulSMul V₀ K₀ K₁
local instance mixedSizeSeedClosureTorsion : Module.IsTorsionFree V₀ V₁ := IsIntegralClosure.isTorsionFree V₀ K₁
local instance (priority := 50) mixedSizeRelAlg : Algebra V₁ K₂ := ((algebraMap K₁ K₂).comp (algebraMap V₁ K₁)).toAlgebra
local instance (priority := 50) mixedSizeRelTower : IsScalarTower V₁ K₁ K₂ :=
  IsScalarTower.of_algebraMap_eq (R := V₁) (S := K₁) (A := K₂) fun _ => rfl

local notation "V₂" => integralClosure V₁ K₂

local instance mixedSizeVNew : IsDedekindDomain V₂ := integralClosure.isDedekindDomain V₁ K₁ K₂
local instance mixedSizeNewFraction : IsFractionRing V₂ K₂ := IsIntegralClosure.isFractionRing_of_finite_extension V₁ K₁ K₂ V₂
local instance mixedSizeNewIntegralFinite : Module.Finite V₁ V₂ := IsIntegralClosure.finite V₁ K₁ K₂ V₂
local instance mixedSizeOldTorsion : Module.IsTorsionFree V₁ K₂ := Module.IsTorsionFree.trans_faithfulSMul V₁ K₁ K₂
local instance mixedSizeNewTorsion : Module.IsTorsionFree V₁ V₂ :=
  (Module.isTorsionFree_iff_algebraMap_injective (R := V₁) (A := V₂)).mpr fun _ _ h =>
    ((algebraMap K₁ K₂).injective.comp (IsFractionRing.injective V₁ K₁)) (congrArg Subtype.val h)

local instance mixedSizeFaithful : FaithfulSMul V₁ V₂ :=
  (faithfulSMul_iff_algebraMap_injective V₁ V₂).mpr fun _ _ h =>
    ((algebraMap K₁ K₂).injective.comp (IsFractionRing.injective V₁ K₁)) (congrArg Subtype.val h)

set_option maxHeartbeats 600000 in
/-- The global norm size of every upper affine function is its relative
boundary order in old discrete units, scaled by the old absolute index.
The possibly inseparable relative residue degree cancels against the
field degree through the exact local degree identity. -/
theorem size_eq_relative_order (Q : BoundaryFibre (ι := ι) (k := k) A)
    (hq : ∀ q : BoundaryFibre (ι := ι) (k := k) A, q = Q)
    (r : Q.val.primesOver V₂) (hr : ∀ s : Q.val.primesOver V₂, s = r)
    (x : C) (hx : x ≠ 0) :
    size (ι := ι) (k := k) C x =
      -8 * (((FactorCover.normalizedBranchOrder V₁ K₂ (above (B := V₂) (above P₀ Q) r)
        (algebraMap C K₂ x)).untopD 0 : ℚ) : ℝ) / Q.val.ramificationIdx V₀ := by
  let v := above P₀ Q
  let w := above (B := V₂) v r
  have hx0 := (map_ne_zero_iff (algebraMap C K₂) (IsFractionRing.injective C K₂)).mpr hx
  have hpole := MixedInfinityNorm.log_norm_of_unique (V := V₁) (W := V₂) (K := K₁) (L := K₂) v r hr
    (algebraMap C K₂ x) hx0
  rw [← Algebra.algebraMap_intNorm_fractionRing] at hpole
  change boundaryPole A Q (Algebra.intNorm A C x) = _ at hpole
  have hs := MixedSizeTower.size_relative_norm (ι := ι) (k := k) A C x
  rw [size_eq_boundary A Q hq _ (Algebra.intNorm_ne_zero.mpr hx), hpole] at hs
  have : Module.Flat V₁ V₂ := (FactorCover.integralClosure_finiteFlat_degree V₁ K₁ K₂).2.2.1
  have hdeg := ramification_mul_inertia_of_unique (V := V₁) (W := V₂) (K := K₁) (L := K₂) v r hr
  rw [← hdeg, Nat.cast_mul] at hs
  push_cast at hs
  rw [FactorCover.normalizedBranchOrder_apply (above (B := V₂) (above P₀ Q) r) hx0]
  simp only [WithTop.untopD_coe, Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_natCast]
  have he : (Ideal.ramificationIdx (S := V₂) r.val V₁ : ℝ) ≠ 0 := by exact_mod_cast (Ideal.ramificationIdx_pos (S := V₂) r.val V₁).ne'
  have hf : (Ideal.inertiaDeg (S := V₂) r.val V₁ : ℝ) ≠ 0 := by exact_mod_cast (Ideal.inertiaDeg_pos (S := V₂) r.val V₁).ne'
  have h₀ : (Q.val.ramificationIdx V₀ : ℝ) ≠ 0 := by
      exact_mod_cast (Q.val.ramificationIdx_pos V₀).ne'
  apply (mul_left_cancel₀ (mul_ne_zero he hf))
  rw [← hs]
  change 8 * (_ * ((w.valuation K₂ _).log : ℝ)) / _ =
    _ * (-8 * (-((w.valuation K₂ _).log : ℝ) / (Ideal.ramificationIdx (S := V₂) r.val V₁ : ℝ)) / _)
  field_simp [he,hf,h₀]

set_option maxHeartbeats 800000 in
/-- Every element at or below the small-divisor threshold in a realized
balanced affine model comes from the old finite stage. -/
theorem mem_old_of_size_le_one {p L : ℕ} (hp : p.Prime) (hL : L.Prime) (hlarge : 6 < L)
    (Q : BoundaryFibre (ι := ι) (k := k) A)
    (hq : ∀ q : BoundaryFibre (ι := ι) (k := k) A, q = Q)
    (r : Q.val.primesOver V₂) (hr : ∀ s : Q.val.primesOver V₂, s = r)
    (f : A) (hf : f ≠ 0) (hbig : 3 ≤ size (ι := ι) (k := k) A f)
    (hsharp : SharpAt (K := K₁) (above P₀ Q) f p L (boundaryPole A Q f).toNat)
    (e : let n := BalancedCover.smallExponent p L
      FactorCover.Ring f (p*L-n) n ≃ₐ[A] C)
    (x : C) (hsmall : size (ι := ι) (k := k) C x ≤ 1) : x ∈ Set.range (algebraMap A C) := by
  classical
  by_contra hnew
  have hx : x ≠ 0 := fun hz => hnew ⟨0,(map_zero _).trans hz.symm⟩
  have hxK : algebraMap C K₂ x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective C K₂)).mpr hx
  let v := above P₀ Q
  let w := above (B := V₂) v r
  let n := BalancedCover.smallExponent p L
  let H := (boundaryPole A Q f).toNat
  let d := Q.val.ramificationIdx V₀
  have hd : 0 < d := Q.val.ramificationIdx_pos V₀
  let φ := (IsScalarTower.toAlgHom A C K₂).comp e.toAlgHom
  have hold : algebraMap C K₂ x ∉ Set.range (algebraMap A K₂) := by
    rintro ⟨a,ha⟩
    rw [IsScalarTower.algebraMap_apply A C K₂] at ha
    exact hnew ⟨a,IsFractionRing.injective C K₂ ha⟩
  have hmem : algebraMap C K₂ x ∈ Set.range φ := ⟨e.symm x, by
    change algebraMap C K₂ (e (e.symm x)) = _
    rw [e.apply_symm_apply]⟩
  let u := FactorCover.normalizedBranchOrder V₁ K₂ w
  have hu : u (algebraMap C K₂ x) ≤ ↑(-((n:ℚ)*H/(p*L))) := (hsharp (W := V₂) (E := K₂) w φ).2 ⟨_, ⟨hmem,hold⟩,rfl⟩
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (u.ne_top_iff.mpr hxK)
  rw [← ha, WithTop.coe_le_coe] at hu
  rw [size_eq_relative_order A C Q hq r hr x hx] at hsmall
  change -8 * (((u (algebraMap C K₂ x)).untopD 0 : ℚ) : ℝ)/d ≤ 1 at hsmall
  rw [← ha] at hsmall
  change -8 * (a:ℝ)/d ≤ 1 at hsmall
  rw [size_eq_boundary A Q hq f hf] at hbig
  have hdn : (0:ℝ) < d := by exact_mod_cast hd
  have hH : (0:ℤ) ≤ boundaryPole A Q f := by
    by_contra! hh
    have hneg := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (show (0:ℝ) ≤ 8 by norm_num) (show (boundaryPole A Q f:ℝ) ≤ 0 by exact_mod_cast hh.le)) hdn.le
    linarith
  have hHcast : (H:ℤ) = boundaryPole A Q f := Int.toNat_of_nonneg hH
  have hsize : (3:ℚ) ≤ 8*H/d := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    rw [← hHcast] at hbig
    push_cast at hbig
    exact hbig
  have hb := CurveSchedule.balanced_size_gt_one hp hL hlarge hsize
  have heq : (n:ℚ)*(8*H/d)/(p*L) = 8*((n:ℚ)*H/(p*L))/d := by ring
  rw [heq] at hb
  have hineq : (1:ℚ) < -8*a/d := hb.trans_le (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hineq
  push_cast at hreal
  linarith

end HereditaryAtomicity.PrimeCounterexample.MixedBalanced

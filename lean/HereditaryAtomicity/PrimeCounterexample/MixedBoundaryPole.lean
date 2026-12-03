import HereditaryAtomicity.PrimeCounterexample.MixedBalancedSize

/-! # Positive absolute boundary pole orders and their behavior under finite extensions -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonBoundary

open IsDedekindDomain MixedPrincipalSize MixedDivisorDegree MixedInfinityNorm
open scoped nonZeroDivisors WithZero
attribute [local instance] FractionRing.liftAlgebra

section Single

variable {ι k A : Type} [Field k] [Nonempty ι] [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A]
    [FaithfulSMul (Seed ι k) A] [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]

attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeVOld
    MixedBalanced.mixedSizeOldFraction MixedBalanced.mixedSizeOldIntFinite
    MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion

/-- A positive normalized size is exactly a positive discrete pole order
when the upper hyperplane has a unique point. -/
theorem positive_pole_iff (Q : BoundaryFibre (ι := ι) (k := k) A) (hq : ∀ q, q = Q)
    (z : A) (hz : z ≠ 0) :
    0 < boundaryPole A Q z ↔ 0 < size (ι := ι) (k := k) A z := by
  let V := BoundaryBase ι k (K := FractionRing (Seed ι k))
  have hd : (0 : ℝ) < Q.val.ramificationIdx V := by exact_mod_cast Q.val.ramificationIdx_pos V
  rw [size_eq_boundary A Q hq z hz, div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_left (by norm_num)]
  exact_mod_cast Iff.rfl

omit [IsIntegrallyClosed A] in
theorem ne_zero_of_positive_pole (Q : BoundaryFibre (ι := ι) (k := k) A)
    {z : A} (h : 0 < boundaryPole A Q z) : z ≠ 0 := by
  rintro rfl
  simp [boundaryPole] at h

end Single

section Equiv

variable {ι k A B : Type} [Nonempty ι] [Field k] [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
local notation "R₀" => Seed ι k
local notation "K₀" => FractionRing R₀
local notation "V₀" => BoundaryBase ι k (K := K₀)
local notation "P₀" => IsDiscreteValuationRing.maximalIdeal V₀

/-- The unique prime in the normalization of the original hyperplane
transfers to an isomorphic affine model fixing the polynomial seed. -/
theorem unique_hyperplane_of_equiv (η : A ≃ₐ[R₀] B)
    (Q : BoundaryFibre (ι := ι) (k := k) A) (hq : ∀ q, q = Q) :
    ∃ T : BoundaryFibre (ι := ι) (k := k) B, ∀ t, t = T := by
  let F := IsFractionRing.fieldEquivOfAlgEquiv K₀ (FractionRing A) (FractionRing B) η
  have hu := MixedBalanced.relative_unique_of_field_equiv (P₀).asIdeal F (by
    intro r hr t ht
    exact congrArg Subtype.val ((hq ⟨r,hr⟩).trans (hq ⟨t,ht⟩).symm))
  let V : Type := V₀
  let W := ↥(integralClosure V (FractionRing B))
  have : FaithfulSMul V W := (faithfulSMul_iff_algebraMap_injective V W).mpr fun _ _ h =>
    ((algebraMap K₀ (FractionRing B)).injective.comp (IsFractionRing.injective V K₀)) (congrArg Subtype.val h)
  obtain ⟨r,hr,hr'⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := W) (P₀).asIdeal
  exact ⟨⟨r,hr.isPrime,hr'⟩,fun t => Subtype.ext (hu t.property ⟨hr.isPrime,hr'⟩)⟩

end Equiv

variable {ι k A B : Type} [Field k] [Nonempty ι]
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] [Algebra (Seed ι k) B]
    [IsScalarTower (Seed ι k) A B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B)]

/-- The unchanged normalized size of a retained old function gives a
strictly positive new intrinsic boundary pole for that same function. -/
theorem retained_positive (Q : BoundaryFibre (ι := ι) (k := k) A) (hq : ∀ q, q = Q)
    (T : BoundaryFibre (ι := ι) (k := k) B) (ht : ∀ t, t = T)
    (a : A) (ha : 0 < boundaryPole A Q a) :
    0 < boundaryPole B T (algebraMap A B a) := by
  have hne := ne_zero_of_positive_pole Q ha
  apply (positive_pole_iff T ht _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hne)).mpr
  rw [MixedSizeTower.size_algebraMap (ι := ι) (k := k) A B a hne]
  exact (positive_pole_iff Q hq a hne).mp ha

end HereditaryAtomicity.PrimeCounterexample.MixedCommonBoundary

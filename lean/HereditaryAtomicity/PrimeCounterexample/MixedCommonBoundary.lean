import HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryDivisorBoundary
import HereditaryAtomicity.PrimeCounterexample.MixedCommonOrdinaryModel
import HereditaryAtomicity.PrimeCounterexample.MixedBoundaryPole

/-!
# Hyperplane pole growth in actual mixed affine rings

The ordinary step is applied in the intrinsic fraction field of an
embedded affine ring. All retained sizes are unchanged. The two new
sizes have the selected ratios, and both poles at the new boundary are positive.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonBoundary

open AffinePerfection IsDedekindDomain OrdinaryInfinity
open CharTwoCounterexample.SmallDivisorDescent
open MixedDivisorDegree MixedPrincipalSize MixedInfinityNorm

open scoped Polynomial nonZeroDivisors WithZero
attribute [local instance] FractionRing.liftAlgebra

section Growth

variable {ι k A B : Type} [Field k] [Nonempty ι]
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] [Algebra (Seed ι k) B]
    [IsScalarTower (Seed ι k) A B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B)]

local notation "K₀" => FractionRing (Seed ι k)
local notation "K₁" => FractionRing A
local notation "K₂" => FractionRing B
local notation "V₀" => BoundaryBase ι k (K := K₀)
local notation "P₀" => IsDiscreteValuationRing.maximalIdeal V₀

attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeNewFinite
  MixedBalanced.mixedSizeVOld MixedBalanced.mixedSizeOldFraction
  MixedBalanced.mixedSizeOldIntFinite MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion

/-- The chosen actual successor has one hyperplane prime. Its ratio and
its next endpoint have exactly the m/M and n/M fractions of the old
endpoint's normalized size, and both have positive intrinsic poles. -/
theorem ordinary_growth (Q : BoundaryFibre (ι := ι) (k := k) A) (hq : ∀ q, q = Q)
    (x y : B) (e w : A) (F : Polynomial A) {m n : ℕ} (hm : 0 < m) (hF : F.natDegree < n)
    (hprime : (m+n).Prime) (hp : 0 < boundaryPole A Q e) (hbound : m*(boundaryPole A Q e).natAbs < m+n)
    (hs : CoefficientSide ((above P₀ Q).valuation K₁) (algebraMap A K₁ e) (algebraMap A K₁ w)
      (F.map (algebraMap A K₁)) m n)
    (hxy : x*y = algebraMap A B e) (hrel : x^m+y^n+F.aeval y = algebraMap A B w)
    (hd : Module.finrank K₁ K₂ = m+n) :
    ∃ T : BoundaryFibre (ι := ι) (k := k) B, (∀ t, t = T) ∧
      ((m+n : ℕ) : ℝ)*size (ι := ι) (k := k) B y = m*size (ι := ι) (k := k) A e ∧
      ((m+n : ℕ) : ℝ)*size (ι := ι) (k := k) B x = n*size (ι := ι) (k := k) A e ∧
      0 < boundaryPole B T x ∧ 0 < boundaryPole B T y ∧
      ∀ a : A, 0 < boundaryPole A Q a → 0 < boundaryPole B T (algebraMap A B a) := by
  obtain ⟨⟨T,ht⟩,_,_,_,_,_,hy⟩ := MixedOrdinaryExcess.exists_normalized_boundary Q hq
    x y e w F hm hF hprime hp hbound hs hxy hrel hd
  have he := ne_zero_of_positive_pole Q hp
  have hxy0 : x*y ≠ 0 := hxy ▸ (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr he
  have hx0 := left_ne_zero_of_mul hxy0
  have hy0 := right_ne_zero_of_mul hxy0
  have hadd := (length (ι := ι) (k := k) B).map_mul x y hx0 hy0
  change size (ι := ι) (k := k) B (x*y) =
    size (ι := ι) (k := k) B x + size (ι := ι) (k := k) B y at hadd
  rw [hxy,MixedSizeTower.size_algebraMap (ι := ι) (k := k) A B e he] at hadd
  have hx : ((m+n : ℕ) : ℝ)*size (ι := ι) (k := k) B x = n*size (ι := ι) (k := k) A e := by
    rw [Nat.cast_add] at hy ⊢
    linear_combination -((m:ℝ)+(n:ℝ))*hadd-hy
  have hM : (0:ℝ) < ((m+n : ℕ) : ℝ) := by exact_mod_cast hprime.pos
  have ho := (positive_pole_iff Q hq e he).mp hp
  have hxpos : 0 < size (ι := ι) (k := k) B x := (mul_pos_iff_of_pos_left hM).mp (by
    rw [hx]
    exact mul_pos (show (0:ℝ) < n by exact_mod_cast Nat.zero_lt_of_lt hF) ho)
  have hypos : 0 < size (ι := ι) (k := k) B y := (mul_pos_iff_of_pos_left hM).mp (by
    rw [hy]
    exact mul_pos (show (0:ℝ) < m by exact_mod_cast hm) ho)
  exact ⟨T,ht,hy,hx,(positive_pole_iff T ht x hx0).mpr hxpos,
    (positive_pole_iff T ht y hy0).mpr hypos,retained_positive Q hq T ht⟩

end Growth

section Model

variable {ι k A B τ : Type} [Field k] [Nonempty ι] [Fintype τ]
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra (Seed ι k) B] [IsScalarTower (Seed ι k) A B] [FaithfulSMul (Seed ι k) B]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]

local notation "P₀" => IsDiscreteValuationRing.maximalIdeal (BoundaryBase ι k (K := FractionRing (Seed ι k)))

attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeVOld
  MixedBalanced.mixedSizeOldFraction MixedBalanced.mixedSizeOldIntFinite
  MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion

/-- Consume the normal open and its old-ring-linear model in one step.
The target has no prior normality, finite-rank or separability hypothesis.
The supplied coordinates are the actual solutions in this affine image. -/
theorem ordinary_step_in_model {p : ℕ} (hp : p.Prime) [CharP (FractionRing A) p]
    (Q : BoundaryFibre (ι := ι) (k := k) A) (hq : ∀ q, q = Q)
    (D : MixedOrdinarySuccessor.Data A τ) (ha : D.Admissible p) (c : Fin 4 → k)
    (hv : D.Boundary (k := k) (K := FractionRing A) (above P₀ Q))
    (hS : D.NormalStep (K := FractionRing A) (above P₀ Q) c)
    (η : D.Next c ≃ₐ[A] B) (x y : B) (hxy : x*y = algebraMap A B D.e)
    (hrel : x^D.m+y^D.n+(D.tail c).aeval y = algebraMap A B (D.b^D.N)) :
    ∃ (normal : IsIntegrallyClosed B) (free : Module.Free A B) (fin : Module.Finite A B)
      (fins : Module.Finite (Seed ι k) B) (sep : Algebra.IsSeparable (FractionRing A) (FractionRing B)),
      letI := normal
      letI := free
      letI := fin
      letI := fins
      letI := sep
      letI : Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B) :=
        .trans _ (FractionRing A) _
      Module.finrank (FractionRing A) (FractionRing B) = D.m+D.n ∧
      ∃ T : BoundaryFibre (ι := ι) (k := k) B, (∀ t, t = T) ∧
        ((D.m+D.n : ℕ) : ℝ)*size (ι := ι) (k := k) B y = D.m*size (ι := ι) (k := k) A D.e ∧
        ((D.m+D.n : ℕ) : ℝ)*size (ι := ι) (k := k) B x = D.n*size (ι := ι) (k := k) A D.e ∧
        0 < boundaryPole B T x ∧ 0 < boundaryPole B T y ∧
        ∀ a : A, 0 < boundaryPole A Q a → 0 < boundaryPole B T (algebraMap A B a) := by
  let := hS.normal
  have hnorm := IsIntegrallyClosed.of_equiv (R := D.Next c) η.toRingEquiv
  obtain ⟨hfi,hfr,_,hr,hs⟩ := MixedCommonImage.ordinary_fraction_data hp D _ c hS ha η
  have hfinite : Module.Finite (Seed ι k) B := Module.Finite.trans A B
  have : Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B) := .trans _ (FractionRing A) _
  exact ⟨hnorm,hfr,hfi,hfinite,hs,hr,ordinary_growth Q hq x y D.e (D.b^D.N) (D.tail c)
    ha.m_pos (MixedIncidence.taggedTail_natDegree_lt _ _ _ ha.six_lt ha.slot_lt)
    ha.prime hv.pole_pos hv.pole_bound (hv.side c) hxy hrel hr⟩

end Model

end HereditaryAtomicity.PrimeCounterexample.MixedCommonBoundary

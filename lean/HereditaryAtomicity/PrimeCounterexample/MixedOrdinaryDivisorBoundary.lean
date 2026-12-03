import HereditaryAtomicity.PrimeCounterexample.MixedBalancedSize
import HereditaryAtomicity.PrimeCounterexample.MixedRealizedBoundary
import HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryExcess

/-!
# The mixed ordinary boundary in the actual fraction field

The Newton side in the old boundary DVR forces a unique, totally ramified
point in the upper normalization. Its valuation gives the signed pole classes,
the coordinate size ratio and the normalized norm degree of every affine element.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryExcess

open AffinePerfection Polynomial IsDedekindDomain OrdinaryPresentation OrdinaryInfinity OrdinaryBasisSize
open CharTwoCounterexample CharTwoCounterexample.SmallDivisorDescent
open MixedPrincipalSize MixedInfinityNorm MixedDivisorDegree

open scoped Polynomial nonZeroDivisors WithZero

noncomputable section

attribute [local instance] FractionRing.liftAlgebra

variable {ι k A B : Type} [Field k] [Nonempty ι]
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] [Algebra (Seed ι k) B]
    [IsScalarTower (Seed ι k) A B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

local notation "K₀" => FractionRing (Seed ι k)
local notation "K₁" => FractionRing A
local notation "K₂" => FractionRing B
local notation "V₀" => BoundaryBase ι k (K := K₀)
local notation "V₁" => integralClosure V₀ K₁
local notation "V₂" => integralClosure V₁ K₂
local notation "P₀" => IsDiscreteValuationRing.maximalIdeal V₀

attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeNewFinite
  MixedBalanced.mixedSizeVOld MixedBalanced.mixedSizeOldFraction
  MixedBalanced.mixedSizeOldIntFinite MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion
  MixedBalanced.mixedSizeVNew MixedBalanced.mixedSizeNewFraction
  MixedBalanced.mixedSizeNewIntegralFinite MixedBalanced.mixedSizeOldTorsion
  MixedBalanced.mixedSizeNewTorsion MixedBalanced.mixedSizeFaithful

attribute [local instance 50] MixedBalanced.mixedSizeRelAlg MixedBalanced.mixedSizeRelTower

set_option maxHeartbeats 650000 in
/-- The upper affine valuation and its positive scale are derived from the
old boundary and the ordinary Newton inequalities on the actual model. -/
theorem exists_normalized_boundary (Q : BoundaryFibre (ι := ι) (k := k) A)
    (hQ : ∀ q : BoundaryFibre (ι := ι) (k := k) A, q = Q)
    (x y : B) (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hF : F.natDegree < n)
    (hprime : (m+n).Prime) (hpos : 0 < boundaryPole A Q e) (hbound : m*(boundaryPole A Q e).natAbs < m+n)
    (hside : CoefficientSide ((above P₀ Q).valuation K₁) (algebraMap A K₁ e) (algebraMap A K₁ w)
      (F.map (algebraMap A K₁)) m n)
    (hxy : x*y = algebraMap A B e) (heq : x^m + y^n + aeval y F = algebraMap A B w)
    (hdegree : Module.finrank K₁ K₂ = m+n) :
    (∃ T : BoundaryFibre (ι := ι) (k := k) B, ∀ t, t = T) ∧
    ∃ (v : Valuation B ℤᵐ⁰) (γ : ℝ), 0 < γ ∧ PoleClasses (A := A) v x y m n ∧
      (∀ z : B, z ≠ 0 → size (ι := ι) (k := k) B z = γ*(v z).log) ∧
      ((m+n : ℕ) : ℝ)*size (ι := ι) (k := k) B y = (m : ℝ)*size (ι := ι) (k := k) A e := by
  let P := above P₀ Q
  let v := P.valuation K₁
  let a := algebraMap A K₁
  let φ := IsScalarTower.toAlgHom A B K₂
  let G := F.map a
  have he : a e ≠ 0 := by
    intro hz
    change 0 < (v (a e)).log at hpos
    simp [hz] at hpos
  have hG : G.natDegree < n := natDegree_map_le.trans_lt hF
  have hcop := coprime_constant_pole_of_prime v (e := a e) hprime hm (Int.natAbs_pos.mpr hpos.ne') hbound
  have hp : φ x * φ y = algebraMap K₁ K₂ (a e) := by
    rw [← map_mul, hxy, φ.commutes, ← IsScalarTower.algebraMap_apply]
  have hr : (φ x)^m + (φ y)^n + aeval (φ y) G = algebraMap K₁ K₂ (a w) := by
    dsimp only [G, a]
    rw [aeval_map_algebraMap, aeval_algHom_apply, ← map_pow, ← map_pow, ← map_add, ← map_add,
      heq, φ.commutes, ← IsScalarTower.algebraMap_apply]
  obtain ⟨r, hram, _, huni⟩ := MixedOrdinarySuccessor.Data.full_branch_of_root P hm hG he hcop hside
    (aeval_ratioEliminant _ _ _ hp hr) hdegree.le
  have hvt := IsScalarTower.of_algebraMap_eq (R := V₀) (S := V₁) (A := K₂) fun c =>
    IsScalarTower.algebraMap_apply K₀ K₁ K₂ (algebraMap V₀ K₀ c)
  have hur : (Q.val.primesOver (integralClosure V₁ K₂)).Subsingleton := fun t ht s hs =>
    congrArg Subtype.val ((huni ⟨t,ht⟩).trans (huni ⟨s,hs⟩).symm)
  have habs := MixedBalanced.absolute_unique_of_relative (L := K₂) (P₀).asIdeal Q hQ hur
  have : FaithfulSMul V₀ (integralClosure V₀ K₂) := (faithfulSMul_iff_algebraMap_injective ..).mpr
    fun _ _ h => ((algebraMap K₀ K₂).injective.comp (IsFractionRing.injective V₀ K₀))
      (congrArg Subtype.val h)
  obtain ⟨T,hTm,hTl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := integralClosure V₀ K₂) (P₀).asIdeal
  refine ⟨⟨⟨T,hTm.isPrime,hTl⟩,fun t => Subtype.ext (habs t.property ⟨hTm.isPrime,hTl⟩)⟩, ?_⟩
  let q : HeightOneSpectrum V₂ := above (B := V₂) P r
  have : q.asIdeal.LiesOver P.asIdeal := r.property.2
  let u := q.valuation K₂
  let uB := u.comap φ.toRingHom
  have hbase (z : K₁) : u (algebraMap K₁ K₂ z) = v z ^ (m+n) :=
    valuation_restricts_of_ramificationIdx (K := K₁) (L := K₂) P q hram z
  have H := poleClasses_of_ramification (A := A) v u hprime hbase hm hG he hcop hside hp hr
  have hcoef := coordinate_values v u hprime.pos hbase hm hG he hcop hside hp hr
  have hdeg : (0 : ℝ) < ((m+n : ℕ) : ℝ) := by exact_mod_cast hprime.pos
  let : Module.Finite V₀ V₁ := IsIntegralClosure.finite V₀ K₀ K₁ V₁
  let d := Q.val.ramificationIdx V₀
  have hd : 0 < (d : ℝ) := by exact_mod_cast Q.val.ramificationIdx_pos V₀
  let γ := 8 / ((d : ℝ) * ((m+n : ℕ) : ℝ))
  have hγ : 0 < γ := div_pos (by norm_num) (mul_pos hd hdeg)
  have hs (z : B) (hz : z ≠ 0) : size (ι := ι) (k := k) B z = γ*(uB z).log := by
    have hzK := (map_ne_zero_iff _ (IsFractionRing.injective B K₂)).mpr hz
    rw [MixedBalanced.size_eq_relative_order A B Q hQ r huni z hz,
      FactorCover.normalizedBranchOrder_apply (above (B := V₂) P r) hzK]
    simp only [WithTop.untopD_coe, Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_natCast]
    change -8 * (-((uB z).log : ℝ) / (Ideal.ramificationIdx (S := V₂) r.val V₁ : ℝ)) / d =
      (8 / (d * ((m+n : ℕ) : ℝ))) * ((uB z).log : ℝ)
    rw [hram]
    field_simp [hd.ne', hdeg.ne']
  refine ⟨uB, γ, hγ, PoleClasses.comap φ u H, hs, ?_⟩
  have hy : y ≠ 0 := fun E => H.y_ne (by rw [E,map_zero,map_zero])
  have ha : algebraMap A B e ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr
    (fun h => he (by rw [h,map_zero]))
  have hlogs := congrArg WithZero.log hcoef.1
  simp only [WithZero.log_pow, Int.nsmul_eq_mul] at hlogs
  have hmaps : φ (algebraMap A B e) = algebraMap K₁ K₂ (a e) := by
    rw [φ.commutes, ← IsScalarTower.algebraMap_apply]
  have hreal : ((m+n : ℕ) : ℝ)*((uB y).log : ℝ) = (m : ℝ)*((uB (algebraMap A B e)).log : ℝ) := by
    change ((m+n : ℕ) : ℝ)*((u (φ y)).log : ℝ) = (m : ℝ)*((u (φ (algebraMap A B e))).log : ℝ)
    rw [hmaps]
    exact_mod_cast hlogs
  rw [← MixedSizeTower.size_algebraMap (ι := ι) (k := k) A B e (fun h => he (by rw [h,map_zero])), hs _ ha, hs _ hy]
  linear_combination γ*hreal

end
end HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryExcess

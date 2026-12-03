import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedDegree
import HereditaryAtomicity.PrimeCounterexample.OrdinaryInfinity

/-! # The unique geometric boundary prime of the marked seed

The equation s^ℓ = t^b-t has a single Newton side of reduced denominator
ℓ at the ordinary degree hyperplane. In the actual integral closure of its
DVR the unique point has ramification index ℓ and residue degree one.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed

open AffinePerfection CharTwoCounterexample CharTwoCounterexample.OrdinaryCover MixedDivisorDegree
open MixedPrincipalSize MixedInfinityNorm IsDedekindDomain
open scoped nonZeroDivisors WithZero IdealEndpointSeed

variable {σ k : Type*} [Field k] {ℓ b p : ℕ} [CharP k p]
local notation "R₀" => MvPolynomial (Option σ) k
local notation "R₁" => Coordinates σ k ℓ b
local notation "K₀" => FractionRing R₀
local notation "K₁" => FractionRing R₁
local notation "V₀" => BoundaryBase (Option σ) k (K := K₀)
local notation "v" => IsDiscreteValuationRing.maximalIdeal V₀
attribute [local instance] FractionRing.liftAlgebra
variable [IsDomain (Coordinates σ k ℓ b)]
  [Module.Finite (MvPolynomial (Option σ) k) (Coordinates σ k ℓ b)]
  [FaithfulSMul (MvPolynomial (Option σ) k) (Coordinates σ k ℓ b)]

/-- The fraction fields of the marked seed and its ordinary polynomial base
form a separable extension whenever ℓ is prime to the characteristic. -/
theorem coordinate_separable (hℓ : 0 < ℓ) (htame : ¬p ∣ ℓ) : Algebra.IsSeparable K₀ K₁ := by
  let : FiniteDimensional K₀ K₁ := .of_isLocalization R₀ R₁ R₀⁰
  let : CharP K₀ p := charP_of_injective_algebraMap (algebraMap k K₀).injective p
  have hdeg : Module.finrank K₀ K₁ = ℓ :=
    (IsFractionRing.finrank_eq R₀ K₀ R₁ K₁).trans (coordinate_finrank hℓ)
  refine ⟨fun z => OrdinaryInfinity.separable_of_not_dvd_natDegree
    (minpoly.irreducible (IsIntegral.of_finite K₀ z)) (fun h => htame ?_)⟩
  exact hdeg ▸ h.trans (minpoly.degree_dvd (IsIntegral.of_finite K₀ z))

theorem coordinate_boundary_prime (hℓ : 0 < ℓ) (hb : 1 < b) (hcop : b.Coprime ℓ) (htame : ¬p ∣ ℓ) :
    ∃ q : BoundaryFibre (ι := Option σ) (k := k) R₁,
      q.val.ramificationIdx V₀ = ℓ ∧ q.val.inertiaDeg V₀ = 1 ∧ ∀ t, t=q := by
  let : FiniteDimensional K₀ K₁ := .of_isLocalization R₀ R₁ R₀⁰
  let : Algebra.IsSeparable K₀ K₁ := coordinate_separable hℓ htame
  have : IsScalarTower V₀ K₀ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let t₀ : R₀ := MvPolynomial.X none
  let f : R₀ := t₀^b-t₀
  have hdeg : f.totalDegree = b := by
    change (t₀^b-t₀).totalDegree = b
    rw [sub_eq_add_neg,MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
    · exact MvPolynomial.totalDegree_X_pow _ _
    · simpa only [t₀,MvPolynomial.totalDegree_neg,MvPolynomial.totalDegree_X,MvPolynomial.totalDegree_X_pow] using hb
  have hne : f ≠ 0 := fun h => by
    rw [h,MvPolynomial.totalDegree_zero] at hdeg
    omega
  let a := algebraMap R₀ K₀ f
  have hv : (v).valuation K₀ a = WithZero.exp (b:ℤ) := by
    change (v).valuation K₀ (algebraMap R₀ K₀ f) = _
    rw [boundary_valuation_eq_degreeInfinity,degreeInfinity,Valuation.extendToLocalization_apply_map_apply,
      polynomialDegreeValuation_apply_of_ne_zero (Option σ) k hne,hdeg]
  let s₀ := algebraMap R₁ K₁ (s (Parameters σ k) ℓ b)
  have he : algebraMap K₀ K₁ a = s₀^ℓ := by
    rw [show a=algebraMap R₀ K₀ f from rfl,← IsScalarTower.algebraMap_apply R₀ K₀ K₁,
      IsScalarTower.algebraMap_apply R₀ R₁ K₁]
    change algebraMap R₁ K₁ (algebraMap R₀ R₁ (t₀^b-t₀)) = (algebraMap R₁ K₁ (s _ ℓ b))^ℓ
    rw [map_sub,map_pow,show algebraMap R₀ R₁ t₀ = t _ ℓ b from coordinate_algebraMap_X_none,
      ← relation, map_pow]
  have hpv : 0 < (v).valuation K₀ a := by rw [hv]; exact pos_iff_ne_zero.mpr WithZero.exp_ne_zero
  have hc : ℓ.Coprime ((v).valuation K₀ a).log.natAbs := by simpa only [hv,WithZero.log_exp,Int.natAbs_natCast] using hcop.symm
  apply (normalization_place_of_single_side v (∅ : Finset Unit) (fun _ => (0:K₀)) (fun _ => 0)
    hpv hc (by simp) (by simp) (by simpa using he)).2
  exact ((IsFractionRing.finrank_eq R₀ K₀ R₁ K₁).trans (coordinate_finrank hℓ)).le

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed

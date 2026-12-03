import HereditaryAtomicity.AdditiveLengthCriteria
import HereditaryAtomicity.PrimeCounterexample.MixedDivisorDegree
import HereditaryAtomicity.PrimeCounterexample.MixedInfinityNorm

/-!
# The normalized size at a single hyperplane divisor

For a finite normal separable cover of affine space the degree of the affine
norm computes the pole at the unique prime over the hyperplane, including
its possibly nontrivial arithmetic residue degree. Divide by the field
degree to use the same scale at every stage.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedPrincipalSize

open AffinePerfection MixedHeightOne MixedInfinityNorm MixedDivisorDegree
open CharTwoCounterexample.SmallDivisorDescent
open UniqueFactorizationMonoid
open scoped nonZeroDivisors WithZero

noncomputable section

attribute [local instance] FractionRing.liftAlgebra
attribute [local instance] Classical.decEq UniqueFactorizationMonoid.strongNormalizationMonoid

variable {ι k : Type*} [Field k] [Finite ι]
variable (B : Type*) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Seed ι k) B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]

local notation "S" => Seed ι k
local notation "K₀" => FractionRing S
local notation "L₀" => FractionRing B

/-- The mixed construction normalizes a seed hyperplane to size eight. -/
def size (z : B) : ℝ := 8 * (Algebra.intNorm S B z).totalDegree / Module.finrank K₀ L₀

/-- The size used for factorization lengths is additive on nonzero products. -/
def length : NonnegativeAdditiveLength B where
  degree := size (ι := ι) (k := k) B
  nonneg z _ := by unfold size; positivity
  map_mul a b ha hb := by
    have : FiniteDimensional K₀ L₀ := .of_isLocalization S B S⁰
    have hna : Algebra.intNorm S B a ≠ 0 := Algebra.intNorm_ne_zero.mpr ha
    have hnb : Algebra.intNorm S B b ≠ 0 := Algebra.intNorm_ne_zero.mpr hb
    simp only [size, map_mul, MvPolynomial.totalDegree_mul_of_isDomain hna hnb, Nat.cast_add]
    ring

/-- Every affine zero contributes its hypersurface degree and arithmetic
residue degree, in the common seed normalization. -/
theorem size_eq_affine_divisor [Algebra.IsSeparable K₀ L₀] (z : B) (hz : z ≠ 0) :
    let f := Algebra.intNorm S B z
    size (ι := ι) (k := k) B z = ∑ p : (normalizedFactors f).toFinset,
      (8 / (Module.finrank K₀ L₀ : ℝ)) *
        contribution B p.val (prime_of_normalized_factor p.val (Multiset.mem_toFinset.mp p.property)) z := by
  dsimp only [size]
  rw [← Finset.mul_sum]
  have h := norm_totalDegree_eq_affine_divisor (ι := ι) (k := k) B z hz
  have h' := congrArg (fun n : ℤ => (n : ℝ)) h
  push_cast at h'
  rw [h']
  ring

omit [Finite ι] in
/-- A positive size in a fixed stage has a discrete lower bound. -/
theorem cutoff_floor (z : B) (hz : 0 < size (ι := ι) (k := k) B z) :
    8 / (Module.finrank K₀ L₀ : ℝ) ≤ size (ι := ι) (k := k) B z := by
  have : FiniteDimensional K₀ L₀ := .of_isLocalization S B S⁰
  have hd : (0 : ℝ) < Module.finrank K₀ L₀ := by exact_mod_cast Module.finrank_pos (R := K₀) (M := L₀)
  have hdeg : (Algebra.intNorm S B z).totalDegree ≠ 0 := by
    intro he
    simp [size, he] at hz
  have hpos : (1 : ℝ) ≤ (Algebra.intNorm S B z).totalDegree := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hdeg
  unfold size
  exact (div_le_div_iff_of_pos_right hd).mpr (by linarith)

omit [Finite ι] in
/-- A nonzero nonunit contributes positive affine size. -/
theorem size_pos_of_nonunit (z : B) (hz : z ≠ 0) (hu : ¬IsUnit z) :
    0 < size (ι := ι) (k := k) B z := by
  have : FiniteDimensional K₀ L₀ := .of_isLocalization S B S⁰
  have hn := (Algebra.intNorm_ne_zero (A := S) (B := B)).mpr hz
  have hd : (Algebra.intNorm S B z).totalDegree ≠ 0 := by
    intro h
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h
    have hcoeff : (Algebra.intNorm S B z).coeff 0 ≠ 0 := fun e => hn (by simpa [e] using hc)
    have hunit := (isUnit_iff_ne_zero.mpr hcoeff).map (MvPolynomial.C (σ := ι))
    rw [← hc] at hunit
    exact hu (isUnit_of_dvd_unit (Algebra.dvd_algebraMap_intNorm_self S B z) (hunit.map (algebraMap S B)))
  have hd' : (0 : ℝ) < (Algebra.intNorm S B z).totalDegree := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hL : (0 : ℝ) < Module.finrank K₀ L₀ := by exact_mod_cast Module.finrank_pos (R := K₀) (M := L₀)
  exact div_pos (mul_pos (by norm_num) hd') hL

variable [Nonempty ι]
local notation "V" => BoundaryBase ι k (K := K₀)
local notation "W" => integralClosure V L₀
local notation "P" => IsDiscreteValuationRing.maximalIdeal V

variable [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B)]

/-- The primes of the finite normalization over the generic point of the
hyperplane at infinity. -/
abbrev BoundaryFibre := (P).asIdeal.primesOver W

local instance : FiniteDimensional K₀ L₀ := .of_isLocalization S B S⁰
local instance : IsDedekindDomain W := integralClosure.isDedekindDomain V K₀ L₀
local instance : IsFractionRing W L₀ := IsIntegralClosure.isFractionRing_of_finite_extension V K₀ L₀ W
local instance : Module.Finite V W := IsIntegralClosure.finite V K₀ L₀ W
local instance : Module.IsTorsionFree V L₀ := Module.IsTorsionFree.trans_faithfulSMul V K₀ L₀
local instance : Module.IsTorsionFree V W := IsIntegralClosure.isTorsionFree V L₀

/-- The normalized pole order in the upper boundary DVR. -/
def boundaryPole (Q : BoundaryFibre (ι := ι) (k := k) B) (z : B) : ℤ :=
  (((above P Q).valuation L₀) (algebraMap B L₀ z)).log

omit [Finite ι] in
/-- Degree of the actual global affine norm equals the upper pole order
times the arithmetic residue degree of the unique boundary. -/
theorem norm_degree_eq_boundary (Q : BoundaryFibre (ι := ι) (k := k) B)
    (hunique : ∀ q : BoundaryFibre (ι := ι) (k := k) B, q = Q) (z : B) (hz : z ≠ 0) :
    ((Algebra.intNorm S B z).totalDegree : ℤ) = Q.val.inertiaDeg V * boundaryPole B Q z := by
  have h := log_norm_of_unique (K := K₀) P Q hunique (algebraMap B L₀ z)
    ((map_ne_zero_iff _ (IsFractionRing.injective B L₀)).mpr hz)
  have hn := Algebra.algebraMap_intNorm_fractionRing (A := S) (B := B) z
  have hv : degreeInfinity ι k (algebraMap S K₀ (Algebra.intNorm S B z)) =
      WithZero.exp ((Algebra.intNorm S B z).totalDegree : ℤ) := by
    rw [degreeInfinity, Valuation.extendToLocalization_apply_map_apply]
    exact polynomialDegreeValuation_apply_of_ne_zero ι k (Algebra.intNorm_ne_zero.mpr hz)
  calc
    _ = ((degreeInfinity ι k) (algebraMap S K₀ (Algebra.intNorm S B z))).log := by
      rw [hv, WithZero.log_exp]
    _ = _ := by
      have he := congrArg (fun v : Valuation K₀ ℤᵐ⁰ => (v (algebraMap S K₀ (Algebra.intNorm S B z))).log)
        (boundary_valuation_eq_degreeInfinity (K := K₀) ι k).symm
      exact he.trans ((congrArg (fun a : K₀ => ((P).valuation K₀ a).log) hn).trans h)

omit [Finite ι] in
/-- The manuscript's normalized unique-boundary pole expressed in seed units. -/
theorem size_eq_boundary (Q : BoundaryFibre (ι := ι) (k := k) B)
    (hunique : ∀ q : BoundaryFibre (ι := ι) (k := k) B, q = Q) (z : B) (hz : z ≠ 0) :
    size (ι := ι) (k := k) B z = 8 * boundaryPole B Q z / Q.val.ramificationIdx V := by
  have : Module.Free V W := IsIntegralClosure.module_free V K₀ L₀ W
  have hdeg := norm_degree_eq_boundary B Q hunique z hz
  have hdegree := ramification_mul_inertia_of_unique (K := K₀) (L := L₀) P Q hunique
  have hf : (Q.val.inertiaDeg V : ℝ) ≠ 0 := by exact_mod_cast (Q.val.inertiaDeg_pos V).ne'
  have h' := congrArg (fun t : ℤ => (t : ℝ)) hdeg
  push_cast at h'
  unfold size
  rw [h', ← hdegree, Nat.cast_mul]
  field_simp

end
end HereditaryAtomicity.PrimeCounterexample.MixedPrincipalSize

import HereditaryAtomicity.PrimeCounterexample.FixedCurveEndpointConclusion
import HereditaryAtomicity.PrimeCounterexample.MixedAllRanksExamples
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointPositiveDimensionExamples
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointExample
import HereditaryAtomicity.PrimeCounterexample.NonnormalCounterexample

/-! # Five witnesses in prime characteristic -/

noncomputable section
namespace PrimeCharacteristicExamples

open HereditaryAtomicity.PrimeCounterexample Factorization
open scoped MixedPrimeAlgebra Classical nonZeroDivisors

private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The fixed-field curve contains the displayed strictly ascending chain. -/
def FixedCurve (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (D : Subalgebra (CurveSeed.Ring p) (CurveSchedule.CommonField p)) (e : ℕ → D),
    ringKrullDim D = 1 ∧ IsIntegrallyClosed D ∧ IsHereditarilyAtomic D ∧ IsWeakACCP D ∧
    ¬ WfDvdMonoid D ∧ StrictMono (fun i => Ideal.span ({e i} : Set D)) ∧
    ∀ S : Subring D, ¬ WfDvdMonoid S → ∀ x : D, ∃ n : ℕ, x ^ (p ^ n) ∈ S

theorem fixedCurve (p : ℕ) [Fact p.Prime] : FixedCurve p := by
  obtain ⟨D, e, y, h, _⟩ := exists_fixedFieldCurve_with_endpointConclusion p
  let : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
  let : Algebra (ZMod p) D := ZMod.algebra D p
  exact ⟨D, e, h.dimension, h.normal, h.hereditarilyAtomic, h.weakACCP,
    h.not_accp, h.strict, h.frobeniusReturn⟩

example : FixedCurve 2 := fixedCurve 2

/-- Krull dimension and absolute transcendence degree have the same prescribed value. -/
def Dimensions (p r : ℕ) (D : Type) [CommRing D] [IsDomain D] [CharP D p] : Prop :=
  ringKrullDim D = r ∧ Algebra.trdeg (ZMod p) (FractionRing D) = r

open MixedGeometricSeed MixedAdaptiveTower

private abbrev PolynomialAmbient (p r : ℕ) [Fact p.Prime] :=
  Ambient (Fin ((r - 1) + 1)) (ConstantClosure p)

/-- The Frobenius-power assertion concerns every subring failing ACCP. -/
def OneEndpoint (p r : ℕ) [Fact p.Prime] : Prop :=
  ∃ (D : Subring (PolynomialAmbient p r)) (e : ℕ → D) (_ : CharP D p),
    Dimensions p r D ∧ IsIntegrallyClosed D ∧ IsHereditarilyAtomic D ∧ IsWeakACCP D ∧
    ¬ WfDvdMonoid D ∧ StrictMono (fun i => Ideal.span ({e i} : Set D)) ∧
    ∀ S : Subring D, ¬ WfDvdMonoid S → ∀ x : D, ∃ n : ℕ, x ^ (p ^ n) ∈ S

theorem oneEndpoint (p r : ℕ) [Fact p.Prime] (hr : 0 < r) : OneEndpoint p r := by
  obtain ⟨D, e, K, coeff, hp, h, normal, _⟩ :=
    PolynomialSeed.exists_positive_dimension_example.{0} p r hr
  exact ⟨D, e, hp, ⟨h.dimension, h.trdeg⟩, normal, h.hereditary, h.weakACCP,
    h.nonACCP, h.chain, h.powers⟩

example : OneEndpoint 2 1 := oneEndpoint 2 1 (by decide)
example : OneEndpoint 3 2 := oneEndpoint 3 2 (by decide)

section NormalSubrings

variable (p : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "U" => Ambient (Fin (0 + 1)) Ω
local instance : Algebra Ω U := (PolynomialSeed.constantsMap p 0).toAlgebra
local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p
local notation "D" => PolynomialSeed.PositiveDimension.selectedFairRing p 0

/-- On the selected mixed curve the Frobenius exponent is unique for normal subrings failing ACCP. -/
example (S : Subring D) [IsIntegrallyClosed S] :
    IsWeakACCP S ∧ (¬ WfDvdMonoid S ↔ ∃! b : ℕ, S = (iterateFrobenius D p b).range) :=
  PolynomialSeed.selected_mixed_curve_normal_subrings p S

end NormalSubrings

/-- Both coprime endpoints start strict chains in the same strongly atomic domain. -/
def TwoEndpoints (p r : ℕ) [Fact p.Prime] : Prop :=
  ∃ (D : Subring (PolynomialAmbient p r)) (z w : D) (_ : CharP D p),
    Dimensions p r D ∧ IsIntegrallyClosed D ∧ IsHereditarilyAtomic D ∧
    IsStronglyAtomicDomain D ∧ ¬ IsWeakACCP D ∧ w = z - 1 ∧
    IsCoprime z w ∧ HasStrictPrincipalIdealChainAt z ∧ HasStrictPrincipalIdealChainAt w

theorem twoEndpoints (p r : ℕ) [Fact p.Prime] (hr : 0 < r) : TwoEndpoints p r := by
  obtain ⟨D, z, w, _, shift, coprime, left, right, dim, trdeg, hp, normal,
    hereditary, _, strong, weak⟩ :=
    TwoEndpointTower.Adaptive.PolynomialSeed.exists_positive_dimension_two_endpoint_example p r hr
  exact ⟨D, z, w, hp, ⟨dim, trdeg⟩, normal, hereditary, strong, weak,
    shift, coprime, left, right⟩

example : TwoEndpoints 3 1 := twoEndpoints 3 1 (by decide)
example : TwoEndpoints 2 2 := twoEndpoints 2 2 (by decide)

/-- The maximal-common-divisor obstruction is for the actual generators of the ideal. -/
def MarkedIdeal (p r : ℕ) [Fact p.Prime] : Prop :=
  ∃ (D : Subring (IdealEndpointAdaptiveTower.MarkedSeed.U p (r - 1))) (_ : CharP D p),
    Dimensions p r D ∧ IsIntegrallyClosed D ∧ IsHereditarilyAtomic D ∧
    ¬ IsStronglyAtomicDomain D ∧ ¬ IsWeakACCP D ∧
    ∃ t s : D, t ≠ 0 ∧ s ≠ 0 ∧ (Ideal.span {t, s} : Ideal D).IsRadical ∧
      IsUnit ((Ideal.span {t, s} : Ideal D) : FractionalIdeal D⁰ (FractionRing D)) ∧
      ∀ z, ¬ IsMaximalCommonDivisor ({t, s} : Finset D) z

theorem markedIdeal (p r : ℕ) [Fact p.Prime] (hr : 0 < r) : MarkedIdeal p r := by
  obtain ⟨D, _, _, t, s, _, hp, normal, hereditary, dim, trdeg, radical, invertible,
    bad, noMCD, strong, weak, _⟩ :=
    IdealEndpointAdaptiveTower.MarkedSeed.exists_normal_hereditarilyAtomic_no_maximal_common_divisor
      p (r - 1)
  have rank : r - 1 + 1 = r := by omega
  refine ⟨D, hp, ⟨?_, ?_⟩, normal, hereditary, strong, weak,
    t, s, bad.1, bad.2.1, radical, invertible, noMCD⟩
  · exact dim.trans (congrArg (fun d : ℕ => (d : WithBot ℕ∞)) rank)
  · exact trdeg.trans (congrArg (fun d : ℕ => (d : Cardinal)) rank)

example : MarkedIdeal 2 1 := markedIdeal 2 1 (by decide)
example : MarkedIdeal 3 2 := markedIdeal 3 2 (by decide)

section Nonnormal

open CommonDivisorCover HereditaryAtomicity.CharTwoCounterexample.StageUnion Polynomial
attribute [local instance] Polynomial.algebra rationalMap rationalAmbient rationalTriangle
  polynomialAmbient polynomialTriangle geometricPolynomialAmbient geometricPolynomialTriangle

private abbrev CurveAmbient (p : ℕ) [Fact p.Prime] :=
  AlgebraicClosure (RatFunc (AlgebraicClosure (ZMod p)))

/-- Every subring of this nonnormal curve has weak ACCP. The explicit chain is in the curve. -/
def NonnormalCurve (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (D : Subring (CurveAmbient p)) (_ : CharP D p),
    Dimensions p 1 D ∧ ¬ IsIntegrallyClosed D ∧ IsHereditarilyWeakACCP D ∧
    ¬ WfDvdMonoid D ∧ PerfectRing (FractionRing D) p ∧ Countable (FractionRing D) ∧
    (∃ e : ℕ → D, StrictMono (fun i => Ideal.span ({e i} : Set D))) ∧
    ∀ T : Subring (CurveAmbient p), T ≤ D → ¬ WfDvdMonoid T →
      ∀ a : D, ∃ n : ℕ, (a : CurveAmbient p) ^ (p ^ n) ∈ T

theorem nonnormalCurve (p : ℕ) [Fact p.Prime] : NonnormalCurve p := by
  obtain ⟨A, _, e, _, _, _, _, hereditary, nonACCP, chain, perfect, nonnormal,
    dim, trdeg, countable, returned⟩ := exists_nonnormal_hereditary_weakACCP p
  refine ⟨(ring A).toSubring, (ring A).val.toRingHom.charP Subtype.val_injective p,
    ⟨dim, ?_⟩, nonnormal, hereditary, nonACCP, perfect, countable, ⟨e, chain⟩, returned⟩
  convert! trdeg using 2
  exact Subsingleton.elim _ _

example : NonnormalCurve 2 := nonnormalCurve 2
example : NonnormalCurve 3 := nonnormalCurve 3

end Nonnormal
end PrimeCharacteristicExamples

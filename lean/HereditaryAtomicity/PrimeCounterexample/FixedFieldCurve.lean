import HereditaryAtomicity.PrimeCounterexample.CurveUnionConstants
import HereditaryAtomicity.PrimeCounterexample.ReturnConsequences

/-! # The fixed-prime-field counterexample and its strict-chain subrings -/

namespace HereditaryAtomicity.PrimeCounterexample

open Factorization

/-- Properties of a single affine curve and its two marked sequences.
The coordinate of the polynomial seed is the first element of the chain. -/
structure FixedFieldCurve (p : ℕ) [Fact p.Prime] (D : Type*) [CommRing D] [IsDomain D]
    [CharP D p] [Algebra (ZMod p) D] [Algebra (CurveSeed.Ring p) D]
    [Algebra (ZMod p) (FractionRing D)] (e y : ℕ → D) : Prop where
  normal : IsIntegrallyClosed D
  integral : Algebra.IsIntegral (CurveSeed.Ring p) D
  coordinate : e 0 = algebraMap (CurveSeed.Ring p) D (CurveSeed.endpoint p)
  transcendental : Transcendental (ZMod p) (e 0)
  dimension : ringKrullDim D = 1
  trdeg : Algebra.trdeg (ZMod p) (FractionRing D) = 1
  constants : FunctionField.IsFullConstantField (ZMod p) (FractionRing D)
  units : ∀ x : D, IsUnit x ↔ ∃ c : ZMod p, c ≠ 0 ∧ x = algebraMap (ZMod p) D c
  hereditarilyAtomic : IsHereditarilyAtomic D
  weakACCP : IsWeakACCP D
  nonzeroNonunits : ∀ i, (e i ≠ 0 ∧ ¬ IsUnit (e i)) ∧ (y i ≠ 0 ∧ ¬ IsUnit (y i))
  recurrence : ∀ i, e i = e (i+1) * y i
  strict : StrictMono (fun i => Ideal.span {e i})
  not_accp : ¬ WfDvdMonoid D
  frobeniusReturn : ∀ S : Subring D, ¬ WfDvdMonoid S → ∀ x : D, ∃ n : ℕ, x ^ (p ^ n) ∈ S
  normalSubrings : ∀ S : Subring D, IsIntegrallyClosed S → IsWeakACCP S ∧
    (¬ WfDvdMonoid S → ∃ b : ℕ, S = (iterateFrobenius D p b).range)

universe u

variable {p : ℕ} [Fact p.Prime] {D : Type u} [CommRing D] [IsDomain D] [CharP D p]
    [Algebra (ZMod p) D] [Algebra (CurveSeed.Ring p) D] [Algebra (ZMod p) (FractionRing D)]
    {e y : ℕ → D}

attribute [local instance] FractionRing.liftAlgebra

/-- The return exponents imply integrality and purely inseparable fraction
fields, and fix both dimensions of every non-ACCP subring. -/
theorem FixedFieldCurve.subring_invariants (H : FixedFieldCurve p D e y)
    (S : Subring D) [Algebra (ZMod p) (FractionRing S)] (hS : ¬ WfDvdMonoid S) :
    Algebra.IsIntegral S D ∧ IsPurelyInseparable (FractionRing S) (FractionRing D) ∧
      IsHomeomorph (PrimeSpectrum.comap S.subtype) ∧ ringKrullDim S = 1 ∧
      Algebra.trdeg (ZMod p) (FractionRing S) = 1 := by
  let h := H.frobeniusReturn S hS
  exact ⟨isIntegral_of_elementwise_return S h, isPurelyInseparable_fractionRing_of_elementwise_return S h,
    isHomeomorph_comap_of_elementwise_return S h, (ringKrullDim_eq_of_elementwise_return S h).trans H.dimension,
    (trdeg_fractionRing_eq_of_elementwise_return S h).trans H.trdeg⟩

open AlgebraicGeometry CategoryTheory in
/-- The map on spectra of a non-ACCP subring stays a homeomorphism after
every base change, including base change to a nonreduced scheme. -/
theorem FixedFieldCurve.subring_pullback_homeomorphism (H : FixedFieldCurve p D e y)
    (S : Subring D) (hS : ¬ WfDvdMonoid S) {Y : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of S)) :
    IsHomeomorph (Limits.pullback.snd (Spec.map (CommRingCat.ofHom S.subtype)) g) :=
  isHomeomorph_pullback_of_elementwise_return S (H.frobeniusReturn S hS) g

end HereditaryAtomicity.PrimeCounterexample

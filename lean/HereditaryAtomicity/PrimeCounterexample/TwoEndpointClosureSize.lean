import HereditaryAtomicity.PrimeCounterexample.TwoEndpointScalarDescent
import HereditaryAtomicity.PrimeCounterexample.MixedEndpointSize
import HereditaryAtomicity.PrimeCounterexample.MixedRoundBlocks

/-! # Restricting the normalized geometric size and its divisor bounds to the arithmetic union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

open MixedAdaptiveTower CharTwoCounterexample StageUnion MixedPrincipalSize MixedDivisorDegree MixedPoints
open scoped TensorProduct WithZero
attribute [local instance] FractionRing.liftAlgebra

variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {eligible : (i : ℕ) → Adaptive.State p S i → U → Prop}
    (V : History u eligible)
variable {ι : Type} [Algebra (Seed ι (ConstantClosure p)) U]
    (G : ℕ →o Subalgebra (Seed ι (ConstantClosure p)) U)
    (old : ∀ i, (V.stage i).A ≤ (G (2*i)).toSubring)

include old in
/-- The geometric stages may contain constants absent from the arithmetic
union. The arithmetic inclusion into their union fixes every stage element. -/
theorem unionSubring_le : V.run.domain.toSubring ≤ (ring G).toSubring := by
  intro x hx
  obtain ⟨i,h⟩ := (mem_ring V.run.rings).mp hx
  exact (mem_ring G).mpr ⟨2*i,old i h⟩

def toClosure : V.run.domain →+* ring G := Subring.inclusion (V.unionSubring_le G old)

theorem toClosure_injective : Function.Injective (V.toClosure G old) :=
  Subring.inclusion_injective (V.unionSubring_le G old)

variable [∀ i, IsIntegrallyClosed (G i)] [∀ i, Module.Finite (Seed ι (ConstantClosure p)) (G i)]
    [∀ i, FaithfulSMul (Seed ι (ConstantClosure p)) (G i)]

private def pullbackLength {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    (f : A →+* B) (hf : Function.Injective f) (length : NonnegativeAdditiveLength B) :
    NonnegativeAdditiveLength A where
  degree a := length.degree (f a)
  nonneg _ h := length.nonneg _ ((map_ne_zero_iff f hf).mpr h)
  map_mul a b ha hb := (congrArg length.degree (map_mul f a b)).trans
    (length.map_mul _ _ ((map_ne_zero_iff f hf).mpr ha) ((map_ne_zero_iff f hf).mpr hb))

def closureLength : NonnegativeAdditiveLength V.run.domain :=
  pullbackLength (V.toClosure G old) (V.toClosure_injective G old) (MixedUnionSize.length G)

theorem closureLength_in_stage (i : ℕ) (a : (V.stage i).A) :
    (V.closureLength G old).degree (V.run.inc i a) =
      size (ι := ι) (k := ConstantClosure p) (G (2*i)) ⟨a,old i a.property⟩ := by
  change (MixedUnionSize.length G).degree (V.toClosure G old (V.run.inc i a)) = _
  rw [show V.toClosure G old (V.run.inc i a) = inclusion G (2*i) ⟨a,old i a.property⟩
    from Subtype.ext rfl, MixedUnionSize.length_inclusion]

local instance closureFractionAlgebra (i : ℕ) : Algebra (FractionRing (Seed ι (ConstantClosure p))) (FractionRing (G i)) :=
  FractionRing.liftAlgebra (Seed ι (ConstantClosure p)) (FractionRing (G i))

variable [Nonempty ι] [∀ i, Algebra (ConstantClosure p) (G i)] [∀ i, IsScalarTower (ConstantClosure p) (Seed ι (ConstantClosure p)) (G i)]
    [∀ i, Algebra.IsSeparable (FractionRing (Seed ι (ConstantClosure p))) (FractionRing (G i))]
    [Algebra (ConstantClosure p) (ring G)] [IsScalarTower (ConstantClosure p) (Seed ι (ConstantClosure p)) (ring G)]
    (hboundary : ∀ i, ∃ q : BoundaryFibre (ι := ι) (k := (ConstantClosure p)) (G i), ∀ z, z=q)

include hboundary in
theorem closureLength_zero [Algebra (ZMod p) V.run.domain] (x : V.run.domain) (hx : x ≠ 0)
    (h : (V.closureLength G old).degree x = 0) : IsIntegral (ZMod p) x := by
  let : Algebra (ZMod p) (ring G) := ((algebraMap (ConstantClosure p) (ring G)).comp (algebraMap (ZMod p) (ConstantClosure p))).toAlgebra
  let g : V.run.domain →ₐ[ZMod p] ring G :=
    ⟨V.toClosure G old,fun z => RingHom.congr_fun (Subsingleton.elim
      ((V.toClosure G old).comp (algebraMap (ZMod p) V.run.domain)) (algebraMap (ZMod p) (ring G))) z⟩
  have : IsScalarTower (ZMod p) (ConstantClosure p) (ring G) := IsScalarTower.of_algebraMap_eq (R := ZMod p) (S := ConstantClosure p) (A := ring G) fun _ => rfl
  apply (isIntegral_algHom_iff g (V.toClosure_injective G old)).mp
  exact MixedUnionSize.integral_over_prime_of_length_zero G hboundary (g x)
    ((map_ne_zero_iff _ (V.toClosure_injective G old)).mpr hx) h

include hboundary old in
/-- The discrete pole for each arithmetic fraction field is the restriction
of the boundary of the corresponding geometric half-stage. -/
theorem closureLength_poles [Algebra (ZMod p) V.run.domain] :
    ∃ pole : (i : ℕ) → Valuation (FractionRing (V.stage i).A) ℤᵐ⁰,
      ∀ i (a : (V.stage i).A), ¬ IsIntegral (ZMod p) (V.run.inc i a) →
        0 < (pole i (algebraMap (V.stage i).A _ a)).log := by
  choose Q hQ using hboundary
  let f i := Subring.inclusion (old i)
  choose pole positive using fun i => MixedEndpoints.exists_arithmetic_pole (G (2*i))
    (f i) (Subring.inclusion_injective _) (Q (2*i)) (hQ (2*i))
  refine ⟨pole,fun i a hn => ?_⟩
  have ha : V.run.inc i a ≠ 0 := fun h => hn (h ▸ isIntegral_zero)
  apply positive i a (fun h => ha ((congrArg (V.run.inc i) h).trans (map_zero _)))
  change 0 < size (ι := ι) (k := ConstantClosure p) (G (2*i)) ⟨a,old i a.property⟩
  rw [← V.closureLength_in_stage G old i a]
  apply lt_of_le_of_ne ((V.closureLength G old).nonneg _ ha)
  exact fun h => hn (V.closureLength_zero G old (fun j => ⟨Q j,hQ j⟩) _ ha h.symm)

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

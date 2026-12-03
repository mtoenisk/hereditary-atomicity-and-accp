import HereditaryAtomicity.PrimeCounterexample.MixedAbsoluteRunHalves
import HereditaryAtomicity.PrimeCounterexample.MixedCertifiedHalves
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricState
import HereditaryAtomicity.PrimeCounterexample.MixedCommonSeedBoundary

/-! # Geometry of the fixed-coefficient half stages of the certified run

The seed-linear identifications below fix every ambient function. The geometric
witness at the ordinary stage is read before applying the scheduled refinement.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

open MixedDivisorDegree MixedPrincipalSize
variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} (F : FixedSeed p S s)
local notation "Ω" => ConstantClosure p
local notation "R" => Seed (Fin (s+1)) Ω
variable [Algebra (Seed (Fin (s+1)) (ConstantClosure p)) U] (hF : algebraMap (Seed (Fin (s+1)) (ConstantClosure p)) U = F.embedding.toRingHom)

variable {u : Fin s → S} {ρ : Type*} [Fintype ρ] {a : ρ → S}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))

include hF in
theorem absoluteSeed_mem (i : ℕ) (v : R) :
    algebraMap R U v ∈ Algebra.adjoin Ω (V.ring i : Set U) := by
  rw [hF]
  exact MixedGeometricImage.seed_mem_of_coordinates (V.ring i) F.embedding
    (fun j => (V.state i).inc (F.coordinate_mem j)) v

/-- The seed-linear identity between the witness ring and any half-stage
whose underlying set agrees with it. -/
def carrierEquiv {i : ℕ} (Z : State p S i) (D : Subalgebra R U)
    (eq : (MixedCommonImage.Stage Ω Z.A).toSubring = D.toSubring) :
    letI := F.algebra Z
    MixedCommonImage.Stage Ω Z.A ≃ₐ[R] D := by
  letI := F.algebra Z
  exact { RingEquiv.subringCongr eq with
    commutes' := fun c => Subtype.ext ((RingHom.congr_fun hF c).symm) }

variable [CharP U p] [Algebra (ZMod p) U]

/-- The normal finite free stage and its only prime over the seed hyperplane. -/
structure AbsoluteFacts (D : Subalgebra R U) : Prop where
  normal : IsIntegrallyClosed D
  finite : Module.Finite R D
  free : Module.Free R D
  faithful : FaithfulSMul R D
  separable :
    letI := faithful
    letI := FractionRing.liftAlgebra R (FractionRing D)
    Algebra.IsSeparable (FractionRing R) (FractionRing D)
  unique :
    letI := faithful
    letI := FractionRing.liftAlgebra R (FractionRing D)
    ∃ Q : BoundaryFibre (ι := Fin (s+1)) (k := Ω) D, ∀ q, q = Q

omit [Algebra (ZMod p) U] in
include hF in
theorem facts_of_carrier {i : ℕ} (Z : State p S i) (v : F.Witness Z u) (D : Subalgebra R U)
    (eq : (MixedCommonImage.Stage Ω Z.A).toSubring = D.toSubring) :
    AbsoluteFacts (p := p) (s := s) D := by
  let C := MixedCommonImage.Stage Ω Z.A
  let := F.algebra Z
  let := F.faithful Z
  let := F.tower Z
  let := v.normal
  let := v.finite
  let := v.free
  let := v.separable
  let e := F.carrierEquiv hF Z D eq
  let : FaithfulSMul R D := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun x y h => F.injective ((RingHom.congr_fun hF x).symm.trans
      ((congrArg Subtype.val h).trans (RingHom.congr_fun hF y))))
  let : Algebra (FractionRing R) (FractionRing C) := FractionRing.liftAlgebra R (FractionRing C)
  let : Algebra (FractionRing R) (FractionRing D) := FractionRing.liftAlgebra R (FractionRing D)
  let ef := IsFractionRing.fieldEquivOfAlgEquiv (FractionRing R) (FractionRing C) (FractionRing D) e
  obtain ⟨Q,hQ,_⟩ := v.boundary
  exact ⟨IsIntegrallyClosed.of_equiv e.toRingEquiv,Module.Finite.equiv e.toLinearEquiv,
    Module.Free.of_equiv e.toLinearEquiv,inferInstance,AlgEquiv.Algebra.isSeparable ef,
    MixedCommonBoundary.unique_hyperplane_of_equiv e Q hQ⟩

variable {Q : (i : ℕ) → State p S i → Type*} {H : Policy u a ha Q}
variable (T : CertifiedRun H)
local notation "hs" => F.absoluteSeed_mem hF T.toRun

/-- The identity on ambient elements, with its seed algebra structure,
from the cumulative witness to its even half stage. -/
def absoluteEvenEquiv (i : ℕ) :
    letI := F.algebra (T.state i)
    MixedCommonImage.Stage Ω (T.state i).A ≃ₐ[R] T.absoluteHalves hs (2*i) :=
  F.carrierEquiv hF (T.state i) _ (by
    change _ = (T.absoluteHalf hs (2*i)).toSubring
    exact (congrArg Subalgebra.toSubring (T.toRun.absoluteHalf_even hs i)).symm)

/-- The corresponding identification for the ordinary successor before
its balanced refinement. -/
def absoluteOddEquiv (i : ℕ) :
    letI := F.algebra (T.round i).chosen.next
    MixedCommonImage.Stage Ω (T.round i).chosen.next.A ≃ₐ[R] T.absoluteHalves hs (2*i+1) :=
  F.carrierEquiv hF (T.round i).chosen.next _ (by
    change _ = (T.absoluteHalf hs (2*i+1)).toSubring
    exact (congrArg Subalgebra.toSubring (T.toRun.absoluteHalf_odd hs i)).symm)

omit [Algebra (ZMod p) U] in
/-- Both the cumulative stage and the intervening ordinary stage carry
the fixed-seed geometry of the actual choices in the certified trajectory. -/
theorem absoluteHalfFacts (realize : ∀ i (Z : State p S i), Q i Z → F.Witness Z u) (j : ℕ) : AbsoluteFacts (p := p) (s := s) (T.absoluteHalves hs j) := by
  obtain ⟨i,rfl|rfl⟩ := j.even_or_odd'
  · apply F.facts_of_carrier hF (T.state i) (realize i _ (T.witness i))
    change _ = (T.absoluteHalf hs (2*i)).toSubring
    exact (congrArg Subalgebra.toSubring (T.toRun.absoluteHalf_even hs i)).symm
  · apply F.facts_of_carrier hF (T.round i).chosen.next (realize (i+1) _ (T.ordinaryWitness i))
    change _ = (T.absoluteHalf hs (2*i+1)).toSubring
    exact (congrArg Subalgebra.toSubring (T.toRun.absoluteHalf_odd hs i)).symm

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

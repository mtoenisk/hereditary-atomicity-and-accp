import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeLength
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeConstruction

/-! # Units of the marked fair union -/

noncomputable section
set_option maxHeartbeats 1200000
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedPoints MixedCommonImage MixedGeometricSeed MixedDivisorDegree MixedPrincipalSize
  Factorization
open scoped MixedPrimeAlgebra Classical nonZeroDivisors TensorProduct
attribute [local instance] FractionRing.liftAlgebra

variable {p d ℓ b : ℕ} [Fact p.Prime] {hl : 0<ℓ} {hb : 1<b} {hℓb : ℓ≤b}
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => U p d
local instance unitsAbsoluteConstants : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {ρ : Type} [Fintype ρ] {a : ρ → ring p d ℓ b hl} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
    (W : FairRun hl hb hℓb a ha (onlineRequests p d hl hb))
local notation "V" => W.run
local notation "K∞" => FinalConstants p W.run.C
local instance unitsFinalConstants : Algebra K∞ U₀ := ((V).unionRing.subtype.comp (V).scalar).toAlgebra
local notation "act" => final_action hl hb W.run
local notation "L₀" => nativeLength hl hb W.run W.geometric

/-- At the stage where a unit appears its normalized size is zero, so it
comes from a nonzero element of the final field of constants. -/
theorem FairRun.units_are_constants (u : (V).unionRing) (hu : IsUnit u) :
    ∃ c : K∞, c≠0 ∧ (V).scalar c=u := by
  obtain ⟨i,atStage⟩ := (V).stage_cover u
  let z : (V).ring i := ⟨u,atStage⟩
  let Z := (V).state i
  let v := W.geometric i
  let D := MixedCommonImage.Stage K∞ Z.base.A
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let := v.normal
  let := v.finite
  let := stageAlgebra hl (K∞).val.toRingHom act Z.base.A Z.base.inc
  let := stageFaithful hl (K∞).val.toRingHom act Z.base.A Z.base.inc
  have inc : Z.base.k ≤ K∞ := by
    rw [(V).final_constants_eq]
    exact le_iSup (V).constants i
  obtain ⟨normal,finite,_,same,constant⟩ := intermediate_model_facts hl hb Z v K∞ inc act
  let := normal
  let := finite
  have := IsScalarTower.of_algebraMap_eq (R := K∞) (S := Ω₀) (A := U₀) fun c => RingHom.congr_fun act c
  let d := oldMap K∞ Z.base.A z
  have dn : d≠0 := fun eq => hu.ne_zero (Subtype.ext (congrArg (fun t : D => (t:U₀)) eq))
  have eq := nativeLength_on_raw hl hb (V) W.geometric i z
  rw [show (V).intoUnion i z=u by rfl,(L₀).map_unit _ hu] at eq
  have hz : size (ι := ι₀) (k := K∞) D d=0 :=
    (same d).symm.trans ((mul_eq_zero.mp eq.symm).resolve_left (by positivity))
  obtain ⟨c,sc⟩ := constant d dn hz
  refine ⟨c,?_,Subtype.ext (congrArg (fun t : D => (t:U₀)) sc)⟩
  rintro rfl
  exact dn (sc.symm.trans (map_zero _))

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

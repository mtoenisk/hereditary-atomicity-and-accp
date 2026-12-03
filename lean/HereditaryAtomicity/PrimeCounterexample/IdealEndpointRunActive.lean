import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedActiveNative
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunFibres
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticImage

/-! # Active arithmetic points throughout the realized marked tower -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

open MixedCommonImage MixedAdaptiveTower

variable {p ℓ s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {hℓ : 0 < ℓ} (V : IdealEndpointAdaptiveTower.Run p u hℓ)

local notation "Ω₀" => ConstantClosure p

set_option maxHeartbeats 850000 in
/-- Absolute degree of the actual selected ratios supplies both arithmetic
branches used in survival. The recurrence is available for every point of
the marked ideal, including points with values outside its own constants. -/
theorem ordinary_fibres_of_absolute_degree
    (degree : ∀ i, let R := V.round i
      LinearIndependent (MixedCommonImage.Stage Ω₀ (V.ring i))
        (fun j : Fin (R.B.weights.m+R.B.weights.n) => (R.selected.y : U)^j.val)) :
    V.OrdinaryFibres := by
  apply V.fibres_of_marked
  intro i P hP
  let R := V.round i
  let Y := R.selected
  let alKU : Algebra Y.K U := ((algebraMap Ω₀ U).comp Y.K.val.toRingHom).toAlgebra
  have : @IsScalarTower Y.K Ω₀ U (inferInstance : Algebra Y.K Ω₀).toSMul
      (inferInstance : Algebra Ω₀ U).toSMul alKU.toSMul :=
    IsScalarTower.of_algebraMap_eq (R := Y.K) (S := Ω₀) (A := U) fun _ => rfl
  let A := V.ring i
  let D := MixedCommonImage.Stage Y.K A
  let G := MixedCommonImage.Stage Ω₀ A
  let := intermediateAlgebra Y.K Ω₀ A
  have : IsScalarTower D G U := IsScalarTower.of_algebraMap_eq (R := D) (S := G) (A := U) fun _ => rfl
  have : FaithfulSMul D G := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ h => Subtype.ext (congrArg (fun x : G => (x : U)) h))
  exact Y.active_maps ((degree i).restrict_scalars' D) P hP

/-- One marked point in the seed gives an active point on every intermediate
ordinary component, including when repairs are performed between all rounds. -/
theorem selected_active_of_initial (fibres : V.OrdinaryFibres)
    (start : ∃ P : V.ring 0 →+* Ω₀, P (V.state 0).base.endpoint=0) :
    ∀ i, ∃ P : (V.round i).selected.A →+* Ω₀, P (V.round i).selected.H'=0 := by
  have allStages (i : ℕ) : ∃ P : V.stage i →+* Ω₀, P (V.markedEndpointAt i)=0 := by
    induction i with
    | zero =>
      obtain ⟨P,hP⟩ := start
      refine ⟨P.comp (V.stageEquiv 0).symm.toRingHom,?_⟩
      change P ((V.stageEquiv 0).symm (V.stageEquiv 0 _))=0
      exact (congrArg P ((V.stageEquiv 0).symm_apply_apply ((V.state 0).base.endpoint : V.ring 0))).trans hP
    | succ i ih =>
      obtain ⟨P,hP⟩ := ih
      obtain ⟨Q,_,hQ⟩ := (V.lifts_of_ordinary_fibres fibres).endpoint i P hP
      exact ⟨Q,hQ⟩
  intro i
  obtain ⟨P,hP⟩ := allStages i
  obtain ⟨Q,_,hQ⟩ := fibres.endpoint i (P.comp (V.stageEquiv i).toRingHom) hP
  exact ⟨Q,hQ⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

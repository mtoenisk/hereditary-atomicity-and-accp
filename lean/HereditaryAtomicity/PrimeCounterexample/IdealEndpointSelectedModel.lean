import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFinalChartRank
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

/-! # The affine chart in every constant-field model of the selected marked ratio -/

set_option maxHeartbeats 1800000

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open IdealEndpointGluing MixedAdaptiveTower MixedCommonImage
variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {ℓ i s : ℕ} {Z : Stage p S ℓ i} {u : Fin s → S} {B : Prepared Z.base u}
    {q : ℕ} {Δ : MvPolynomial (Fin 4) (ConstantClosure p)} (Y : Selected Z B q Δ)
variable (T : Type*) [Field T] [Algebra T U]
  (constants : Set.range ((algebraMap (ConstantClosure p) U).comp Y.K.val.toRingHom) ⊆
    Set.range (algebraMap T U))
local notation "D" => MixedCommonImage.Stage T Z.base.A
local notation "C" => MixedCommonImage.Stage T Y.A
local notation "J₀" => Z.J.map (oldMap T Z.base.A)

include constants in
theorem Selected.model_component : (C).toSubring = componentRing Z.base.A (algebraMap T U) Z.J (Y.y : U) :=
  (stage_toSubring_eq_coefficientRing T Y.A).trans
    ((congrArg (fun A => coefficientRing A (algebraMap T U)) Y.generated).trans
      (coefficientRing_componentRing Z.base.A _ _ constants Z.J (Y.y : U)))

/-- In absolute and final arithmetic models alike, the chart equivalence fixes
the actual ratio and every rational function of the common overfield. -/
def Selected.modelChart :
    letI := finalChartAlgebra T Y.inc
    C ≃ₐ[D] extension J₀ (Y.y : U) := by
  letI := finalChartAlgebra T Y.inc
  have eq : (C).toSubring = (extension J₀ (Y.y : U)).toSubring :=
    (Y.model_component T constants).trans (literal_extension_eq_componentRing T Z.base.A Z.J (Y.y : U)).symm
  exact AlgEquiv.ofRingEquiv (f := RingEquiv.subringCongr eq) fun x => Subtype.ext rfl

@[simp] theorem Selected.modelChart_coe (a : C) :
    (Y.modelChart T constants a : U) = a := rfl

include constants in
/-- The literal old-stage algebra map of the selected model into the ambient
field has exactly the chart as its range. -/
theorem Selected.model_range :
    letI := finalChartAlgebra T Y.inc
    letI : IsScalarTower D C U := IsScalarTower.of_algebraMap_eq fun _ => rfl
    (IsScalarTower.toAlgHom D C U).range = extension J₀ (Y.y : U) := by
  let := finalChartAlgebra T Y.inc
  let : IsScalarTower D C U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e := Y.modelChart T constants
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact (e b).property
  · intro h
    refine ⟨e.symm ⟨a,h⟩,?_⟩
    exact congrArg (fun z : extension J₀ (Y.y : U) => (z : U)) (e.apply_symm_apply ⟨a,h⟩)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

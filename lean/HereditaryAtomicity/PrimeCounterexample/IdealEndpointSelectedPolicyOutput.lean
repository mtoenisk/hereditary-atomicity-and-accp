import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedOrdinary
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFinalChartRadical
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedEquation
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticState
import HereditaryAtomicity.PrimeCounterexample.MixedIncidenceCharts

/-! # Arithmetic geometry of the selected marked component -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open Polynomial MixedAdaptiveTower MixedCommonImage MixedSpecialization
open IdealEndpointGluing TwoEndpointProjection
open scoped Polynomial TensorProduct Classical

variable {p : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {ℓ i s : ℕ} {Z : Stage p S ℓ i} {u : Fin s → S} {B : Prepared Z.base u}
    {q : ℕ} {Δ : MvPolynomial (Fin 4) (ConstantClosure p)} (Y : Selected Z B q Δ)

local notation "Ω₀" => ConstantClosure p
local notation "G" => MixedCommonImage.Stage Ω₀ Z.base.A

/-- The smooth geometric component and the degree of its selected root certify the
rank, normality and radical ideals of the selected arithmetic component. -/
theorem Selected.arithmeticGeometry_of_realized (I : Ideal Z.base.A) (u₀ : G)
    (hold : Z.base.geometricallyIntegral)
    (hdegree : LinearIndependent G (fun j : Fin (B.weights.m+B.weights.n) => (Y.y : U)^j.val))
    (geom : letI := oldAlgebra Ω₀ Z.base.A
      RealizedGeometry (k := Ω₀) I (Z.J.map (oldMap Ω₀ Z.base.A)) (Y.y : U) u₀
        (oldMap Ω₀ Z.base.A Z.base.endpoint) ℓ (B.weights.m+B.weights.n)) :
    letI alKU : Algebra Y.K U := Y.nextBase.ambientAlgebra
    letI alKY : Algebra Y.K Y.A := Y.nextBase.coefficientAlgebra
    letI : @IsScalarTower Y.K Y.A U alKY.toSMul (inferInstance : Algebra Y.A U).toSMul alKU.toSMul := Y.nextBase.coefficientTower
    letI := intermediateNextAlgebra Y.K Z.base.A Y.A Y.inc
    ArithmeticGeometry (k := Y.K) (Ω := Ω₀) (A := MixedCommonImage.Stage Y.K Z.base.A)
      (I.map (Subring.inclusion Y.inc)) Y.J' (B.weights.m+B.weights.n) := by
  let alOldU : Algebra Z.base.k U := Z.base.ambientAlgebra
  let := Z.base.coefficientAlgebra
  have := Z.base.ambientTower
  have := Z.base.coefficientTower
  let alKU : Algebra Y.K U := Y.nextBase.ambientAlgebra
  let alKY : Algebra Y.K Y.A := Y.nextBase.coefficientAlgebra
  have : @IsScalarTower Y.K Y.A U alKY.toSMul (inferInstance : Algebra Y.A U).toSMul alKU.toSMul := Y.nextBase.coefficientTower
  have : @IsScalarTower Y.K Ω₀ U (inferInstance : Algebra Y.K Ω₀).toSMul
      (inferInstance : Algebra Ω₀ U).toSMul alKU.toSMul := Y.nextBase.ambientTower
  have : @IsScalarTower Z.base.k Y.K U (inferInstance : Algebra Z.base.k Y.K).toSMul alKU.toSMul alOldU.toSMul := IsScalarTower.of_algebraMap_eq (R := Z.base.k) (S := Y.K) (A := U) fun _ => rfl
  let : FiniteDimensional Z.base.k Y.K := Y.finiteK
  have : Algebra.IsIntegral Z.base.k Ω₀ := Algebra.IsIntegral.tower_top (ZMod p)
  have : Algebra.IsIntegral Y.K Ω₀ := Algebra.IsIntegral.tower_top Z.base.k
  have : IsDomain (Ω₀ ⊗[Z.base.k] Z.base.A) := hold
  let D := MixedCommonImage.Stage Y.K Z.base.A
  let : Algebra D Y.A := intermediateNextAlgebra Y.K Z.base.A Y.A Y.inc
  have : IsScalarTower D Y.A U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Y.K D Y.A := (intermediateNextFacts Y.K Z.base.A Y.A Y.inc).1
  let o := oldMap Y.K Z.base.A
  let a (j : B.T.slots) := o (B.T.a j)
  let z := Y.coeff
  let F := MixedOrdinary.taggedTail a Subtype.val z.1 z.2.1 z.2.2.1 z.2.2.2
  have hp : (Z.J.map o)^ℓ = Ideal.span {o Z.base.endpoint} := by
    rw [← Ideal.map_pow, Z.power, Ideal.map_span, Set.image_singleton]
  have hH : o Z.base.endpoint ≠ 0 := fun h => Z.base.nonzero (congrArg Subtype.val h)
  have hF : F.natDegree < B.weights.n := MixedIncidence.taggedTail_natDegree_lt a Subtype.val
    (coordinates z) B.six (fun j => B.bound j j.property)
  have he : aeval (Y.y : U) (eliminant (o Z.base.endpoint) (o B.P.w) F B.weights.m B.weights.n q) = 0 := by
    dsimp only [F,a]
    rw [taggedTail_eq_oldTagged B.T.slots (fun j => o (B.T.a j))]
    exact Y.ratio_root_over o (algebraMap Y.K D) (fun _ => rfl) (RingHom.ext fun _ => rfl)
  exact selectedOrdinary_of_geometric Z.base.k Y.K Ω₀ Z.base.A Y.A I Z.J Y.J' Y.y Y.inc
    Y.y_ne Y.generated Y.recurrence (Nat.zero_lt_of_lt B.weights.m_large) Y.m_eq hp hH hF he
    hdegree u₀ (oldMap Ω₀ Z.base.A Z.base.endpoint) geom

/-- The next stage remains geometrically integral. On its actual absolute-constant
image both extended ideals are radical and each point of height at most one is smooth. -/
theorem Selected.next_geometry_of_realized (I : Ideal Z.base.A) (u₀ : G)
    (hold : Z.base.geometricallyIntegral)
    (hdegree : LinearIndependent G (fun j : Fin (B.weights.m+B.weights.n) => (Y.y : U)^j.val))
    (geom : letI := oldAlgebra Ω₀ Z.base.A
      RealizedGeometry (k := Ω₀) I (Z.J.map (oldMap Ω₀ Z.base.A)) (Y.y : U) u₀
        (oldMap Ω₀ Z.base.A Z.base.endpoint) ℓ (B.weights.m+B.weights.n)) :
    Y.nextBase.geometricallyIntegral ∧
      ((I.map (Subring.inclusion Y.inc)).map (oldMap Ω₀ Y.A)).IsRadical ∧
      (Y.J'.map (oldMap Ω₀ Y.A)).IsRadical ∧
      ∀ P : PrimeSpectrum (MixedCommonImage.Stage Ω₀ Y.A), P.asIdeal.height ≤ 1 →
        Algebra.IsSmoothAt Ω₀ P.asIdeal := by
  let alKU : Algebra Y.K U := Y.nextBase.ambientAlgebra
  let alKY : Algebra Y.K Y.A := Y.nextBase.coefficientAlgebra
  have : @IsScalarTower Y.K Y.A U alKY.toSMul (inferInstance : Algebra Y.A U).toSMul alKU.toSMul := Y.nextBase.coefficientTower
  have : @IsScalarTower Y.K Ω₀ U (inferInstance : Algebra Y.K Ω₀).toSMul
      (inferInstance : Algebra Ω₀ U).toSMul alKU.toSMul := Y.nextBase.ambientTower
  let := intermediateNextAlgebra Y.K Z.base.A Y.A Y.inc
  have : Algebra.IsIntegral Z.base.k Ω₀ := Algebra.IsIntegral.tower_top (ZMod p)
  have : Algebra.IsIntegral Y.K Ω₀ := Algebra.IsIntegral.tower_top Z.base.k
  let I' := I.map (Subring.inclusion Y.inc)
  have h : ArithmeticGeometry (k := Y.K) (Ω := Ω₀) (A := MixedCommonImage.Stage Y.K Z.base.A)
      I' Y.J' (B.weights.m+B.weights.n) := Y.arithmeticGeometry_of_realized I u₀ hold hdegree geom
  have hd : IsDomain (Ω₀ ⊗[Y.K] Y.A) := (h.after_constants Ω₀).1
  obtain ⟨_, hf, hj⟩ := ArithmeticGeometry.final_stage (T := Ω₀) Y.A I' Y.J' h
  exact ⟨hd, hf, hj, MixedOrdinarySuccessor.Data.smooth_height_one_of_equiv
    (stageEquiv Ω₀ Y.K Y.A) h.geometric_smooth⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

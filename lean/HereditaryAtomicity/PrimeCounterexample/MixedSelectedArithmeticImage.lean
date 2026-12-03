import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticImage
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricRealization
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticState

/-! # Geometric integrality and separability for the selected arithmetic successor -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open IsDedekindDomain MixedOrdinarySuccessor
open scoped TensorProduct Polynomial Classical
attribute [local instance] FractionRing.liftAlgebra

variable {p : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {i d : ℕ} {Z : State p S i} {u : Fin d → S}
    {B : Prepared Z u} {H : MvPolynomial (Fin 4) (ConstantClosure p)} (Y : Selected B H)

local notation "Ωₚ" => ConstantClosure p
local notation "G₀" => MixedCommonImage.Stage Ωₚ Z.A

/-- The actual arithmetic data before changing constants. -/
def Prepared.oldData (B : Prepared Z u) : Data Z.A B.T.slots :=
  ⟨Z.endpoint, rhs Z u B.θ 1, fun j => B.T.a j, Subtype.val, B.weights.N, B.weights.m, B.weights.n⟩

theorem Prepared.oldData_geometric (B : Prepared Z u) :
    B.oldData.map (MixedCommonImage.oldMap Ωₚ Z.A) = B.modelData := by
  have hb := geometric_rhs Z u B.T B.θ 1 B.weights.m B.weights.n
  simp only [pow_one] at hb
  exact congrArg (fun b : G₀ => Data.mk (geometricEndpoint Z) b
    (fun j : B.T.slots => MixedCommonImage.oldMap Ωₚ Z.A (B.T.a j)) Subtype.val
    B.weights.N B.weights.m B.weights.n) hb.symm

set_option maxHeartbeats 650000 in
/-- The old arithmetic tensor-domain and the selected nonexceptional cubic
give the next arithmetic tensor-domain, normality, and separability over
the actual preceding arithmetic ring. -/
theorem Selected.arithmetic_successor {K V : Type} [Field K]
    [Algebra (MixedCommonImage.Stage (ConstantClosure p) Z.A) K]
    [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]
    (v : HeightOneSpectrum V) (hdom : Z.geometricallyIntegral) (ha : B.modelData.Admissible p)
    (hn : B.modelData.NormalStep (K := K) v Y.geometricCubic) :
    letI := (Subring.inclusion Y.inc).toAlgebra
    letI : FaithfulSMul Z.A Y.A := (faithfulSMul_iff_algebraMap_injective ..).mpr
      (Subring.inclusion_injective Y.inc)
    Y.next.geometricallyIntegral ∧ IsIntegrallyClosed Y.A ∧
      Algebra.IsSeparable (FractionRing Z.A) (FractionRing Y.A) := by
  let := (Subring.inclusion Y.inc).toAlgebra
  have : FaithfulSMul Z.A Y.A := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (Subring.inclusion_injective Y.inc)
  let := Z.ambientAlgebra
  let constants := (algebraMap Ωₚ U).comp Y.K.val.toRingHom
  let : Algebra Y.K U := constants.toAlgebra
  let := Z.coefficientAlgebra
  let : Algebra Y.K Y.A := (constants.codRestrict Y.A Y.constants).toAlgebra
  have := Z.ambientTower
  have tΩ := IsScalarTower.of_algebraMap_eq (R := Y.K) (S := Ωₚ) (A := U) fun _ => rfl
  have tk := IsScalarTower.of_algebraMap_eq
    (R := Z.k) (S := Y.K) (A := U) fun _ => rfl
  have := Z.coefficientTower
  have tA := IsScalarTower.of_algebraMap_eq (R := Y.K) (S := Y.A) (A := U) fun _ => rfl
  let : FiniteDimensional Z.k Y.K := Y.finiteK
  have : Algebra.IsIntegral Z.k Ωₚ := ⟨fun x => (Algebra.IsIntegral.isIntegral (R := ZMod p) x).tower_top⟩
  have : Algebra.IsIntegral Y.K Ωₚ := ⟨fun x => (Algebra.IsIntegral.isIntegral (R := Z.k) x).tower_top⟩
  let A' := MixedCommonImage.Stage Y.K Z.A
  let : Algebra A' G₀ := MixedCommonImage.intermediateAlgebra Y.K Ωₚ Z.A
  have := MixedCommonImage.intermediateTower Y.K Ωₚ Z.A
  have tbase := IsScalarTower.of_algebraMap_eq (R := Y.K) (S := A') (A := G₀)
    fun _ => Subtype.ext rfl
  have tgeom := IsScalarTower.of_algebraMap_eq (R := Y.K) (S := Ωₚ) (A := G₀)
    fun _ => Subtype.ext rfl
  have tg := IsScalarTower.of_algebraMap_eq
    (R := A') (S := G₀) (A := U) fun _ => rfl
  let : Algebra A' Y.A := MixedCommonImage.intermediateNextAlgebra Y.K Z.A Y.A Y.inc
  obtain ⟨tower,faith,hinc⟩ := MixedCommonImage.intermediateNextFacts Y.K Z.A Y.A Y.inc
  let : Algebra Z.A A' := MixedCommonImage.oldAlgebra Y.K Z.A
  have : FaithfulSMul Z.A A' := (faithfulSMul_iff_algebraMap_injective ..).mpr
    fun a b h => Subtype.ext (show (a : U) = (b : U) from congrArg (fun z : A' => (z : U)) h)
  have tn := IsScalarTower.of_algebraMap_eq
    (R := Z.A) (S := A') (A := Y.A) fun _ => rfl
  have := MixedCommonImage.oldTower Y.K Z.k Z.A
  let : IsDomain (Ωₚ ⊗[Z.k] Z.A) := hdom
  have : IsDomain (Y.K ⊗[Z.k] Z.A) := MixedCommonImage.intermediate_domain Z.k Y.K Ωₚ Z.A
  have : Algebra.IsPushout Z.k Y.K Z.A A' := MixedCommonImage.literalPushout Y.K Z.k Z.A
  let D := B.oldData.map (MixedCommonImage.oldMap Y.K Z.A)
  have hmap : D.map (algebraMap A' G₀) = B.modelData := B.oldData_geometric
  let c := MixedSpecialization.coordinates Y.coeff
  have hN : (D.map (algebraMap A' G₀)).NormalStep (K := K) v (algebraMap Y.K Ωₚ ∘ c) := by
    rw [hmap]
    exact hn
  have had : D.Admissible p := ⟨ha.pow_pos,ha.m_pos,ha.six_lt,ha.tame,ha.prime,
    ha.ne_char,ha.slot_injective,ha.slot_pos,ha.slot_lt⟩
  have he : D.e ≠ 0 := fun h => Z.nonzero (congrArg (fun a : A' => (a : U)) h)
  have hxy : (Y.x : U)*(Y.y : U) = (D.e : U) := Y.split
  have hrel : (Y.x : U)^D.m+(Y.y : U)^D.n+(D.tail c).aeval (Y.y : U) = ((D.b^D.N : A') : U) := by
    have ht0 := D.tail_map_constants (Ω := Ωₚ) (G := G₀) c
    rw [hmap] at ht0
    have ht := (Polynomial.aeval_map_algebraMap (A := G₀) (Y.y : U) (D.tail c)).symm.trans
      (congrArg (fun P : Polynomial G₀ => P.aeval (Y.y : U)) ht0)
    rw [ht]
    have hb := congrArg (fun T : Data G₀ B.T.slots => ((T.b^T.N : G₀) : U)) hmap
    exact Y.geometric_relation.trans hb.symm
  have : CharP A' p := charP_of_injective_algebraMap (algebraMap Y.K A').injective p
  have : CharP (FractionRing A') p := IsFractionRing.charP_of_isFractionRing A' p
  obtain ⟨hnext,_,hnormal,_,_,_,hsep⟩ := MixedCommonImage.selected_tensor Y.K Ωₚ Z.k Z.A Y.A
    (fun _ => rfl) hinc (Fact.out : p.Prime) D had he c v hN (Y.x : U) (Y.y : U) hxy hrel Y.generated
  exact ⟨hnext,hnormal,MixedCommonImage.adjacent_arithmetic_separable Z.k Y.K Z.A A' Y.A hsep⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryEmbeddedBoundary
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinarySimpleZero
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryRound

/-! # Iteration of the Hsu-conditional ordinary successor in the fixed field -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open OrdinaryPresentation
open scoped WithZero

variable {p : ℕ} [Fact p.Prime]
abbrev FixedStage (p : ℕ) [Fact p.Prime] := Stage (CurveSeed.Ring p) (CommonField p) p
local instance (S : FixedStage p) : CharP S.ring p :=
  S.ring.val.toRingHom.charP Subtype.val_injective p
local instance (S : FixedStage p) : Algebra (ZMod p) S.ring := ZMod.algebra _ _
local instance (S : FixedStage p) : FunctionField (ZMod p) (FractionRing S.ring) := functionField_of_stage p S

theorem finiteType_of_stage (S : FixedStage p) : Algebra.FiniteType (ZMod p) S.ring := by
  let := S.finite
  have htower := IsScalarTower.of_algebraMap_eq' (R := ZMod p) (S := CurveSeed.Ring p) (A := S.ring)
    (Subsingleton.elim _ _)
  exact Algebra.FiniteType.trans (S := CurveSeed.Ring p) inferInstance inferInstance

attribute [local instance] finiteType_of_stage

set_option maxHeartbeats 1200000 in
/-- Any embedded model of the selected cover is admissible as the input
to the next round. Its geometric zero, smoothness, radicality and rational
infinity all live on the literal stage, and the coordinate pole orders
are exact. -/
theorem CurveEquation.stageData_of_model (S T : FixedStage p) (H : StageData p S)
    {ι : Type*} [Fintype ι] {I : ι ↪ Ideal S.ring} {U : Finset (AlgebraicClosure (ZMod p))ˣ} {r : ℕ}
    (Q : CurveEquation p S.endpoint (H.infinity.point.valuation (FractionRing S.ring)) I U r)
    (hI : ∀ i, (I i).IsMaximal)
    (hcover : ∀ q : Ideal S.ring, q.IsMaximal → S.endpoint ∈ q → ∃ i, q = I i)
    (hST : S.Ordinary T) (f : Q.affine ≃ₐ[CurveSeed.Ring p] T.ring)
    (hx : f (endpoint S.endpoint 0 Q.lower Q.m Q.n) = T.endpoint)
    (hy : f (ratio S.endpoint 0 Q.lower Q.m Q.n) = T.ratio)
    (hbase : ∀ a : S.ring, (f (algebraMap S.ring Q.affine a) : CommonField p) = a)
    (hrad : (Ideal.span {T.endpoint}).IsRadical) (hsmooth : Algebra.Smooth (ZMod p) Q.affine) :
    ∃ J : StageData p T, J.pole T.endpoint = Q.n * H.pole S.endpoint ∧
      J.pole T.ratio = Q.m * H.pole S.endpoint := by
  let := H.smooth
  obtain ⟨hs,β,hβ,hcrit⟩ := Q.smooth_simple_zero_of_equiv hI hcover H.zero H.vanishes
    H.noncritical f.toRingEquiv T.endpoint hx
  obtain ⟨P, hPx, hPy⟩ := Q.embedded_boundary S T H.infinity H.positive hST.le f hx hy hbase
  have hn : 0 < (Q.n : ℤ) := by exact_mod_cast (Nat.zero_le _ |>.trans_lt Q.degree_lt)
  let J : StageData p T := ⟨hs, P, hPx ▸ mul_pos hn H.positive,
    hrad, β, hβ, hcrit⟩
  exact ⟨J, hPx, hPy⟩

attribute [local instance] FractionRing.liftAlgebra

set_option maxHeartbeats 900000 in
/-- From the arithmetic estimate at old closed points obtain a fully
admissible actual successor and its protected ordinary equations. -/
theorem exists_ordinary_round_with_data (S : FixedStage p) (H : StageData p S)
    (hsu : ∀ (q : Ideal S.ring) (hq : q.IsMaximal), ClosedPointHsuEstimate p q hq)
    (U : Finset (AlgebraicClosure (ZMod p))ˣ) (hFrob : ∀ u ∈ U, u^p ∈ U)
    (hinv : ∀ u ∈ U, u⁻¹ ∈ U) (r : ℕ) :
    ∃ Z : Finset (Ideal S.ring), (∀ q ∈ CurveSeed.pointsOverDegreeLE p S.ring r, q ∈ Z) ∧
    ∃ (Q : CurveEquation p S.endpoint (H.infinity.point.valuation (FractionRing S.ring))
        (Function.Embedding.subtype fun q => q ∈ Z) U r) (T : FixedStage p) (J : StageData p T),
      S.Ordinary T ∧ J.pole T.endpoint = Q.n * H.pole S.endpoint ∧
      J.pole T.ratio = Q.m * H.pole S.endpoint ∧
      ∃ f : Q.affine ≃ₐ[CurveSeed.Ring p] T.ring,
        f (endpoint S.endpoint 0 Q.lower Q.m Q.n) = T.endpoint ∧
        f (ratio S.endpoint 0 Q.lower Q.m Q.n) = T.ratio ∧
        ∀ a : S.ring, (f (algebraMap S.ring Q.affine a) : CommonField p) = a := by
  let := H.smooth
  obtain ⟨Z,hZ,hcover,hbounded,Q,T,hST,f,hx,hy,hbase,hr,hs⟩ := exists_ordinary_round S
    (H.infinity.point.valuation _) H.positive (differential_ne_zero_of_noncritical H.zero _ H.noncritical)
    H.radical H.zero.toRingHom H.vanishes hsu U hFrob hinv r
  obtain ⟨J,hJx,hJy⟩ := Q.stageData_of_model S T H (fun i => hZ i i.property)
    (fun q hq h => ⟨⟨q,hcover q hq (.inl h)⟩,rfl⟩) hST f hx hy hbase hr hs
  exact ⟨Z,hbounded,Q,T,J,hST,hJx,hJy,f,hx,hy,hbase⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

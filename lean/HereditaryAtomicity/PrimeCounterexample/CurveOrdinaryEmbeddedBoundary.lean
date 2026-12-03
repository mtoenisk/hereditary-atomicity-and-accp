import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryStageBoundary
import HereditaryAtomicity.PrimeCounterexample.CurveStageData

/-! # Intrinsic fraction-field arithmetic for two scheduled stages -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open OrdinaryPresentation CharTwoCounterexample
open scoped Polynomial WithZero

variable {p : ℕ} [Fact p.Prime]
local instance (S : Stage (CurveSeed.Ring p) (CommonField p) p) :
    FunctionField (ZMod p) (FractionRing S.ring) := functionField_of_stage p S

private theorem boundary_at_fractionfields {A B K L ι : Type*}
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Field K] [Field L] [Fintype ι]
    [Algebra (CurveSeed.Ring p) A] [Algebra (CurveSeed.Ring p) B]
    [Algebra (CurveSeed.Ring p) K] [Algebra (CurveSeed.Ring p) L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [IsScalarTower (CurveSeed.Ring p) A K] [IsScalarTower (CurveSeed.Ring p) B L]
    [Algebra (RatFunc (ZMod p)) K] [Algebra (RatFunc (ZMod p)) L]
    [IsScalarTower (CurveSeed.Ring p) (RatFunc (ZMod p)) K]
    [IsScalarTower (CurveSeed.Ring p) (RatFunc (ZMod p)) L]
    [FunctionField (ZMod p) K] [FunctionField (ZMod p) L]
    [Algebra.IsSeparable (RatFunc (ZMod p)) K] [Algebra.IsSeparable (RatFunc (ZMod p)) L]
    (i : A →ₐ[CurveSeed.Ring p] B) (hi : Function.Injective i)
    (P : OnePole.RationalInfinity (ZMod p) K) {e : A}
    {I : ι ↪ Ideal A} {U : Finset (AlgebraicClosure (ZMod p))ˣ} {r : ℕ}
    (Q : CurveEquation p e (P.point.valuation K) I U r)
    (hP : 0 < (P.point.valuation K (algebraMap A K e)).log)
    (f : Q.affine ≃ₐ[CurveSeed.Ring p] B) (hbase : ∀ a : A, f (algebraMap A Q.affine a) = i a) :
    ∃ upper : OnePole.RationalInfinity (ZMod p) L,
      (upper.point.valuation L (algebraMap B L (f (endpoint e 0 Q.lower Q.m Q.n)))).log =
        Q.n * (P.point.valuation K (algebraMap A K e)).log ∧
      (upper.point.valuation L (algebraMap B L (f (ratio e 0 Q.lower Q.m Q.n)))).log =
        Q.m * (P.point.valuation K (algebraMap A K e)).log := by
  let j := (algebraMap B L).comp i.toRingHom
  have hj : Function.Injective j := (IsFractionRing.injective B L).comp hi
  let g : K →+* L := IsFractionRing.lift hj
  let : Algebra K L := g.toAlgebra
  have hg (a : A) : algebraMap K L (algebraMap A K a) = algebraMap B L (i a) :=
    IsFractionRing.lift_algebraMap hj a
  have : IsScalarTower (CurveSeed.Ring p) K L :=
    IsScalarTower.of_algebraMap_eq (R := CurveSeed.Ring p) (S := K) (A := L) fun c => by
      rw [IsScalarTower.algebraMap_apply (CurveSeed.Ring p) A K, hg, i.commutes,
        ← IsScalarTower.algebraMap_apply (CurveSeed.Ring p) B L]
  have := ratFunc_tower_of_seed p (F := K) (G := L)
  let : Algebra A B := i.toRingHom.toAlgebra
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective ..).mpr hi
  let : Algebra A L := j.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := L) fun _ => rfl
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := K) (A := L) fun a => (hg a).symm
  let : Algebra (ZMod p) K := ((algebraMap (CurveSeed.Ring p) K).comp Polynomial.C).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := ZMod p) (S := CurveSeed.Ring p) (A := K) fun _ => rfl
  let : Algebra (ZMod p) L := ((algebraMap (CurveSeed.Ring p) L).comp Polynomial.C).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := ZMod p) (S := CurveSeed.Ring p) (A := L) fun _ => rfl
  let fA : Q.affine ≃ₐ[A] B := AlgEquiv.ofRingEquiv (f := f.toRingEquiv) hbase
  exact Q.boundary_of_model (L := L) P hP fA

set_option maxHeartbeats 800000 in
/-- A base-fixing affine presentation gives the rational point at infinity
on the actual next fraction field, together with its two coordinate orders. -/
theorem CurveEquation.embedded_boundary (S T : Stage (CurveSeed.Ring p) (CommonField p) p)
    (P : OnePole.RationalInfinity (ZMod p) (FractionRing S.ring))
    {ι : Type*} [Fintype ι] {I : ι ↪ Ideal S.ring} {U : Finset (AlgebraicClosure (ZMod p))ˣ} {r : ℕ}
    (Q : CurveEquation p S.endpoint (P.point.valuation (FractionRing S.ring)) I U r)
    (hP : 0 < (P.point.valuation _ (algebraMap S.ring (FractionRing S.ring) S.endpoint)).log)
    (hST : S.ring ≤ T.ring) (f : Q.affine ≃ₐ[CurveSeed.Ring p] T.ring)
    (hx : f (endpoint S.endpoint 0 Q.lower Q.m Q.n) = T.endpoint)
    (hy : f (ratio S.endpoint 0 Q.lower Q.m Q.n) = T.ratio)
    (hbase : ∀ a : S.ring, (f (algebraMap S.ring Q.affine a) : CommonField p) = a) :
    ∃ upper : OnePole.RationalInfinity (ZMod p) (FractionRing T.ring),
      (upper.point.valuation _ (algebraMap T.ring (FractionRing T.ring) T.endpoint)).log =
        Q.n * (P.point.valuation _ (algebraMap S.ring (FractionRing S.ring) S.endpoint)).log ∧
      (upper.point.valuation _ (algebraMap T.ring (FractionRing T.ring) T.ratio)).log =
        Q.m * (P.point.valuation _ (algebraMap S.ring (FractionRing S.ring) S.endpoint)).log := by
  obtain ⟨upper,hu,hv⟩ := boundary_at_fractionfields (L := FractionRing T.ring)
    (Subalgebra.inclusion hST) (Subalgebra.inclusion_injective hST)
    P Q hP f (fun a => Subtype.ext (hbase a))
  exact ⟨upper,hx ▸ hu,hy ▸ hv⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

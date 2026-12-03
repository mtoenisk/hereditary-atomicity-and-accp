import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryGeometry
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreRamification
import HereditaryAtomicity.PrimeCounterexample.CurveSeed
import HereditaryAtomicity.PrimeCounterexample.CurveGeometricRun

/-! # Reduced pullbacks over the zero of the fixed polynomial seed

The prime `(X)` has residue degree one. Every ordinary round therefore protects
all primes that meet its pullback, including points where the current endpoint
has already become a unit.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open Polynomial OrdinaryPresentation OrdinaryFibreRamification
open scoped Polynomial WithZero

variable {p : ℕ} [Fact p.Prime]

/-- The pullback of each protected maximal ideal is reduced in the chosen
affine model, whether the old endpoint vanishes there or not. -/
theorem CurveEquation.protected_radical {A K ι : Type*} [CommRing A] [Field K]
    [Algebra A K] [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A] [Fintype ι]
    {e : A} {v : Valuation K ℤᵐ⁰} {I : ι ↪ Ideal A}
    {twists : Finset (AlgebraicClosure (ZMod p))ˣ} {r : ℕ}
    (Q : CurveEquation p e v I twists r) (j : ι) (hj : (I j).IsMaximal) :
    ((I j).map (algebraMap A Q.affine)).IsRadical := by
  let := hj
  let k := A ⧸ I j
  let : Field k := Ideal.Quotient.field (I j)
  let : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  let f : A →+* k := Ideal.Quotient.mk (I j)
  have hsep := Q.residue_separable hj
  change (ordinarySpecialization (f e) (Q.lower.map f) Q.m Q.n).Separable at hsep
  have hker : RingHom.ker (algebraMap A k) = I j := Ideal.mk_ker
  rw [← hker]
  apply radical_map_of_reduced_fibre (k := k) (Ideal.Quotient.mk_surjective (I := I j))
  apply reduced_specialization e 0 Q.lower Q.m_pos Q.degree_lt
  · intro he
    change f e = 0 at he
    refine ⟨by simp [coeff_map, Q.constant], fun h => Q.tame ((CharP.cast_eq_zero_iff k p Q.m).mp h), ?_⟩
    change (endpointZeroPolynomial (f 0) (Q.lower.map f) Q.n).Separable
    simpa only [ordinarySpecialization, ite_eq_left he, endpointZeroPolynomial, map_zero, sub_zero] using hsep
  · intro he
    change f e ≠ 0 at he
    change (ratioEliminant (f e) (f 0) (Q.lower.map f) Q.m Q.n).Separable
    simpa only [ordinarySpecialization, ite_eq_right he, map_zero] using hsep

/-- The zero of the seed coordinate is a rational point, so every prime
containing that coordinate lies on the list from round one onward. -/
theorem mem_pointsOverDegreeLE_of_seed_zero {A : Type*} [CommRing A] [Algebra (CurveSeed.Ring p) A]
    (q : Ideal A) [q.IsPrime] (hz : algebraMap (CurveSeed.Ring p) A X ∈ q) (n : ℕ) :
    q ∈ CurveSeed.pointsOverDegreeLE p A (n+1) := by
  let P : Ideal (CurveSeed.Ring p) := Ideal.span {X}
  have hP : P.IsMaximal := by
    have h := RingHom.ker_isMaximal_of_surjective (evalRingHom (0 : ZMod p))
      (fun c => ⟨C c, eval_C⟩)
    simpa only [ker_evalRingHom, map_zero, sub_zero, P] using h
  have hle : P ≤ q.under (CurveSeed.Ring p) := (Ideal.span_singleton_le_iff_mem _).mpr hz
  have hq : (q.under (CurveSeed.Ring p)).IsPrime := inferInstance
  let : q.LiesOver P := ⟨hP.eq_of_le hq.ne_top hle⟩
  refine ⟨P, hP, ?_, inferInstance, inferInstance⟩
  change Module.finrank (ZMod p) ((ZMod p)[X] ⧸ Ideal.span {(X : (ZMod p)[X])}) ≤ n+1
  rw [finrank_quotient_span_eq_natDegree, natDegree_X]
  omega

private theorem radical_image_of_equiv {A B C : Type*}
    [CommRing A] [CommRing B] [CommRing C] (q : Ideal A)
    (f : A →+* B) (g : A →+* C) (e : B ≃+* C) (hcomp : e.toRingHom.comp f = g)
    (hq : (q.map f).IsRadical) : (q.map g).IsRadical := by
  have htop := hq.comap (f := e.symm)
  rw [Ideal.comap_symm] at htop
  change ((q.map f).map e.toRingHom).IsRadical at htop
  rwa [Ideal.map_map, hcomp] at htop

local instance seedRadicalCharP (S : FixedStage p) : CharP S.ring p := S.ring.val.toRingHom.charP Subtype.val_injective p
local instance seedRadicalAlgebra (S : FixedStage p) : Algebra (ZMod p) S.ring := ZMod.algebra _ _
attribute [local instance] finiteType_of_stage

/-- The actual map of embedded stages pulls back every protected closed
point to a reduced fibre. -/
theorem OrdinaryRound.protected_radical {r : ℕ} {s t : GeometricStage p}
    (round : OrdinaryRound p r s t) (q : Ideal s.1.ring) (h : q ∈ round.protected) :
    (q.map (Subalgebra.inclusion round.ordinary.le).toRingHom).IsRadical := by
  let j : round.protected := ⟨q,h⟩
  have hrad := round.equation.protected_radical j (round.maximal q h)
  change (q.map (algebraMap s.1.ring round.equation.affine)).IsRadical at hrad
  let e := round.model.toRingEquiv
  have hcomp : e.toRingHom.comp (algebraMap s.1.ring round.equation.affine) =
      (Subalgebra.inclusion round.ordinary.le).toRingHom :=
    RingHom.ext fun a => Subtype.ext (round.fixes a)
  exact radical_image_of_equiv q _ _ e hcomp hrad

/-- At every positive round all closed points above `X = 0` have radical
extension along the actual ordinary inclusion into the next embedded ring. -/
theorem OrdinaryRound.seed_zero_radical {n : ℕ} {s t : GeometricStage p}
    (round : OrdinaryRound p (n+1) s t) (q : Ideal s.1.ring) [q.IsMaximal]
    (hz : algebraMap (CurveSeed.Ring p) s.1.ring X ∈ q) :
    (q.map (Subalgebra.inclusion round.ordinary.le).toRingHom).IsRadical :=
  round.protected_radical q (round.bounded q (mem_pointsOverDegreeLE_of_seed_zero q hz n))

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

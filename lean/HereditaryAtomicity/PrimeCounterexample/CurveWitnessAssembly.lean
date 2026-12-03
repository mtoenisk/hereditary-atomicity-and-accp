import HereditaryAtomicity.PrimeCounterexample.FixedFieldCurve
import HereditaryAtomicity.PrimeCounterexample.CurveGeometricAtomicity

/-! # All fixed-field curve conclusions for one scheduled union -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open CharTwoCounterexample
open scoped RatFunc
variable {p : ℕ} [Fact p.Prime]
local instance witnessRatFuncDecidableEq : DecidableEq (RatFunc (ZMod p)) := Classical.decEq _

/-- The seed, ordinary rounds, and balanced rounds belong to the same
embedded run. Small-divisor descent at its finite stages gives every
fixed-field conclusion for its own endpoints and ratios. -/
theorem Run.fixedFieldCurve_of_smallBlocks (T : Run (fun s : GeometricStage p => s.1))
    [CharP T.domain p] [Algebra (ZMod p) T.domain] [af : Algebra (ZMod p) (FractionRing T.domain)]
    (hseed : (T.stage 0).1 = seedStage p)
    (O : ∀ i, OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1)))
    (hbalanced : ∀ i w, job (fun s : GeometricStage p => s.1) i (fun j => T.stage j) = some w →
      ∃ a : (T.stage i).1.Request, (a.val : CommonField p) = w ∧
        Nonempty (BalancedRoundModel p (T.stage i).1 (T.prepared i).1 a))
    (hsmall : ∀ f : T.domain, f ≠ 0 → 0 < T.poleLength.degree f →
      HasSmallBlockDivisors T.poleLength (ZMod p) T.ratio f) :
    FixedFieldCurve p T.domain T.endpoint T.ratio := by
  obtain rfl := Subsingleton.elim af
    (OreLocalization.instAlgebra : Algebra (ZMod p) (FractionRing T.domain))
  let P (i : ℕ) := (T.stage i).2.infinity
  obtain ⟨_, hnorm, hint, htrans, hdim, hdeg, _, hconst⟩ := T.fixedField_curve_invariants p P
  obtain ⟨hHA, hweak, _, hstrict, haccp, hsubs⟩ :=
    T.factorization_of_geometric_smallBlocks hseed O hbalanced hsmall
  have h₀ := T.endpoint_zero_eq_seed p hseed
  have hne (i : ℕ) : T.endpoint i ≠ 0 := by
    intro h
    apply (T.stage i).1.primitive 0
    rw [zero_pow (Fact.out : p.Prime).ne_zero]
    exact (congrArg Subtype.val h).symm
  have hscalar (c : ZMod p) :
      algebraMap (CurveSeed.Ring p) T.domain (Polynomial.C c) = algebraMap (ZMod p) T.domain c :=
    DFunLike.congr_fun (Subsingleton.elim
      ((algebraMap (CurveSeed.Ring p) T.domain).comp (Polynomial.C : ZMod p →+* CurveSeed.Ring p))
      (algebraMap (ZMod p) T.domain)) c
  refine ⟨hnorm, hint, h₀, by simpa only [h₀] using htrans, hdim, hdeg, hconst, ?_, hHA, hweak, ?_,
    T.endpoint_eq_mul_ratio, hstrict, haccp, T.return_of_geometric_smallBlocks hseed O hsmall, hsubs⟩
  · intro x
    simpa only [hscalar] using T.isUnit_iff_nonzero_constant P x
  · intro i
    obtain ⟨he, _, hy, _⟩ := T.geometric_budget hseed O i
    have hpos : 0 < T.poleLength.degree (T.endpoint i) := by linarith
    exact ⟨⟨hne i, fun h => hpos.ne' (T.poleLength.map_unit _ h)⟩,
      right_ne_zero_of_mul ((T.endpoint_eq_mul_ratio i).symm.trans_ne (hne i)),
      fun h => hy.ne' (T.poleLength.map_unit _ h)⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

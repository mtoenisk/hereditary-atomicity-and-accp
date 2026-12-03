import HereditaryAtomicity.PrimeCounterexample.CurveEmbeddedDivisors
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinarySeedRadical
import HereditaryAtomicity.PrimeCounterexample.CurveGeometricBudget
import HereditaryAtomicity.PrimeCounterexample.CurvePoleBlocks
import HereditaryAtomicity.PrimeCounterexample.CurveRunOrders

/-! # Small-divisor blocks for the protected fixed-field run

For a dividend at any old stage, take a common protected tail for its
finite zero divisor. Enlarge the starting index by the numerical cutoff.
The ordinary equation on each subsequent round now gives divisor descent
inside its embedded affine model, and the balanced preparation gap removes
the intervening factor.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule.Run

open CharTwoCounterexample StageUnion SmallDivisorDescent DivisorCutoff IsDedekindDomain

variable {p : ℕ} [Fact p.Prime]
attribute [local instance] Stage.dedekind

/-- The finite divisor of `f` can be registered as soon as it appears.
Each old zero and its later lifts are tested in the prepared stage of the
respective ordinary round. -/
theorem geometric_small_blocks (T : Run (fun s : GeometricStage p => s.1))
    [Algebra (ZMod p) T.domain] (hseed : (T.stage 0).1 = seedStage p)
    (O : ∀ i, OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1)))
    (hgap : ∀ i (b : (T.prepared i).1.ring), (b : CommonField p) ∉ T.rings i →
      1 ≤ (T.prepared i).1.poleLength.degree b)
    {j : ℕ} (f : T.rings j) (hf : f ≠ 0)
    (hzeros : ∃ first ≥ j, ∃ N : ℕ, ∀ i (_ : first ≤ i) (hji : j ≤ i),
      let f' := Subalgebra.inclusion ((T.rings.monotone hji).trans (T.before i).le) f
      ∀ P : HeightOneSpectrum (T.prepared i).1.ring, f' ∈ P.asIdeal →
        P.asIdeal ∈ (O i).protected ∧ ord P f' ≤ N) :
    HasSmallBlockDivisors T.poleLength (ZMod p) T.ratio (inclusion T.rings j f) := by
  obtain ⟨first, hjf, N, hZ⟩ := hzeros
  let size := (T.stage j).1.poleLength.degree f
  let c := ordinaryDivisorCutoff first N size
  have hfc : first ≤ c := le_max_left ..
  have hjc := hjf.trans hfc
  let fc : T.rings c := Subalgebra.inclusion (T.rings.monotone hjc) f
  have hfc0 : fc ≠ 0 := (map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr hf
  change HasSmallBlockDivisors T.poleLength (ZMod p) T.ratio (inclusion T.rings c fc)
  apply T.hasSmallBlockDivisors_of_curve_poles c N fc hfc0 (T.stage c).2.infinity (fun i _ => hgap i)
  intro i hci g hg hsmall
  let S := (T.prepared i).1
  let B := (T.stage (i+1)).1
  have hji := hjc.trans hci
  let incl := Subalgebra.inclusion ((T.rings.monotone hji).trans (T.before i).le)
  let f' := incl f
  have hf' : f' ≠ 0 := (map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr hf
  have hsz : S.poleLength.degree f' = size :=
    Stage.poleLength_inclusion (T.stage j).1 S _ f
  have hcut : ordinaryDivisorCutoff first N (S.poleLength.degree f') < i+1 := by
    rw [hsz]
    exact Nat.lt_succ_of_le hci
  have hold : 1 ≤ S.poleLength.degree S.endpoint := by
    have hi := (T.geometric_budget hseed O i).1
    have hi' : 7 < (T.stage i).1.poleLength.degree (T.stage i).1.endpoint :=
      hi.trans_eq (T.poleLength_inclusion i (T.stage i).1.endpoint)
    have hinc := Stage.poleLength_inclusion (T.stage i).1 S (T.before i).le (T.stage i).1.endpoint
    have he : Subalgebra.inclusion (T.before i).le (T.stage i).1.endpoint = S.endpoint :=
      Subtype.ext (T.frozen_endpoint i).symm
    rw [he] at hinc
    linarith only [hi', hinc]
  have hnew : 1 ≤ B.poleLength.degree B.endpoint := by
    have hi := (T.geometric_budget hseed O (i+1)).1
    have hi' : 7 < B.poleLength.degree B.endpoint :=
      hi.trans_eq (T.poleLength_inclusion (i+1) B.endpoint)
    linarith only [hi']
  have hzero := hZ i (hfc.trans hci) hji
  exact (O i).equation.embedded_ordinary_divisor_descent S B (T.prepared i).2 (T.stage (i+1)).2
    (O i).ordinary.le (O i).model (O i).endpoint_eq (O i).ratio_eq (O i).fixes
    hf' hg hsmall hold hnew hcut
    (fun P hP => (O i).protected_radical _ (hzero P hP).1) (fun P hP => (hzero P hP).2)

/-- Every nonzero dividend in the actual scheduled union has a bounded block
description for all its sufficiently small positive divisors. The protected
zero lists and their multiplicity bounds come from the chosen local models. -/
theorem hasSmallBlockDivisors_of_geometric_rounds (T : Run (fun s : GeometricStage p => s.1))
    [Algebra (ZMod p) T.domain] (hseed : (T.stage 0).1 = seedStage p)
    (O : ∀ i, OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1)))
    (B : ∀ i, ∃ a : (T.stage (i+1)).1.Request,
      Nonempty (BalancedRoundModel p (T.stage (i+1)).1 (T.prepared (i+1)).1 a))
    (hgap : ∀ i (b : (T.prepared i).1.ring), (b : CommonField p) ∉ T.rings i →
      1 ≤ (T.prepared i).1.poleLength.degree b)
    (f : T.domain) (hf : f ≠ 0) : HasSmallBlockDivisors T.poleLength (ZMod p) T.ratio f := by
  obtain ⟨j, hj⟩ := (mem_ring T.rings).mp f.property
  let w : T.rings j := ⟨f, hj⟩
  have hw : w ≠ 0 := fun h => hf (Subtype.ext (congrArg (fun x : T.rings j => (x : CommonField p)) h))
  exact T.geometric_small_blocks hseed O hgap w hw (T.eventual_prepared_zero_bounds O B j w hw)

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule.Run

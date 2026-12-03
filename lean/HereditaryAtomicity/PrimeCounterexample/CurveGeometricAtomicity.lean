import HereditaryAtomicity.PrimeCounterexample.CurveScheduledWeakACCP
import HereditaryAtomicity.PrimeCounterexample.CurveBalancedModel
import HereditaryAtomicity.PrimeCounterexample.CurveGeometricBudget
import HereditaryAtomicity.PrimeCounterexample.CurveRunSeparation

/-! # Factorization in the geometric run of the prime-field curve

The retained ordinary and balanced presentations supply every point lift,
every balanced relation and the separating property of ordered ratio blocks.
The remaining size input is the description of sufficiently small divisors of
each fixed positive-size dividend as bounded ratio blocks.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open CharTwoCounterexample Factorization

variable {p : ℕ} [Fact p.Prime]

/-- The exponents and affine equivalence of an actual balanced round furnish
the presented repair required by the geometric survival argument. -/
theorem BalancedRoundModel.presentedRepair {S U : FixedStage p} {a : S.Request}
    (M : BalancedRoundModel p S U a) : S.PresentedRepair U (a.val : CommonField p) := by
  obtain ⟨hsum, _, _, _, hmp, hm, hn⟩ := M.exponents
  exact ⟨a, M.m, M.n, M.affine, rfl, hm, hn, hmp,
    by rw [hsum]; exact dvd_mul_right p M.auxPrime, M.fixes⟩

/-- The two ordinary branches continue every geometric endpoint zero, one
at the new endpoint and the other at the new ratio. -/
theorem OrdinaryRound.endpoint_and_ratio_lifts {s t : GeometricStage p} {i : ℕ}
    (O : OrdinaryRound p i s t) :
    s.1.LiftsEndpoint t.1 O.ordinary.le ∧
      ∀ φ : s.1.ring →+* AlgebraicClosure (ZMod p), φ s.1.endpoint = 0 →
        ∃ ψ : t.1.ring →+* AlgebraicClosure (ZMod p),
          ψ.comp (Subalgebra.inclusion O.ordinary.le).toRingHom = φ ∧ ψ t.1.ratio = 0 :=
  O.equation.lifts_of_equiv O.ordinary O.model O.endpoint_eq O.ratio_eq O.fixes

/-- The same small-divisor description and the actual ordinary rounds give
elementwise Frobenius return to each non-ACCP subring of this union. -/
theorem Run.return_of_geometric_smallBlocks (T : Run (fun s : GeometricStage p => s.1))
    [CharP T.domain p] [Algebra (ZMod p) T.domain]
    (hseed : (T.stage 0).1 = seedStage p)
    (O : ∀ i, OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1)))
    (hsmall : ∀ f : T.domain, f ≠ 0 → 0 < T.poleLength.degree f →
      HasSmallBlockDivisors T.poleLength (ZMod p) T.ratio f)
    (S : Subring T.domain) (hS : ¬ WfDvdMonoid S) (v : T.domain) :
    ∃ a : ℕ, v^(p^a) ∈ S :=
  T.elementwise_return_of_separating_curve_blocks (fun i => (T.stage i).2.infinity)
    (fun i => (T.geometric_budget hseed O i).2.2.1) hsmall (T.ordered_blocks_separate O) S hS v

/-- In the fair geometric tower, small-divisor descent implies hereditary
atomicity, weak ACCP, strong atomicity, and the Frobenius-image classification
of the integrally closed subrings failing ACCP. -/
theorem Run.factorization_of_geometric_smallBlocks (T : Run (fun s : GeometricStage p => s.1))
    [CharP T.domain p] [Algebra (ZMod p) T.domain] [Algebra (ZMod p) (FractionRing T.domain)]
    (hseed : (T.stage 0).1 = seedStage p)
    (O : ∀ i, OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1)))
    (hbalanced : ∀ i w, job (fun s : GeometricStage p => s.1) i (fun j => T.stage j) = some w →
      ∃ a : (T.stage i).1.Request, (a.val : CommonField p) = w ∧
        Nonempty (BalancedRoundModel p (T.stage i).1 (T.prepared i).1 a))
    (hsmall : ∀ f : T.domain, f ≠ 0 → 0 < T.poleLength.degree f →
      HasSmallBlockDivisors T.poleLength (ZMod p) T.ratio f) :
    IsHereditarilyAtomic T.domain ∧ IsWeakACCP T.domain ∧ IsStronglyAtomicDomain T.domain ∧
      StrictMono (fun i => Ideal.span {T.endpoint i}) ∧ ¬ WfDvdMonoid T.domain ∧
      ∀ S : Subring T.domain, IsIntegrallyClosed S → IsWeakACCP S ∧
        (¬ WfDvdMonoid S → ∃ b : ℕ, S = (iterateFrobenius T.domain p b).range) := by
  apply T.factorization_of_scheduled_curve (fun i => (T.stage i).2.infinity)
    (fun i => (O i).endpoint_and_ratio_lifts.1) (fun i => (O i).endpoint_and_ratio_lifts.2)
    (fun i => (T.geometric_budget hseed O i).2.2.1) hsmall
    (fun i => (T.stage i).2.radical) hseed _ (T.ordered_blocks_separate O)
  intro i w hw
  obtain ⟨a, rfl, ⟨M⟩⟩ := hbalanced i w hw
  exact M.presentedRepair

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

import HereditaryAtomicity.PrimeCounterexample.CurveOrderBounds
import HereditaryAtomicity.PrimeCounterexample.CurveBalancedRadical
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinarySeedRadical

/-! # Eventual protection of the divisor of each scheduled affine function

A single bound on the seed degrees of a dividend's original zero set
puts every later zero on the protected list. The multiplicity bound at
that cutoff is preserved across each ordinary step and the subsequent
balanced preparation.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open IsDedekindDomain CharTwoCounterexample.SmallDivisorDescent

variable {p : ℕ} [Fact p.Prime]
attribute [local instance] Stage.dedekind Stage.finite

/-- Every positive round serves a request. Thus an existence statement
returning its model on scheduled jobs gives a model at every positive
preparation, independently of the requested lower bound on the auxiliary prime. -/
theorem Run.positive_balanced_models (T : Run (fun s : GeometricStage p => s.1))
    {cutoff : ℕ → (s : GeometricStage p) → s.1.Request → ℕ}
    (hb : ∀ i w, job (fun s : GeometricStage p => s.1) i (fun j => T.stage j) = some w →
      ∃ a : (T.stage i).1.Request, (a.val : CommonField p) = w ∧
        ∃ M : BalancedRoundModel p (T.stage i).1 (T.prepared i).1 a,
          cutoff i (T.stage i) a ≤ M.auxPrime) (i : ℕ) :
    ∃ a : (T.stage (i+1)).1.Request, Nonempty (BalancedRoundModel p (T.stage (i+1)).1 (T.prepared (i+1)).1 a) := by
  obtain ⟨a, _, M, _⟩ := hb (i+1) _ rfl
  exact ⟨a, ⟨M⟩⟩

set_option maxHeartbeats 700000 in
/-- The two numerical hypotheses for ordinary divisor descent hold from a
single round onward, for every height-one zero in each prepared stage.
The dividend may be any nonzero element of any one ordinary stage. -/
theorem Run.eventual_prepared_zero_bounds (T : Run (fun s : GeometricStage p => s.1))
    (O : ∀ i, OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1)))
    (B : ∀ i, ∃ a : (T.stage (i+1)).1.Request,
      Nonempty (BalancedRoundModel p (T.stage (i+1)).1 (T.prepared (i+1)).1 a))
    (j : ℕ) (f : T.rings j) (hf : f ≠ 0) :
    ∃ first ≥ j, ∃ N : ℕ, ∀ i (_hi : first ≤ i) (hji : j ≤ i),
      let f' := Subalgebra.inclusion ((T.rings.monotone hji).trans (T.before i).le) f
      ∀ P : HeightOneSpectrum (T.prepared i).1.ring, f' ∈ P.asIdeal →
        P.asIdeal ∈ (O i).protected ∧ ord P f' ≤ N := by
  have hsource : IsDedekindDomain (T.rings j) := (T.stage j).1.dedekind
  obtain ⟨d, hd⟩ := exists_seed_degree_bound p f hf
  let c := max j d
  have hjc : j ≤ c := Nat.le_max_left _ _
  have hdc : d ≤ c := Nat.le_max_right _ _
  let lift (i) (hi : j ≤ i) : T.rings j →ₐ[CurveSeed.Ring p] (T.prepared i).1.ring :=
    Subalgebra.inclusion ((T.rings.monotone hi).trans (T.before i).le)
  have protectedAt (i) (hci : c ≤ i) (hji : j ≤ i)
      (P : HeightOneSpectrum (T.prepared i).1.ring) (hP : lift i hji f ∈ P.asIdeal) :
      P.asIdeal ∈ (O i).protected :=
    (O i).bounded _ (zero_mem_pointsOverDegreeLE_of_inclusion
      ((T.rings.monotone hji).trans (T.before i).le) _ hd ((hdc.trans hci).trans (Nat.le_succ i)) P hP)
  have hf' : lift c hjc f ≠ 0 := (map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr hf
  obtain ⟨N, hN⟩ := exists_zero_order_bound (lift c hjc f) hf'
  refine ⟨c, hjc, N, ?_⟩
  intro i hci hji
  dsimp only
  intro P hP
  refine ⟨protectedAt i hci hji P hP, ?_⟩
  have bound (k : ℕ) (hck : c ≤ k) (Q : HeightOneSpectrum (T.prepared k).1.ring)
      (hQ : lift k (hjc.trans hck) f ∈ Q.asIdeal) :
      ord Q (lift k (hjc.trans hck) f) ≤ N := by
    induction k, hck using Nat.le_induction with
    | base => exact hN Q hQ
    | succ k hck ih =>
      obtain ⟨a, ⟨M⟩⟩ := B k
      let hOrd := (O k).ordinary.le
      let hPrep := (T.before (k+1)).le
      let fk := lift k (hjc.trans hck) f
      let g := Subalgebra.inclusion hOrd fk
      have hOrder : ∀ Q : HeightOneSpectrum (T.stage (k+1)).1.ring, g ∈ Q.asIdeal → ord Q g ≤ N :=
        order_bound_of_radical_inclusion hOrd fk ih (fun Q hQ =>
          (O k).protected_radical Q.asIdeal (protectedAt k hck (hjc.trans hck) Q hQ))
      exact order_bound_of_radical_inclusion hPrep g hOrder
        (fun Q _ => M.map_radical hPrep Q.asIdeal Q.isPrime.isRadical Q.ne_bot) Q hQ
  exact bound i hci P hP

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

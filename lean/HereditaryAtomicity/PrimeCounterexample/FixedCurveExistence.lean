import HereditaryAtomicity.PrimeCounterexample.CurveFixedFloor
import HereditaryAtomicity.PrimeCounterexample.CurveRunBlocks
import HereditaryAtomicity.PrimeCounterexample.CurveWitnessAssembly
import HereditaryAtomicity.PrimeCounterexample.HayesFiniteFields

/-! # The fixed-field witness from the prescribed irreducible count -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample

open CurveSchedule

/-- The affine floor and the chosen balanced and ordinary models yield the
fixed-field counterexample on this same scheduled union. -/
theorem CurveSchedule.Run.fixedFieldCurve_of_floor_run {p : ℕ} [Fact p.Prime]
    (T : Run (fun s : GeometricStage p => s.1))
    [CharP T.domain p] [Algebra (ZMod p) T.domain] [Algebra (ZMod p) (FractionRing T.domain)]
    (hseed : (T.stage 0).1 = seedStage p)
    (O : ∀ i, OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1)))
    {cutoff : ℕ → (s : GeometricStage p) → s.1.Request → ℕ}
    (hrep : ∀ i w, job (fun s : GeometricStage p => s.1) i (fun j => T.stage j) = some w →
      ∃ a : (T.stage i).1.Request, (a.val : CommonField p) = w ∧
        ∃ M : BalancedRoundModel p (T.stage i).1 (T.prepared i).1 a, cutoff i (T.stage i) a ≤ M.auxPrime)
    (hgap : ∀ i (b : (T.prepared i).1.ring), (b : CommonField p) ∉ (T.stage i).1.ring →
      1 < (T.prepared i).1.poleLength.degree b) :
    FixedFieldCurve p T.domain T.endpoint T.ratio := by
  apply T.fixedFieldCurve_of_smallBlocks hseed O
  · intro i w h
    obtain ⟨a, ha, M, _⟩ := hrep i w h
    exact ⟨a, ha, ⟨M⟩⟩
  · intro f hf _
    exact T.hasSmallBlockDivisors_of_geometric_rounds hseed O (T.positive_balanced_models (cutoff := cutoff) hrep)
      (fun i b hb => (hgap i b hb).le) f hf

/-- Over a prescribed prime field, the finite-field counting theorem gives one
normal curve whose subrings, strict chain, constants, and units satisfy the
fixed-field counterexample. The statement quantifies over the actual affine
subalgebra of the chosen separable closure. -/
theorem exists_fixedFieldCurve_of_hsu (p : ℕ) [Fact p.Prime]
    (hsu : ∀ (k : Type) [Field k] [Fintype k] [CharP k p], HsuCoefficientEstimate k) :
    ∃ (D : Subalgebra (CurveSeed.Ring p) (CommonField p)) (e y : ℕ → D),
      letI : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
      letI : Algebra (ZMod p) D := ZMod.algebra D p
      letI : CharP (FractionRing D) p := IsFractionRing.charP_of_isFractionRing D p
      letI : Algebra (ZMod p) (FractionRing D) := ZMod.algebra _ p
      FixedFieldCurve p D e y := by
  classical
  obtain ⟨T, hseed, _, hmodels, hrep, hgap, _, _, _⟩ :=
    exists_fixed_field_run_with_floor p hsu (fun _ _ _ => 0)
  refine ⟨T.domain, T.endpoint, T.ratio, ?_⟩
  let : CharP T.domain p := T.domain.val.toRingHom.charP Subtype.val_injective p
  let : Algebra (ZMod p) T.domain := ZMod.algebra T.domain p
  let : CharP (FractionRing T.domain) p := IsFractionRing.charP_of_isFractionRing T.domain p
  let : Algebra (ZMod p) (FractionRing T.domain) := ZMod.algebra _ p
  exact T.fixedFieldCurve_of_floor_run (congrArg Sigma.fst hseed) (fun i => (hmodels i).some)
    (cutoff := fun _ _ _ => 0) hrep hgap

/-- The estimate over all residue fields suffices on the canonical fields of orders
$p^d$. The remaining premise is the reciprocal-root bound for their Hayes polynomials. -/
theorem exists_fixedFieldCurve_of_canonical_hayesRH (p : ℕ) [Fact p.Prime]
    (h : CanonicalHayesRH p) :
    ∃ (D : Subalgebra (CurveSeed.Ring p) (CommonField p)) (e y : ℕ → D),
      letI : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
      letI : Algebra (ZMod p) D := ZMod.algebra D p
      letI : CharP (FractionRing D) p := IsFractionRing.charP_of_isFractionRing D p
      letI : Algebra (ZMod p) (FractionRing D) := ZMod.algebra _ p
      FixedFieldCurve p D e y :=
  exists_fixedFieldCurve_of_hsu p fun k _ _ _ => hsuCoefficientEstimate_of_canonical_hayesRH p k h

end HereditaryAtomicity.PrimeCounterexample

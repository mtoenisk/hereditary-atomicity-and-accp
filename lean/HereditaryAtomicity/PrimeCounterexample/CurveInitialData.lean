import HereditaryAtomicity.PrimeCounterexample.CurveStageData
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# The initial curve in the fixed common field

The bottom subalgebra is the polynomial line. Its field of fractions has
degree one over the chosen rational function field, and the coordinate has
one simple zero and a pole of order one.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open Polynomial OrdinaryPresentation CharTwoCounterexample FunctionField FunctionField.Chart IsDedekindDomain
open scoped Polynomial RatFunc WithZero

private def rationalInfinityOfDegreeOne (k K : Type*) [Field k] [Field K]
    [Algebra k⟮X⟯ K] [Algebra k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
    [Algebra k K] [IsScalarTower k k[X] K] (hrank : Module.finrank k⟮X⟯ K = 1) :
    OnePole.RationalInfinity k K := by
  classical
  apply Classical.choice
  let A := inftyValuationSubring k
  let S := infiniteIntegers k K
  let m := IsLocalRing.maximalIdeal A
  have hm : m ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField (IsLocalRing.maximalIdeal.isMaximal A)
    (IsDiscreteValuationRing.not_isField A)
  have : FaithfulSMul A S := (IsIntegralClosure.isTorsionFree A K).to_faithfulSMul
  obtain ⟨Q, hmax, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) m
  have hQ : Q ≠ ⊥ := by
    intro h
    apply hm
    rw [Q.over_def m, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective A S)
  let v : HeightOneSpectrum S := ⟨Q, hmax.isPrime, hQ⟩
  let branches := IsDedekindDomain.primesOverFinset m S
  let weight (I : Ideal S) := (ramIdxInfty k K I : ℤ) * (I.inertiaDeg A : ℤ)
  have hmem : Q ∈ branches := (IsDedekindDomain.mem_primesOverFinset_iff hm S).mpr ⟨hmax.isPrime, hover⟩
  have hbranch : weight Q ≤ branches.sum weight :=
    Finset.single_le_sum (fun I _ => (show 0 ≤ weight I by dsimp [weight]; positivity)) hmem
  have hsum : branches.sum weight ≤ (1 : ℤ) := by
    simpa only [deg_polarDivisor_XK_eq_primesOverFinset_sum, hrank, Nat.cast_one]
      using deg_polarX_le_finrank k K
  have hf : (1 : ℤ) ≤ Q.inertiaDeg A := by exact_mod_cast Ideal.inertiaDeg_pos v.asIdeal A
  have he : 0 < (ramIdxInfty k K Q : ℤ) := by exact_mod_cast ramificationIdx_pos_over_infty k K v
  refine ⟨OnePole.rationalInfinityOfFullIndex k K v ?_⟩
  rw [hrank]
  have hle := hbranch.trans hsum
  dsimp only [weight] at hle
  exact_mod_cast (show (ramIdxInfty k K Q : ℤ) = 1 by nlinarith)

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

/-- The polynomial seed has fraction-field degree one over the rational base. -/
theorem seedStage_finrank (p : ℕ) [Fact p.Prime] :
    Module.finrank (RatFunc (ZMod p)) (FractionRing (seedStage p).ring) = 1 := by
  rw [IsFractionRing.finrank_eq (CurveSeed.Ring p) (RatFunc (ZMod p))
    (seedStage p).ring (FractionRing (seedStage p).ring)]
  exact (Algebra.botEquivOfInjective (seedMap_injective p)).toLinearEquiv.finrank_eq.trans
    (Module.finrank_self (CurveSeed.Ring p))

variable (p : ℕ) [Fact p.Prime]

local instance : CharP (seedStage p).ring p :=
  (seedStage p).ring.val.toRingHom.charP Subtype.val_injective p
local instance : Algebra (ZMod p) (seedStage p).ring := ZMod.algebra _ _
local instance : _root_.FunctionField (ZMod p) (FractionRing (seedStage p).ring) :=
  functionField_of_stage p (seedStage p)

/-- The affine line supplies a smooth seed with a reduced endpoint divisor and
a simple geometric zero given by evaluating the coordinate at zero. -/
private theorem seedStage_affine :
    Algebra.Smooth (ZMod p) (seedStage p).ring ∧
    (Ideal.span {(seedStage p).endpoint}).IsRadical ∧
    ∃ α : (seedStage p).ring →ₐ[ZMod p] AlgebraicClosure (ZMod p),
      α (seedStage p).endpoint = 0 ∧ ¬ CriticalAt α (seedStage p).endpoint := by
  let E : CurveSeed.Ring p ≃ₐ[ZMod p] (seedStage p).ring :=
    asPrimeAlgEquiv (Algebra.botEquivOfInjective (seedMap_injective p)).symm.toRingEquiv
  have hX : E X = (seedStage p).endpoint := rfl
  let : Algebra.Smooth (ZMod p) (CurveSeed.Ring p) := ⟨inferInstance, inferInstance⟩
  have hpX : Prime (E X) := (MulEquiv.prime_iff E).mpr prime_X
  let β : CurveSeed.Ring p →ₐ[ZMod p] AlgebraicClosure (ZMod p) := aeval 0
  have hc : ¬ CriticalAt β X := by
    let := β.toRingHom.toAlgebra
    apply (noncritical_iff_exists_derivation (k := ZMod p) (K := AlgebraicClosure (ZMod p)) X).mpr
    exact ⟨derivative', by simp⟩
  rw [← hX]
  refine ⟨Algebra.Smooth.of_equiv E, ((Ideal.span_singleton_prime hpX.ne_zero).mpr hpX).isRadical,
    β.comp E.symm.toAlgHom, ?_, noncritical_transfer E β X hc⟩
  change β (E.symm (E X)) = 0
  simp [β]

private theorem initialEndpoint_pole (P : OnePole.RationalInfinity (ZMod p)
    (FractionRing (seedStage p).ring)) :
    (P.point.valuation (FractionRing (seedStage p).ring)
      (algebraMap (seedStage p).ring _ (seedStage p).endpoint)).log = 1 := by
  let K := FractionRing (seedStage p).ring
  have he : algebraMap (seedStage p).ring K (seedStage p).endpoint =
      algebraMap (RatFunc (ZMod p)) K RatFunc.X := by
    change algebraMap (seedStage p).ring K
      (algebraMap (CurveSeed.Ring p) (seedStage p).ring Polynomial.X) = _
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply
      (CurveSeed.Ring p) (RatFunc (ZMod p)) K, RatFunc.algebraMap_X]
  rw [he]
  let x := Units.mk0 (XK (ZMod p) K) (XK_ne_zero (ZMod p) K)
  have hK : Module.finrank (RatFunc (ZMod p)) K = 1 := seedStage_finrank p
  have hx := OnePole.log_valuation_infty_eq_normDegree (ZMod p) K P x
  simpa only [x, Units.val_mk0, placeValuation, XK, Algebra.norm_algebraMap,
    hK, pow_one, RatFunc.intDegree_X] using hx

/-- The polynomial seed in the common separable closure, with its marked zero
and its unique rational place at infinity. -/
def initialData : StageData p (seedStage p) := by
  let K := FractionRing (seedStage p).ring
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  let : IsScalarTower (ZMod p) (CurveSeed.Ring p) K :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let P := rationalInfinityOfDegreeOne (ZMod p) K (seedStage_finrank p)
  let h := seedStage_affine p
  exact ⟨h.1, P, (initialEndpoint_pole p P).symm ▸ zero_lt_one, h.2.1, h.2.2.choose,
    h.2.2.choose_spec.1, h.2.2.choose_spec.2⟩

/-- The endpoint has pole order one in the embedded initial stage. -/
theorem initialData_pole : (initialData p).pole (seedStage p).endpoint = 1 :=
  initialEndpoint_pole p (initialData p).infinity

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

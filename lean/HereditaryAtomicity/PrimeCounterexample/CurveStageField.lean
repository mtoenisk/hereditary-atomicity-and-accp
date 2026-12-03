import HereditaryAtomicity.PrimeCounterexample.CurveScheduleSeed
import HereditaryAtomicity.CharTwoCounterexample.InfinityTower
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Algebraic.Integral

/-! # The fixed rational function field acting on each embedded stage field -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open scoped Polynomial
variable (p : ℕ) [Fact p.Prime]

private theorem fraction_injective {R B : Type*} [CommRing R] [CommRing B] [IsDomain B]
    [Algebra R B] (h : Function.Injective (algebraMap R B)) :
    Function.Injective (algebraMap R (FractionRing B)) := by
  rw [IsScalarTower.algebraMap_eq R B (FractionRing B)]
  exact (IsFractionRing.injective B (FractionRing B)).comp h

private theorem common_sep (F : Type*) [Field F] : Algebra.IsSeparable F (SeparableClosure F) :=
  inferInstance

private theorem seed_fraction_injective (A : Subalgebra (CurveSeed.Ring p) (CommonField p)) :
    Function.Injective (algebraMap (CurveSeed.Ring p) (FractionRing A)) := by
  exact fraction_injective (B := A) (fun _ _ h => seedMap_injective p (congrArg Subtype.val h))

/-- Extend the seed action to rational functions by taking quotients of
polynomials in the stage field. -/
scoped instance stageRatFuncAlgebra (A : Subalgebra (CurveSeed.Ring p) (CommonField p)) :
    Algebra (RatFunc (ZMod p)) (FractionRing A) :=
  (IsFractionRing.lift (K := (RatFunc (ZMod p))) (seed_fraction_injective p A)).toAlgebra

scoped instance stageRatFuncTower (A : Subalgebra (CurveSeed.Ring p) (CommonField p)) :
    IsScalarTower (CurveSeed.Ring p) (RatFunc (ZMod p)) (FractionRing A) :=
  IsScalarTower.of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap (K := (RatFunc (ZMod p)))
      (seed_fraction_injective p A) a).symm

attribute [local instance] FractionRing.liftAlgebra

/-- Rational-function actions obtained by extension along the same
polynomial seed commute with every intervening scalar tower. -/
theorem ratFunc_tower_of_seed {F G : Type*} [Field F] [Field G]
    [Algebra (CurveSeed.Ring p) F] [Algebra (CurveSeed.Ring p) G] [Algebra F G]
    [IsScalarTower (CurveSeed.Ring p) F G] [Algebra (RatFunc (ZMod p)) F] [Algebra (RatFunc (ZMod p)) G]
    [IsScalarTower (CurveSeed.Ring p) (RatFunc (ZMod p)) F]
    [IsScalarTower (CurveSeed.Ring p) (RatFunc (ZMod p)) G] :
    IsScalarTower (RatFunc (ZMod p)) F G := by
  apply IsScalarTower.of_algebraMap_eq'
  apply IsFractionRing.ringHom_ext (A := CurveSeed.Ring p)
  intro a
  simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]

scoped instance stageRatFuncSep (A : Subalgebra (CurveSeed.Ring p) (CommonField p)) :
    Algebra.IsSeparable (RatFunc (ZMod p)) (FractionRing A) := by
  have := ratFunc_tower_of_seed p (F := FractionRing A) (G := CommonField p)
  let : Algebra.IsSeparable (RatFunc (ZMod p)) (CommonField p) := common_sep (RatFunc (ZMod p))
  exact Algebra.isSeparable_tower_bot_of_isSeparable (RatFunc (ZMod p)) (FractionRing A) (CommonField p)

private theorem finite_field_of_finite_ring {R A K L : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Field K] [Field L] [Algebra R A] [FaithfulSMul R A]
    [Algebra R K] [IsFractionRing R K] [Algebra A L] [IsFractionRing A L]
    [Algebra R L] [IsScalarTower R A L] [Algebra K L] [IsScalarTower R K L]
    [Module.Finite R A] : Module.Finite K L :=
  Module.Finite.of_isLocalization R A (nonZeroDivisors R)

theorem functionField_of_stage (S : Stage (CurveSeed.Ring p) (CommonField p) p) :
    FunctionField (ZMod p) (FractionRing S.ring) := by
  let := S.finite
  have : FaithfulSMul (CurveSeed.Ring p) S.ring := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ h => seedMap_injective p (congrArg Subtype.val h))
  exact finite_field_of_finite_ring (R := CurveSeed.Ring p) (A := S.ring)

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

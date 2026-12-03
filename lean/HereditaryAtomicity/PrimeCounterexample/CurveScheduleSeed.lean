import HereditaryAtomicity.PrimeCounterexample.CurveSchedule
import HereditaryAtomicity.PrimeCounterexample.CurveSeed
import HereditaryAtomicity.CharTwoCounterexample.SmallDivisorDescent

/-!
# The polynomial seed in the fixed separable closure

The simple pole of the coordinate excludes every pth root, first in the
rational function field and then in its separable closure.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open scoped Polynomial

variable (p : ℕ) [Fact p.Prime]

instance seedCountable : Countable (CurveSeed.Ring p) :=
  CharTwoCounterexample.Schedule.countable_of_finiteType (ZMod p) (CurveSeed.Ring p)

instance commonAlgebra : Algebra (CurveSeed.Ring p) (CommonField p) :=
  ((algebraMap (RatFunc (ZMod p)) (CommonField p)).comp
    (algebraMap (CurveSeed.Ring p) (RatFunc (ZMod p)))).toAlgebra

instance commonTower : IsScalarTower (CurveSeed.Ring p) (RatFunc (ZMod p)) (CommonField p) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem seedMap_injective : Function.Injective (algebraMap (CurveSeed.Ring p) (CommonField p)) :=
  (algebraMap (RatFunc (ZMod p)) (CommonField p)).injective.comp
    (IsFractionRing.injective (CurveSeed.Ring p) (RatFunc (ZMod p)))

instance commonFaithful : FaithfulSMul (CurveSeed.Ring p) (CommonField p) :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr (seedMap_injective p)

attribute [local instance] FractionRing.liftAlgebra

instance commonSeparable : Algebra.IsSeparable (FractionRing (CurveSeed.Ring p)) (CommonField p) := by
  let R := CurveSeed.Ring p
  let F := RatFunc (ZMod p)
  have : Algebra.IsSeparable (FractionRing R) F := by
    constructor
    intro x
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective R x
    let q := algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b
    have hq : algebraMap (FractionRing R) F q = x := by
      rw [show q = _ from rfl, map_div₀, ← IsScalarTower.algebraMap_apply R (FractionRing R) F,
        ← IsScalarTower.algebraMap_apply R (FractionRing R) F, hab]
    exact hq ▸ isSeparable_algebraMap (K := F) q
  exact Algebra.IsSeparable.trans (FractionRing R) F (CommonField p)

theorem coordinate_primitive : ∀ y : CommonField p,
    y ^ p ≠ algebraMap (CurveSeed.Ring p) (CommonField p) (CurveSeed.endpoint p) := by
  classical
  apply primitive_algebraMap_of_isSeparable p (RatFunc (ZMod p)) (CommonField p)
  intro z hz
  have hd : (p : ℤ) ∣ 1 := by
    simpa only [CurveSeed.endpoint, RatFunc.algebraMap_X, RatFunc.inftyValuation.X,
      WithZero.log_exp] using pow_dvd_pole_order (RatFunc.inftyValuation (ZMod p)) hz
  have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd
  have hp := (Fact.out : p.Prime).one_lt
  omega

/-- Round zero has endpoint z and the identity as its empty product of ratios. -/
def seedStage : Stage (CurveSeed.Ring p) (CommonField p) p where
  ring := ⊥
  finite := Module.Finite.equiv
    (Algebra.botEquivOfInjective (seedMap_injective p)).symm.toLinearEquiv
  normal := IsIntegrallyClosed.of_equiv
    (Algebra.botEquivOfInjective (seedMap_injective p)).symm.toRingEquiv
  endpoint := algebraMap (CurveSeed.Ring p) _ (CurveSeed.endpoint p)
  ratio := 1
  primitive := coordinate_primitive p
  powers_injective := by
    intro i j hij
    let A : Subalgebra (CurveSeed.Ring p) (CommonField p) := ⊥
    have hinj : Function.Injective (algebraMap (CurveSeed.Ring p) A) :=
      fun _ _ h => seedMap_injective p (congrArg Subtype.val h)
    have h : algebraMap (CurveSeed.Ring p) A ((CurveSeed.endpoint p) ^ i) =
        algebraMap (CurveSeed.Ring p) A ((CurveSeed.endpoint p) ^ j) := by
      simpa only [map_pow] using hij
    simpa only [CurveSeed.endpoint, Polynomial.natDegree_X_pow] using
      congrArg Polynomial.natDegree (hinj h)

/-- An intrinsic primitive multiple of an ordinary-stage endpoint is served
at a strictly later balanced step, with both children in that prepared ring. -/
theorem serves_stage_primitive {σ : Type*} (view : σ → Stage (CurveSeed.Ring p) (CommonField p) p)
    (T : Run view) (j : ℕ) (u : (view (T.stage j)).ring)
    (hdvd : (view (T.stage j)).endpoint ∣ u)
    (hprimitive : ∀ z : FractionRing (view (T.stage j)).ring,
      z ^ p ≠ algebraMap (view (T.stage j)).ring _ u) :
    ∃ n > j, (view (T.stage n)).Split (view (T.prepared n)) (u : CommonField p) := by
  let f : (view (T.stage j)).Request :=
    ⟨u, hdvd, (primitive_iff_stage p (view (T.stage j)).ring u).mpr hprimitive⟩
  let k := (view (T.stage j)).enumerate.symm f
  exact ⟨Nat.pair j k + 1, Nat.lt_succ_of_le (Nat.left_le_pair j k), T.served j f⟩

/-- The children obtained by fair scheduling give the balanced identities
in the direct limit for the element originally named at a finite stage. -/
theorem split_in_union_of_stage_primitive {σ : Type*}
    (view : σ → Stage (CurveSeed.Ring p) (CommonField p) p) (T : Run view) (j : ℕ)
    (u : (view (T.stage j)).ring) (hdvd : (view (T.stage j)).endpoint ∣ u)
    (hprimitive : ∀ z : FractionRing (view (T.stage j)).ring,
      z ^ p ≠ algebraMap (view (T.stage j)).ring _ u) :
    ∃ (b c : T.domain) (m n : ℕ),
      b * c = CharTwoCounterexample.StageUnion.inclusion T.rings j u ∧
      ¬ p ∣ m ∧ p ∣ m + n ∧ b ^ m + c ^ n = 1 := by
  obtain ⟨i, _, hs⟩ := serves_stage_primitive p view T j u hdvd hprimitive
  obtain ⟨b, c, m, n, hbc, hm, hmn, hrel⟩ := hs.children
  let inc := Subalgebra.inclusion (T.prepared_le i)
  exact ⟨inc b, inc c, m, n, Subtype.ext hbc, hm, hmn, by
    simpa only [map_add, map_pow, map_one] using congrArg inc hrel⟩

/-- Divisibility in the direct limit reflects back to each normal stage. -/
theorem stage_dvd_iff_union {σ : Type*}
    (view : σ → Stage (CurveSeed.Ring p) (CommonField p) p) (T : Run view) (i : ℕ)
    (a b : T.rings i) :
    a ∣ b ↔ CharTwoCounterexample.StageUnion.inclusion T.rings i a ∣
      CharTwoCounterexample.StageUnion.inclusion T.rings i b := by
  let f := CharTwoCounterexample.StageUnion.inclusion T.rings i
  let := f.toRingHom.toAlgebra
  have : FaithfulSMul (T.rings i) T.domain :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (Subalgebra.inclusion_injective _)
  have : IsScalarTower (CurveSeed.Ring p) (T.rings i) T.domain :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let := T.integral
  have : Algebra.IsIntegral (T.rings i) T.domain := Algebra.IsIntegral.tower_top (R := CurveSeed.Ring p)
  have : IsIntegrallyClosed (T.rings i) := (view (T.stage i)).normal
  exact ⟨map_dvd f, CharTwoCounterexample.SmallDivisorDescent.dvd_of_dvd_in_integral_extension⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

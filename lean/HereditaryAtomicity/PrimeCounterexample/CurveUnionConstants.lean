import HereditaryAtomicity.CharTwoCounterexample.OnePole
import HereditaryAtomicity.CharTwoCounterexample.StageUnion
import HereditaryAtomicity.PrimeCounterexample.CurveStageField
import HereditaryAtomicity.PrimeCounterexample.NormalCurveSubrings

/-! # Algebraic constants in the fraction field of the affine union

A fraction has a numerator and a denominator in one affine stage. The induced
embedding of its fraction field respects the constants through the common
base ring. Thus every algebraic constant of the union can be tested there.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open CharTwoCounterexample StageUnion

/-- The fraction field of an increasing union has full constant field `k`
whenever every stage fraction field has full constant field `k`. -/
theorem isFullConstantField_of_stages {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω]
    (k : Type*) [Field k] [Algebra k R] (A : ℕ →o Subalgebra R Ω)
    [∀ n, Algebra k (FractionRing (A n))] [∀ n, IsScalarTower k R (FractionRing (A n))]
    [Algebra k (FractionRing (ring A))] [IsScalarTower k R (FractionRing (ring A))]
    (h : ∀ n, FunctionField.IsFullConstantField k (FractionRing (A n))) :
    FunctionField.IsFullConstantField k (FractionRing (ring A)) := by
  classical
  constructor
  intro z hz
  let D := ring A
  let L := FractionRing D
  obtain ⟨u, v, _, huv⟩ := IsFractionRing.div_surjective D z
  obtain ⟨n, hn⟩ := exists_stage A {u, v}
  let S := A n
  let K := FractionRing S
  let inc := inclusion A n
  let j := (algebraMap D L).comp inc.toRingHom
  have hj : Function.Injective j := (IsFractionRing.injective D L).comp (Subalgebra.inclusion_injective (le_iSup (fun m => A m) n))
  let lift := IsFractionRing.lift (K := K) hj
  have hlift (s : S) : lift (algebraMap S K s) = j s := IsFractionRing.lift_algebraMap hj s
  have hR (r : R) : lift (algebraMap R K r) = algebraMap R L r := by
    rw [IsScalarTower.algebraMap_apply R S K, hlift, IsScalarTower.algebraMap_apply R D L]
    exact congrArg (algebraMap D L) (inc.commutes r)
  let f : K →ₐ[k] L :=
    ⟨lift, fun c => by
        rw [IsScalarTower.algebraMap_apply k R K, IsScalarTower.algebraMap_apply k R L]
        exact hR _⟩
  let a : S := ⟨u, hn u (by simp)⟩
  let b : S := ⟨v, hn v (by simp)⟩
  let x := algebraMap S K a / algebraMap S K b
  have hx : f x = z := by
    change lift (_ / _) = z
    rw [map_div₀, hlift, hlift]
    exact huv
  have := h n
  obtain ⟨c, hc⟩ := FunctionField.IsFullConstantField.algebraic_mem x
    ((isAlgebraic_algHom_iff f f.injective).mp (hx ▸ hz))
  exact ⟨c, hx.symm.trans ((congrArg f hc).trans (f.commutes c))⟩

section FixedField

open scoped RatFunc
variable (p : ℕ) [Fact p.Prime] {σ : Type*}
    {view : σ → Stage (CurveSeed.Ring p) (CommonField p) p} (T : Run view)

local instance (n : ℕ) : FunctionField (ZMod p) (FractionRing (T.rings n)) :=
  functionField_of_stage p (view (T.stage n))

local instance unionConstantsRatFuncDecidableEq : DecidableEq (RatFunc (ZMod p)) := Classical.decEq _

/-- A scheduled tower with one rational infinity at each ordinary stage
has the prime field as the full constants of its fraction field. -/
theorem Run.isFullConstantField_of_rationalInfinity
    [Algebra (ZMod p) (FractionRing T.domain)]
    (P : ∀ n : ℕ, OnePole.RationalInfinity (ZMod p) (FractionRing (T.rings n))) :
    FunctionField.IsFullConstantField (ZMod p) (FractionRing T.domain) := by
  let (n : ℕ) : Algebra (ZMod p) (FractionRing (T.rings n)) :=
    ((algebraMap (CurveSeed.Ring p) (FractionRing (T.rings n))).comp
      (algebraMap (ZMod p) (CurveSeed.Ring p))).toAlgebra
  apply isFullConstantField_of_stages (ZMod p) T.rings
  intro n
  exact OnePole.isFullConstantField_of_rational_infinity (ZMod p) _ (P n).point (P n).rational

private theorem polynomial_coordinate_invariants (D : Type*) [CommRing D] [IsDomain D]
    [Algebra (ZMod p) D] [Algebra (CurveSeed.Ring p) D] [Algebra.IsIntegral (CurveSeed.Ring p) D]
    (hinj : Function.Injective (algebraMap (CurveSeed.Ring p) D)) :
    Transcendental (ZMod p) (algebraMap (CurveSeed.Ring p) D (CurveSeed.endpoint p)) ∧
      Algebra.trdeg (ZMod p) (FractionRing D) = 1 := by
  have : IsScalarTower (ZMod p) (CurveSeed.Ring p) D :=
    IsScalarTower.of_algebraMap_eq' (R := ZMod p) (S := CurveSeed.Ring p) (A := D) (Subsingleton.elim _ _)
  exact ⟨fun ha => Polynomial.transcendental_X (ZMod p) ((isAlgebraic_algebraMap_iff hinj).mp ha),
    polynomialIntegral_fractionRing_trdeg (ZMod p) D hinj⟩

/-- The same union is a normal integral curve with its named transcendental
coordinate, absolute transcendence degree one, and full algebraic constants.
Separability over the rational function field persists in the infinite union. -/
theorem Run.fixedField_curve_invariants [Algebra (ZMod p) T.domain]
    (P : ∀ n : ℕ, OnePole.RationalInfinity (ZMod p) (FractionRing (T.rings n))) :
    CharP T.domain p ∧ IsIntegrallyClosed T.domain ∧
      Algebra.IsIntegral (CurveSeed.Ring p) T.domain ∧
      Transcendental (ZMod p) (algebraMap (CurveSeed.Ring p) T.domain (CurveSeed.endpoint p)) ∧
      ringKrullDim T.domain = 1 ∧ Algebra.trdeg (ZMod p) (FractionRing T.domain) = 1 ∧
      Algebra.IsSeparable (RatFunc (ZMod p)) (FractionRing T.domain) ∧
      FunctionField.IsFullConstantField (ZMod p) (FractionRing T.domain) := by
  let : Algebra.IsIntegral (CurveSeed.Ring p) T.domain := T.integral
  have hinj : Function.Injective (algebraMap (CurveSeed.Ring p) T.domain) :=
    fun _ _ h => seedMap_injective p (congrArg Subtype.val h)
  obtain ⟨hz, htr⟩ := polynomial_coordinate_invariants p T.domain hinj
  exact ⟨T.domain.val.toRingHom.charP Subtype.val_injective p, T.normal, T.integral, hz,
    polynomialIntegral_ringKrullDim_eq_one (ZMod p) T.domain hinj,
    htr, stageRatFuncSep p T.domain,
    T.isFullConstantField_of_rationalInfinity p P⟩

/-- Starting at the prescribed affine line makes the first chain element
literally the image of its polynomial coordinate in the union. -/
theorem Run.endpoint_zero_eq_seed (hseed : view (T.stage 0) = seedStage p) :
    T.endpoint 0 = algebraMap (CurveSeed.Ring p) T.domain (CurveSeed.endpoint p) := by
  apply Subtype.ext
  change ((view (T.stage 0)).endpoint : CommonField p) = _
  rw [hseed]
  rfl

local instance : CharP T.domain p := T.domain.val.toRingHom.charP Subtype.val_injective p

/-- In an actual scheduled curve, the normal-subring classification needs
only weak-ACCP of the union and Frobenius return of its non-ACCP subrings.
The schedule supplies the normal domain and the separable rational extension. -/
theorem Run.normal_subrings_of_return
    [Algebra (ZMod p) (FractionRing T.domain)]
    (hweak : Factorization.IsWeakACCP T.domain)
    (hreturn : ∀ S : Subring T.domain, ¬ WfDvdMonoid S →
      ∀ x : T.domain, ∃ n : ℕ, x ^ (p ^ n) ∈ S)
    (S : Subring T.domain) [IsIntegrallyClosed S] :
    Factorization.IsWeakACCP S ∧ (¬ WfDvdMonoid S →
      ∃ b : ℕ, S = (iterateFrobenius T.domain p b).range) := by
  let := T.normal
  exact normal_subrings_of_separable_rational_tower p hweak hreturn S

end FixedField

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

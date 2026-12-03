import HereditaryAtomicity.PrimeCounterexample.CurveStageField
import HereditaryAtomicity.CharTwoCounterexample.PoleGluing

/-! # Normalized pole size on the fixed-field curve union

The norm degree divided by the degree of the function field is invariant
under finite extension. Multiplying it by eight gives the size used for the
endpoint and ordinary ratios. At a rational infinity its numerator is the
integer pole order, and its zero set on the affine stage is the prime field.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open CharTwoCounterexample FunctionField
open scoped Polynomial WithZero

variable {p : ℕ} [Fact p.Prime]

local instance stageFunctionField (S : Stage (CurveSeed.Ring p) (CommonField p) p) :
    FunctionField (ZMod p) (FractionRing S.ring) := functionField_of_stage p S

/-- The copy of an affine function inside the normalization of the seed line. -/
private def integralFunction (S : Stage (CurveSeed.Ring p) (CommonField p) p) (a : S.ring) :
    ringOfIntegers (ZMod p) (FractionRing S.ring) := by
  let := S.finite
  exact ⟨algebraMap S.ring (FractionRing S.ring) a,
    (Algebra.IsIntegral.isIntegral a).map (IsScalarTower.toAlgHom (CurveSeed.Ring p) S.ring _)⟩

/-- Size on an embedded affine stage, with the seed coordinate of size eight. -/
def Stage.poleLength (S : Stage (CurveSeed.Ring p) (CommonField p) p) :
    NonnegativeAdditiveLength S.ring where
  degree a := 8 * (OnePole.poleSize (ZMod p) (FractionRing S.ring) (algebraMap S.ring _ a) : ℝ)
  nonneg a ha := by
    have hn : integralFunction S a ≠ 0 := fun h => ha ((IsFractionRing.injective S.ring _)
      ((congrArg Subtype.val h).trans (map_zero _).symm))
    exact mul_nonneg (by norm_num) (by exact_mod_cast OnePole.poleSize_nonneg _ _ _ hn)
  map_mul a b ha hb := by
    have hinj := IsFractionRing.injective S.ring (FractionRing S.ring)
    rw [map_mul, OnePole.poleSize_mul _ _ _ _ ((map_ne_zero_iff _ hinj).mpr ha)
      ((map_ne_zero_iff _ hinj).mpr hb), Rat.cast_add, mul_add]

private theorem poleSize_map {k A B K L : Type*} [Field k] [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Field K] [Field L] [Algebra (Polynomial k) A]
    [Algebra (Polynomial k) B] [Algebra (Polynomial k) K] [Algebra (Polynomial k) L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [IsScalarTower (Polynomial k) A K] [IsScalarTower (Polynomial k) B L]
    [Algebra (RatFunc k) K] [Algebra (RatFunc k) L]
    [IsScalarTower (Polynomial k) (RatFunc k) K] [IsScalarTower (Polynomial k) (RatFunc k) L]
    [FiniteDimensional (RatFunc k) K] [FiniteDimensional (RatFunc k) L]
    (i : A →ₐ[Polynomial k] B) (hi : Function.Injective i) (a : A) :
    OnePole.poleSize k L (algebraMap B L (i a)) = OnePole.poleSize k K (algebraMap A K a) := by
  let j := (algebraMap B L).comp i.toRingHom
  have hj : Function.Injective j := (IsFractionRing.injective B L).comp hi
  let f : K →+* L := IsFractionRing.lift hj
  let : Algebra K L := f.toAlgebra
  have hf (b : A) : algebraMap K L (algebraMap A K b) = algebraMap B L (i b) :=
    IsFractionRing.lift_algebraMap hj b
  have : IsScalarTower (Polynomial k) K L :=
    IsScalarTower.of_algebraMap_eq (R := Polynomial k) (S := K) (A := L) fun c => by
      rw [IsScalarTower.algebraMap_apply (Polynomial k) A K, hf, i.commutes,
        ← IsScalarTower.algebraMap_apply (Polynomial k) B L]
  have : IsScalarTower (RatFunc k) K L := by
    apply IsScalarTower.of_algebraMap_eq'
    apply IsFractionRing.ringHom_ext (A := Polynomial k)
    intro c
    simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  have : FiniteDimensional K L := FiniteDimensional.right (RatFunc k) K L
  rw [← hf, OnePole.poleSize_algebraMap]

/-- Inclusions between embedded finite stages preserve the normalized size.
No choices of compatible valuations are required for this equality. -/
theorem Stage.poleLength_inclusion (S U : Stage (CurveSeed.Ring p) (CommonField p) p)
    (h : S.ring ≤ U.ring) (a : S.ring) :
    U.poleLength.degree (Subalgebra.inclusion h a) = S.poleLength.degree a :=
  congrArg (fun t : ℚ => 8 * (t : ℝ))
    (poleSize_map (K := FractionRing S.ring) (L := FractionRing U.ring)
      (Subalgebra.inclusion h) (Subalgebra.inclusion_injective h) a)

local instance : DecidableEq (RatFunc (ZMod p)) := Classical.decEq _

/-- The initial coordinate has size eight in every embedded stage. -/
theorem Stage.poleLength_coordinate (S : Stage (CurveSeed.Ring p) (CommonField p) p) :
    S.poleLength.degree (algebraMap (CurveSeed.Ring p) S.ring (CurveSeed.endpoint p)) = 8 := by
  have h := OnePole.poleSize_X (ZMod p) (FractionRing S.ring)
  change 8 * (OnePole.poleSize _ _ (algebraMap S.ring _ _) : ℝ) = 8
  rw [← IsScalarTower.algebraMap_apply (CurveSeed.Ring p) S.ring (FractionRing S.ring),
    IsScalarTower.algebraMap_apply (CurveSeed.Ring p) (RatFunc (ZMod p)) (FractionRing S.ring)]
  simp [CurveSeed.endpoint, h]

/-- Integer pole order of an affine element at a stage's rational infinity. -/
def Stage.poleOrder (S : Stage (CurveSeed.Ring p) (CommonField p) p)
    (P : OnePole.RationalInfinity (ZMod p) (FractionRing S.ring)) (a : S.ring) : ℤ :=
  (P.point.valuation (FractionRing S.ring) (algebraMap S.ring _ a)).log

@[simp] theorem Stage.poleOrder_zero (S : Stage (CurveSeed.Ring p) (CommonField p) p)
    (P : OnePole.RationalInfinity (ZMod p) (FractionRing S.ring)) : S.poleOrder P 0 = 0 := by
  simp [Stage.poleOrder]

set_option maxHeartbeats 600000 in
/-- The integer numerator of the normalized stage size is the order of the
pole at the actual rational infinity. -/
theorem Stage.poleLength_eq_log (S : Stage (CurveSeed.Ring p) (CommonField p) p)
    (P : OnePole.RationalInfinity (ZMod p) (FractionRing S.ring)) (a : S.ring) (ha : a ≠ 0) :
    S.poleLength.degree a =
      8 * ((P.point.valuation (FractionRing S.ring) (algebraMap S.ring _ a)).log : ℝ) /
        (Module.finrank (RatFunc (ZMod p)) (FractionRing S.ring) : ℝ) := by
  have hne : algebraMap S.ring (FractionRing S.ring) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S.ring (FractionRing S.ring))).mpr ha
  have h := OnePole.log_valuation_infty_eq_normDegree (ZMod p) (FractionRing S.ring) P
    (Units.mk0 _ hne)
  change (P.point.valuation _ (algebraMap S.ring _ a)).log =
    (Algebra.norm (RatFunc (ZMod p)) (algebraMap S.ring (FractionRing S.ring) a)).intDegree at h
  rw [h]
  unfold Stage.poleLength OnePole.poleSize
  push_cast
  ring

/-- Every stage has its own positive size quantum with the actual field
degree in the denominator. -/
theorem Stage.poleLength_discrete (S : Stage (CurveSeed.Ring p) (CommonField p) p)
    (a : S.ring) (ha : a ≠ 0) :
    ∃ m : ℕ, S.poleLength.degree a =
      (8 / (Module.finrank (RatFunc (ZMod p)) (FractionRing S.ring) : ℝ)) * m := by
  have hn : integralFunction S a ≠ 0 := fun h => ha ((IsFractionRing.injective S.ring _)
    ((congrArg Subtype.val h).trans (map_zero _).symm))
  obtain ⟨m, hm⟩ := OnePole.affineLength_discrete (ZMod p) _ _ hn
  refine ⟨m, ?_⟩
  change 8 * (OnePole.affineLength _ _).degree (integralFunction S a) = _
  rw [hm]
  ring

private theorem poleSize_zero_iff_seed {k K : Type*} [Field k] [Field K]
    [Algebra (RatFunc k) K] [Algebra (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
    [FunctionField k K] [Algebra.IsSeparable (RatFunc k) K] [DecidableEq (RatFunc k)]
    (P : OnePole.RationalInfinity k K) (x : ringOfIntegers k K) :
    OnePole.poleSize k K (x : K) = 0 ↔ ∃ c : k, (x : K) = algebraMap (Polynomial k) K (Polynomial.C c) := by
  let : Algebra k K := ((algebraMap (Polynomial k) K).comp Polynomial.C).toAlgebra
  have : IsScalarTower k (Polynomial k) K :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := Polynomial k) (A := K) fun _ => rfl
  exact OnePole.poleSize_eq_zero_iff k K P x

/-- The zero-size functions on a stage are exactly the images of constants
in the fixed polynomial seed. -/
theorem Stage.poleLength_zero_iff (S : Stage (CurveSeed.Ring p) (CommonField p) p)
    (P : OnePole.RationalInfinity (ZMod p) (FractionRing S.ring)) (a : S.ring) :
    S.poleLength.degree a = 0 ↔
      ∃ c : ZMod p, a = algebraMap (CurveSeed.Ring p) S.ring (Polynomial.C c) := by
  have h := poleSize_zero_iff_seed P (integralFunction S a)
  change 8 * (OnePole.poleSize (ZMod p) (FractionRing S.ring) (algebraMap S.ring _ a) : ℝ) = 0 ↔ _
  rw [mul_eq_zero, or_iff_right (by norm_num : (8:ℝ) ≠ 0), Rat.cast_eq_zero]
  constructor
  · intro hz
    obtain ⟨c, hc⟩ := h.mp hz
    exact ⟨c, IsFractionRing.injective S.ring (FractionRing S.ring) (hc.trans
      (IsScalarTower.algebraMap_apply (CurveSeed.Ring p) S.ring (FractionRing S.ring) _))⟩
  · rintro ⟨c, rfl⟩
    exact h.mpr ⟨c, (IsScalarTower.algebraMap_apply (CurveSeed.Ring p) S.ring (FractionRing S.ring) _).symm⟩

variable {σ : Type*} {view : σ → Stage (CurveSeed.Ring p) (CommonField p) p}
variable (T : Run view)

namespace Run

/-- The normalized size on the union of the stages in the schedule. -/
def poleLength : NonnegativeAdditiveLength T.domain :=
  StageUnion.glueLength T.rings (fun n => (view (T.stage n)).poleLength)
    (fun i j h => Stage.poleLength_inclusion (view (T.stage i)) (view (T.stage j)) (T.rings.monotone h))

/-- Computing in any stage that contains the element gives its union size. -/
theorem poleLength_inclusion (i : ℕ) (a : T.rings i) :
    T.poleLength.degree (StageUnion.inclusion T.rings i a) =
      (view (T.stage i)).poleLength.degree a :=
  StageUnion.glueLength_inclusion T.rings _ _ i a

/-- The glued size vanishes exactly on the prime field if each ordinary
stage has one rational infinity. -/
theorem poleLength_zero_iff
    (P : ∀ i, OnePole.RationalInfinity (ZMod p) (FractionRing (view (T.stage i)).ring)) (x : T.domain) :
    T.poleLength.degree x = 0 ↔
      ∃ c : ZMod p, x = algebraMap (CurveSeed.Ring p) T.domain (Polynomial.C c) := by
  obtain ⟨i, hi⟩ := (StageUnion.mem_ring T.rings).mp x.property
  let a : (view (T.stage i)).ring := ⟨x, hi⟩
  have hx : x = StageUnion.inclusion T.rings i a := rfl
  have hsize : T.poleLength.degree x = (view (T.stage i)).poleLength.degree a := T.poleLength_inclusion i a
  constructor
  · intro hz
    obtain ⟨c, hc⟩ := ((view (T.stage i)).poleLength_zero_iff (P i) a).mp (hsize.symm.trans hz)
    exact ⟨c, hx.trans ((congrArg (StageUnion.inclusion T.rings i) hc).trans
      ((StageUnion.inclusion T.rings i).commutes _))⟩
  · rintro ⟨c, hc⟩
    apply hsize.trans
    apply ((view (T.stage i)).poleLength_zero_iff (P i) a).mpr
    refine ⟨c, Subalgebra.inclusion_injective (le_iSup (fun n => T.rings n) i) ?_⟩
    exact hx.symm.trans (hc.trans ((StageUnion.inclusion T.rings i).commutes _).symm)

/-- The degree-zero integrality input for the all-prime one-split theorem. -/
theorem isIntegral_of_poleLength_zero [Algebra (ZMod p) T.domain]
    (P : ∀ i, OnePole.RationalInfinity (ZMod p) (FractionRing (view (T.stage i)).ring))
    (x : T.domain) (hx : T.poleLength.degree x = 0) : IsIntegral (ZMod p) x := by
  obtain ⟨c, hc⟩ := (T.poleLength_zero_iff P x).mp hx
  have h : (algebraMap (CurveSeed.Ring p) T.domain).comp Polynomial.C =
      algebraMap (ZMod p) T.domain := Subsingleton.elim _ _
  rw [hc, ← RingHom.comp_apply, h]
  exact isIntegral_algebraMap

/-- A unit in the affine union is a nonzero prime-field scalar. -/
theorem isUnit_iff_nonzero_constant
    (P : ∀ i, OnePole.RationalInfinity (ZMod p) (FractionRing (view (T.stage i)).ring)) (x : T.domain) :
    IsUnit x ↔ ∃ c : ZMod p, c ≠ 0 ∧ x = algebraMap (CurveSeed.Ring p) T.domain (Polynomial.C c) := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (T.poleLength_zero_iff P x).mp (T.poleLength.map_unit x hx)
    exact ⟨c, fun hz => hx.ne_zero (by simpa [hz] using hc), hc⟩
  · rintro ⟨c, hc, rfl⟩
    exact ((isUnit_iff_ne_zero.mpr hc).map (Polynomial.C : ZMod p →+* _)).map _

end Run

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

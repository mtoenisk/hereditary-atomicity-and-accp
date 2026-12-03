import HereditaryAtomicity.PrimeCounterexample.CurveBalancedChoice
import HereditaryAtomicity.CharTwoCounterexample.InfinityTower
import HereditaryAtomicity.PrimeCounterexample.CurveStageField

/-! # Transporting the balanced boundary to the realized stage field -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open IsDedekindDomain HereditaryAtomicity.CharTwoCounterexample

/-- A change of affine normalization over the old DVR carries the actual
boundary prime and its exact relative ramification index. -/
theorem transport_boundary_prime {V B C : Type*} [CommRing V] [IsDedekindDomain V]
    [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]
    [Algebra V B] [Algebra V C] [Module.IsTorsionFree V B] [Module.IsTorsionFree V C]
    (v : HeightOneSpectrum V) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
    (e : B ≃ₐ[V] C) :
    ∃ q : HeightOneSpectrum C, q.asIdeal.LiesOver v.asIdeal ∧
      q.asIdeal.ramificationIdx V = w.asIdeal.ramificationIdx V := by
  let q := w.asIdeal.comap e.symm
  have hq : q.LiesOver v.asIdeal := ⟨by
    ext a
    change a ∈ v.asIdeal ↔ e.symm (algebraMap V C a) ∈ w.asIdeal
    rw [e.symm.commutes]
    exact Ideal.mem_of_liesOver w.asIdeal v.asIdeal a⟩
  have hq0 : q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q
  refine ⟨⟨q, Ideal.comap_isPrime _ _, hq0⟩, hq, ?_⟩
  have : q.IsPrime := Ideal.comap_isPrime _ _
  change q.ramificationIdx V = _
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal q v.ne_bot,
    ← Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]
  exact v.asIdeal.ramificationIdx'_comap_eq e.symm w.asIdeal

/-- The chosen upper field equals the intrinsic fraction field of the
embedded successor. The canonical equivalence extends its old affine
structure map and agrees with both affine identifications. -/
theorem balanced_field_equiv {A B C K E L : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field E] [Algebra A E] [Algebra K E] [IsScalarTower A K E]
    [IsFractionRing (integralClosure A E) E] [Field L] [Algebra C L] [IsFractionRing C L]
    [Algebra A L] [IsScalarTower A C L] [Algebra K L] [IsScalarTower A K L]
    (ι : B ≃ₐ[A] C) (e : B ≃ₐ[A] integralClosure A E) :
    ∃ F : E ≃ₐ[K] L, ∀ z, F (e z) = algebraMap C _ (ι z) := by
  let f := e.symm.trans ι
  let F := IsFractionRing.fieldEquivOfAlgEquiv K E L f
  refine ⟨F, fun z => ?_⟩
  have h := IsFractionRing.fieldEquivOfAlgEquiv_algebraMap K E L f (e z)
  simpa [F, f] using h

section Boundary

open FunctionField FunctionField.Chart
open scoped Polynomial RatFunc

variable {k K E L : Type*} [Field k] [Field K] [Field E] [Field L]
variable [Algebra k⟮X⟯ K] [Algebra k⟮X⟯ L] [Algebra K L] [IsScalarTower k⟮X⟯ K L]
variable [Algebra k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
variable [Algebra.IsSeparable k⟮X⟯ K] [Algebra k K] [IsScalarTower k k[X] K]
variable [Algebra k[X] L] [IsScalarTower k[X] k⟮X⟯ L] [FunctionField k L]
variable [Algebra.IsSeparable k⟮X⟯ L] [Algebra k L] [IsScalarTower k k[X] L]
variable [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]

local instance balancedFieldDecidableEq : DecidableEq k⟮X⟯ := Classical.decEq _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The full relative index in the constructed branch supplies a rational
infinity in any realization of its function field over the old field. -/
theorem rationalInfinity_of_balanced_field_equiv (P : OnePole.RationalInfinity k K)
    (F : E ≃ₐ[K] L)
    (hw : letI := ((algebraMap K E).comp (algebraMap (infiniteIntegers k K) K)).toAlgebra
      ∃ w : HeightOneSpectrum (integralClosure (infiniteIntegers k K) E),
        w.asIdeal.LiesOver P.point.asIdeal ∧
          w.asIdeal.ramificationIdx (infiniteIntegers k K) = Module.finrank K E) :
    Nonempty (OnePole.RationalInfinity k L) := by
  let V := infiniteIntegers k K
  let : Algebra V E := ((algebraMap K E).comp (algebraMap V K)).toAlgebra
  let : Algebra V L := InfinityTower.relativeAlgebra k K L
  have htE := IsScalarTower.of_algebraMap_eq (R := V) (S := K) (A := E) fun _ => rfl
  have htL := IsScalarTower.of_algebraMap_eq (R := V) (S := K) (A := L) fun _ => rfl
  let : FiniteDimensional K L := Module.Finite.equiv F.toLinearEquiv
  let : Algebra.IsSeparable K L := Algebra.isSeparable_tower_top_of_isSeparable k⟮X⟯ K L
  obtain ⟨hE, _, _, _, _⟩ := FactorCover.integralClosure_finiteFlat_degree V K E
  obtain ⟨hL, _, _, _, _⟩ := FactorCover.integralClosure_finiteFlat_degree V K L
  have hinjE : Function.Injective (algebraMap V E) :=
    (algebraMap K E).injective.comp (IsFractionRing.injective V K)
  have hinjL : Function.Injective (algebraMap V L) :=
    (algebraMap K L).injective.comp (IsFractionRing.injective V K)
  have : Module.IsTorsionFree V (integralClosure V E) :=
    (Module.isTorsionFree_iff_algebraMap_injective (R := V) (A := integralClosure V E)).mpr
      (fun _ _ h => hinjE (congrArg (fun x : integralClosure V E => (x:E)) h))
  have : Module.IsTorsionFree V (integralClosure V L) :=
    (Module.isTorsionFree_iff_algebraMap_injective (R := V) (A := integralClosure V L)).mpr
      (fun _ _ h => hinjL (congrArg (fun x : integralClosure V L => (x:L)) h))
  obtain ⟨w, hover, hidx⟩ := hw
  obtain ⟨q, hq, hi⟩ := transport_boundary_prime (V := V) (B := integralClosure V E)
    (C := integralClosure V L) P.point w (F.restrictScalars V).mapIntegralClosure
  exact ⟨InfinityTower.rationalInfinityOfRelativeFullIndex k K L P q.asIdeal q.isPrime q.ne_bot hq
    (hi.trans (hidx.trans F.toLinearEquiv.finrank_eq))⟩

omit [Algebra k K] [IsScalarTower k k[X] K] [Algebra k L] [IsScalarTower k k[X] L] in
/-- The unchanged endpoint continues to have positive pole order at the
unique rational boundary, in any finite realization over the old field. -/
theorem positive_pole_of_old_value [FiniteDimensional K L]
    (P : OnePole.RationalInfinity k K) (Q : OnePole.RationalInfinity k L)
    (x : K) (hx : 0 < (P.point.valuation K x).log) :
    0 < (Q.point.valuation L (algebraMap K L x)).log := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have h0 := (map_ne_zero (algebraMap K L)).mpr hx0
  have hP := OnePole.log_valuation_infty_eq_normDegree k K P (Units.mk0 x hx0)
  have hQ := OnePole.log_valuation_infty_eq_normDegree k L Q (Units.mk0 (algebraMap K L x) h0)
  change (P.point.valuation K x).log = (Algebra.norm k⟮X⟯ x).intDegree at hP
  change (Q.point.valuation L (algebraMap K L x)).log =
    (Algebra.norm k⟮X⟯ (algebraMap K L x)).intDegree at hQ
  have hK : (0:ℚ) < Module.finrank k⟮X⟯ K := by exact_mod_cast Module.finrank_pos
  have hL : (0:ℚ) < Module.finrank k⟮X⟯ L := by exact_mod_cast Module.finrank_pos
  rw [hP] at hx
  have hs : 0 < OnePole.poleSize k K x := div_pos (by exact_mod_cast hx) hK
  rw [← OnePole.poleSize_algebraMap k K L x] at hs
  change 0 < ((Algebra.norm k⟮X⟯ (algebraMap K L x)).intDegree : ℚ) / _ at hs
  rw [lt_div_iff₀ hL, zero_mul] at hs
  rw [hQ]
  exact_mod_cast hs

end Boundary

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

import HereditaryAtomicity.PrimeCounterexample.MixedFixedScheduledChart
import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedCommonSplitting
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedEntinFamily
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedUniformConstants
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedTwistIntegral

/-! # The arithmetic estimate on the actual protected labels of a mixed round -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

open Module IntermediateField Polynomial MixedSpecialization MixedTaggedSheetTransport
open MixedFrobeniusDensity MixedChebotarevTwists MixedTaggedGeometricChart
open MixedEmbeddedCommonSplitting MixedArithmeticTaggedChart
open scoped Polynomial

variable {A k Ω : Type*} [CommRing A] [Field k] [Finite k] [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω] (P : Labels A Ω)

open Classical in
/-- The old constants, the full geometric point list and the two exponents
determine a cutoff and period valid for all sufficiently large new constants. -/
theorem uniformEntin (p : ℕ) [Fact p.Prime] [CharP k p]
    {m n : ℕ} (hm : 0 < m) (hn : 6 < n) (hs : ∀ j ∈ P.slots, 6 < j ∧ j < n) :
    UniformEntin P k m n := by
  classical
  let : IsAlgClosure k Ω := ⟨inferInstance,inferInstance⟩
  let : Fintype k := Fintype.ofFinite _
  let I := ↥(fixedRepresentatives (k := k) P m n)
  let L (i : I) := oldResidue P m n i
  let (i : I) : FiniteDimensional k (L i) := finite_coords P k _
  let (i : I) : Finite (L i) := Module.finite_of_finite k
  let r := residueLast (k := k) P m n
  let e (i : I) := point P k i.val.val P.e
  let w (i : I) := point P k i.val.val P.w
  let t (i : I) (j : P.slots) := point P k i.val.val (P.tags j)
  let d (i : I) := if e i = 0 then n else m+n
  obtain ⟨E,hfin,hper,_,hsub⟩ := exists_chart_constants (K := k) P (uniformPeriod r d)
    (uniformPeriod_pos r d)
  let : FiniteDimensional k E := hfin
  let : Finite E := Module.finite_of_finite k
  let : Fintype E := Fintype.ofFinite _
  let inc (i : I) : L i ≤ E := hsub i.val
  let (i : I) : Algebra (L i) E := (inclusion (inc i)).toRingHom.toAlgebra
  let (i : I) : IsScalarTower k (L i) E := IsScalarTower.of_algHom (inclusion (inc i))
  let D := scheduledChart P m n E inc hn (fun j => (hs j j.property).2)
  let degrees {δ : I → ℕ} (_ : Family k E I P.slots r δ) := δ
  have hdegrees : degrees D = d := by
    funext i
    by_cases hz : (point P k i.val.val) P.e = 0
    · simp only [degrees,d,e,ite_eq_left hz]
    · simp only [degrees,d,e,ite_eq_right hz]
  have hperiod : uniformPeriod r (degrees D) ∣ finrank k E := by
    rw [hdegrees]
    exact hper
  have htags : Function.Injective D.h := scheduledChart_tags_injective P m n E inc hn _
  have hslot : Function.Injective D.slot := Subtype.val_injective
  have hlow (j : P.slots) : 6 < D.slot j := (hs j j.property).1
  have hnz := openParameter_ne_zero_over_field D.e D.w D.h D.slot D.m D.n htags hslot hm hn
    (fun j => ⟨hlow j, D.slots j⟩)
  let : IsDomain D.ParameterRing := Localization.Away.isDomain hnz
  obtain ⟨B, bound⟩ := D.exists_entin_cutoff (fun i => ↥(L i)) (rank_oldResidue P m n)
    e w t p htags hslot hm hlow (nextNumber_pow_of_uniformPeriod_dvd r (degrees D) hperiod)
    rfl rfl (fun _ _ => rfl) (fun _ => rfl)
  apply uniformEntin_of_fixed_orbit_estimate (B := B) (period := finrank k E) P (by omega) finrank_pos
  intro F _ _ hf hcoord hsize
  let : Finite F := Module.finite_of_finite k
  let : Fintype F := Fintype.ofFinite _
  let : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  let H (i : I) := coords P F {i.val.val}
  let (i : I) : FiniteDimensional F (H i) := finite_coords P F _
  let (i : I) : Finite (H i) := Module.finite_of_finite F
  let incH (i : I) : L i ≤ (H i).restrictScalars k := old_coords_le F P {i.val.val}
  let (i : I) : Algebra (L i) (H i) := (inclusion (incH i)).toRingHom.toAlgebra
  let O (i : I) := orbitAt P F m n i.val
  let poly (c : SquarefreeCubics O) (i : I) := (O i).eval (polynomial c.val)
  let T := ambient E F H poly
  let : FiniteDimensional F T := finite_ambient E F H poly
  let : Finite T := Module.finite_of_finite F
  let : Fintype T := Fintype.ofFinite _
  let : Algebra E T := fixedAlgebra E F H poly
  let : IsScalarTower k E T := fixedTower E F H poly
  let (i : I) : Algebra (H i) T := growingAlgebra E F H poly i
  let (i : I) : IsScalarTower F (H i) T := growingTower E F H poly i
  have hrank (i : I) : finrank F (H i) = r i + 1 :=
    (coords_finrank_eq P F {i.val.val} (Finset.singleton_subset_iff.mpr i.val.property) hcoord).trans
      (rank_oldResidue P m n i)
  have coef (i : I) (x : L i) : algebraMap E T (algebraMap (L i) E x) =
      algebraMap (H i) T (algebraMap (L i) (H i) x) := rfl
  have estimate := bound F T (fun i => ↥(H i)) hrank hf coef
    (fun c i => splits_ambient E F H poly c i) hsize
  have hdeg (i : I) : d i = representativeDegree (k := k) P m n i := by
    have he : e i = 0 ↔ i.val.val P.e = 0 :=
      ⟨fun hz => congrArg Subtype.val hz, fun hz => Subtype.ext hz⟩
    simp only [d,representativeDegree,he]
  change (Nat.card F)^4 ≤ 2 * (∏ i, degrees D i) * (irreducibleCubics O).card at estimate
  simpa only [hdegrees,hdeg] using estimate

end HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

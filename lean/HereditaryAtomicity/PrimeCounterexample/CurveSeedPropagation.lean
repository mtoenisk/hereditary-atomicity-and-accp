import HereditaryAtomicity.PrimeCounterexample.CurveSeedFibre
import HereditaryAtomicity.PrimeCounterexample.CurveUnionConstants

/-! # Reducedness of the initial coordinate in the entire curve union -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open CharTwoCounterexample

variable {p : ℕ} [Fact p.Prime]

private abbrev coord (S : Stage (CurveSeed.Ring p) (CommonField p) p) :=
  algebraMap (CurveSeed.Ring p) S.ring (CurveSeed.endpoint p)

private theorem dedekind_of_finite_stage (S : Stage (CurveSeed.Ring p) (CommonField p) p) :
    IsDedekindDomain S.ring := by
  let := S.finite
  have hn := Algebra.FiniteType.isNoetherianRing (CurveSeed.Ring p) S.ring
  exact (isDedekindDomain_iff S.ring (FractionRing S.ring)).mpr ⟨inferInstance, hn,
    Ring.DimensionLEOne.of_isIntegral (CurveSeed.Ring p) S.ring,
    (isIntegrallyClosed_iff (FractionRing S.ring)).mp S.normal⟩

private theorem coord_ne_zero (S : Stage (CurveSeed.Ring p) (CommonField p) p) : coord S ≠ 0 := by
  have hi : Function.Injective (algebraMap (CurveSeed.Ring p) S.ring) :=
    fun _ _ h => seedMap_injective p (congrArg Subtype.val h)
  exact (map_ne_zero_iff _ hi).mpr Polynomial.X_ne_zero

private theorem propagate_coord {S U : Stage (CurveSeed.Ring p) (CommonField p) p}
    (hle : S.ring ≤ U.ring) (hS : (Ideal.span {coord S}).IsRadical)
    (h : ∀ (q : Ideal S.ring), q.IsMaximal → coord S ∈ q →
      (q.map (Subalgebra.inclusion hle).toRingHom).IsRadical) :
    (Ideal.span {coord U}).IsRadical := by
  have := dedekind_of_finite_stage S
  have := artinian_endpoint_quotient S.ring (coord_ne_zero S)
  let f := Subalgebra.inclusion hle
  have hr := radical_map_of_artinian_closed_fibres _ hS f.toRingHom
    (fun q hq hle => h q hq (hle (Ideal.subset_span (Set.mem_singleton _))))
  rwa [Ideal.map_span, Set.image_singleton, show f.toRingHom (coord S) = coord U from f.commutes _] at hr

variable {σ : Type*} {view : σ → Stage (CurveSeed.Ring p) (CommonField p) p} (T : Run view)

/-- The seed coordinate remains radical at every stage, and in the ring
union. Each nontrivial balanced repair supplies its affine presentation,
while only the old closed points above the seed zero need an ordinary test. -/
theorem Run.radical_seed_of_protected_fibres
    (hzero : view (T.stage 0) = seedStage p) (hpre : T.prepared 0 = T.stage 0)
    (hred : (Ideal.span {(seedStage p).endpoint}).IsRadical)
    (hrepair : ∀ i w, job view i (fun j => T.stage j) = some w →
      (view (T.stage i)).PresentedRepair (view (T.prepared i)) w)
    (hord : ∀ i (q : Ideal (view (T.prepared i)).ring), q.IsMaximal →
      algebraMap (CurveSeed.Ring p) (view (T.prepared i)).ring (CurveSeed.endpoint p) ∈ q →
      (q.map (Subalgebra.inclusion (T.ordinary i).le).toRingHom).IsRadical) :
    IsRadical (T.endpoint 0) := by
  have hstage (i : ℕ) : (Ideal.span {coord (view (T.stage i))}).IsRadical := by
    induction i with
    | zero => rw [hzero]; exact hred
    | succ i ih =>
      apply propagate_coord (T.ordinary i).le _ (hord i)
      cases i with
      | zero => rwa [hpre]
      | succ n =>
        apply propagate_coord (T.before (n+1)).le ih
        intro q hq _
        exact (hrepair (n+1) _ rfl).radical_maximal (T.before (n+1)).le q
  rw [T.endpoint_zero_eq_seed p hzero]
  rintro n x ⟨y, hxy⟩
  classical
  obtain ⟨i, hmem⟩ := StageUnion.exists_stage T.rings {x,y}
  let a : (view (T.stage i)).ring := ⟨x, hmem _ (by simp)⟩
  let b : (view (T.stage i)).ring := ⟨y, hmem _ (by simp)⟩
  have hpow : a ^ n = coord (view (T.stage i)) * b :=
    Subtype.ext (congrArg (fun z : T.domain => (z : CommonField p)) hxy)
  obtain ⟨c, hc⟩ := isRadical_iff_span_singleton.mpr (hstage i) n a ⟨b,hpow⟩
  exact ⟨StageUnion.inclusion T.rings i c, Subtype.ext (congrArg (fun z : (view (T.stage i)).ring => (z : CommonField p)) hc)⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

import HereditaryAtomicity.PrimeCounterexample.CurveGeometricRun

/-! # Separation of points of the actual scheduled curve by its ratio blocks -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open CharTwoCounterexample Filter Polynomial OrdinaryPresentation
open scoped WithZero

variable {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure (ZMod p)
variable (T : Run (fun s : GeometricStage p => s.1))

/-- Restriction of a whole-curve point to the ring just before ordinary step i. -/
def Run.preparedPoint (i : ℕ) (f : T.domain →+* Ω) : (T.prepared i).1.ring →+* Ω :=
  f.comp (Subalgebra.inclusion (T.prepared_le i)).toRingHom

private theorem Run.eventually_ne_preparedPoints (f g : T.domain →+* Ω) (hne : f ≠ g) :
    ∀ᶠ i in atTop, T.preparedPoint i f ≠ T.preparedPoint i g := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ g x := by
    by_contra! h
    exact hne (RingHom.ext h)
  obtain ⟨j,hj⟩ := (StageUnion.mem_ring T.rings).mp x.property
  filter_upwards [eventually_ge_atTop j] with i hi
  let a : (T.prepared i).1.ring := ⟨x, (T.before i).le (T.rings.monotone hi hj)⟩
  exact fun h => hx (DFunLike.congr_fun h a)

private theorem Run.eventually_protected_kernel
    (O : ∀ i, OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1))) (f : T.domain →+* Ω) :
    ∀ᶠ i in atTop, RingHom.ker (T.preparedPoint i f) ∈ (O i).protected := by
  let φ := f.comp (algebraMap (CurveSeed.Ring p) T.domain)
  let P := RingHom.ker φ
  have hmax : P.IsMaximal := by
    let := φ.toAlgebra
    let : IsScalarTower (ZMod p) (CurveSeed.Ring p) Ω :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    let := Algebra.IsIntegral.tower_top (S := CurveSeed.Ring p) (T := Ω) (ZMod p)
    exact Algebra.ker_algebraMap_isMaximal_of_isIntegral (CurveSeed.Ring p) Ω
  filter_upwards [eventually_ge_atTop (Module.finrank (ZMod p) (CurveSeed.Ring p ⧸ P))] with i hi
  apply (O i).bounded
  exact ⟨P, hmax, hi.trans (Nat.le_succ i), RingHom.ker_isPrime _, ⟨rfl⟩⟩

private def ordinaryPoint {s t : GeometricStage p} {r : ℕ} (O : OrdinaryRound p r s t)
    (u : t.1.ring →+* Ω) : O.equation.affine →+* Ω :=
  u.comp O.model.toRingEquiv.toRingHom

private theorem Run.compare_round (i : ℕ) (O : OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1)))
    (f g : T.domain →+* Ω)
    (hf : RingHom.ker (T.preparedPoint i f) ∈ O.protected)
    (hg : RingHom.ker (T.preparedPoint i g) ∈ O.protected)
    (hne : T.preparedPoint i f ≠ T.preparedPoint i g)
    (hfy : f (T.ratio i) ≠ 0) (hgy : g (T.ratio i) ≠ 0) :
    let := O.finiteField
    g (T.ratio i) / f (T.ratio i) ∉ Units.val '' (boundedPowerTwists O.field Ω (i+1) : Set Ωˣ) := by
  let lift (u : T.domain →+* Ω) := ordinaryPoint O
    (u.comp (StageUnion.inclusion T.rings (i+1)).toRingHom)
  have hres (u : T.domain →+* Ω) :
      (lift u).comp (algebraMap (T.prepared i).1.ring O.equation.affine) = T.preparedPoint i u := by
    ext1 a
    apply congrArg u
    exact Subtype.ext (O.fixes a)
  have hy (u : T.domain →+* Ω) : lift u (OrdinaryPresentation.ratio (T.prepared i).1.endpoint 0 O.equation.lower O.equation.m O.equation.n) =
      u (T.ratio i) := by
    change u (StageUnion.inclusion T.rings (i+1) (O.model _)) = u (T.ratio i)
    rw [O.ratio_eq]
    rfl
  let j : O.protected := ⟨_,hf⟩
  let l : O.protected := ⟨_,hg⟩
  have h := O.equation.separates_lifts (lift f) (lift g) (i := j) (j := l)
    (congrArg RingHom.ker (hres f)) (congrArg RingHom.ker (hres g))
    (by simpa only [hres] using hne) (by simpa only [hy] using hfy) (by simpa only [hy] using hgy)
  simpa only [hy] using h

private theorem Run.finite_ratio_zeros
    (O : ∀ i, OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1))) (f : T.domain →+* Ω) :
    {i | f (T.ratio i) = 0}.Finite := by
  apply (subsingleton_ratio_zeros T.endpoint T.ratio f T.endpoint_eq_mul_ratio ?_).finite
  intro i hy hx
  let o := O i
  let Q := o.equation
  let φ := ordinaryPoint o (f.comp (StageUnion.inclusion T.rings (i+1)).toRingHom)
  let x := OrdinaryPresentation.endpoint (T.prepared i).1.endpoint 0 Q.lower Q.m Q.n
  let y := OrdinaryPresentation.ratio (T.prepared i).1.endpoint 0 Q.lower Q.m Q.n
  have hX : φ x = 0 := by
    change f (StageUnion.inclusion T.rings (i+1) (o.model x)) = 0
    rw [show o.model x = _ from o.endpoint_eq]
    exact hx
  have hY : φ y = 0 := by
    change f (StageUnion.inclusion T.rings (i+1) (o.model y)) = 0
    rw [show o.model y = _ from o.ratio_eq]
    exact hy
  exact Q.endpoint_ne_zero_at_ratio_zero φ hY hX

/-- In the fair run, every ordered, disjoint bounded-weight block family separates
maps of the entire union to the algebraic closure of the prime field. -/
theorem Run.ordered_blocks_separate [Algebra (ZMod p) T.domain]
    (O : ∀ i, OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1)))
    {R : ℕ} (B : ℕ → BoundedRatioBlock (ZMod p) R) (ho : BoundedRatioBlock.Ordered B)
    (f g : T.domain →+* Ω) (hag : ∀ n, f ((B n).value T.ratio) = g ((B n).value T.ratio)) :
    f = g := by
  let iField (i : ℕ) := (O i).field
  let (i : ℕ) : Fintype (iField i) := (O i).finiteField
  apply disjoint_blocks_separate_of_late_comparison p T.ratio iField _ (T.finite_ratio_zeros O)
    B (fun _ _ hij => ho.disjoint hij) f g hag
  intro u v hne
  filter_upwards [T.eventually_ne_preparedPoints u v hne, T.eventually_protected_kernel O u,
    T.eventually_protected_kernel O v] with i hdiff hu hv
  have prev (w : T.domain →+* Ω) (hw : RingHom.ker (T.preparedPoint i w) ∈ (O i).protected)
      (j : ℕ) (hj : j < i) : w (T.ratio j) ∈ iField i := by
    let z := (T.stage (j+1)).1.ratio
    let a : (T.prepared i).1.ring := ⟨(z : CommonField p), (T.before i).le (T.rings.monotone hj z.property)⟩
    exact (O i).fieldValues ⟨_,hw⟩ (T.preparedPoint i w) rfl a
  refine ⟨fun j hj => ⟨prev u hu j hj, prev v hv j hj⟩, ?_⟩
  intro h₁ h₂ htw
  apply T.compare_round i (O i) u v hu hv hdiff h₁ h₂
  obtain ⟨z,hz,hval⟩ := htw
  obtain ⟨d,hd,hdi,c,hc⟩ := mem_boundedPowerTwists.mp hz
  exact ⟨z, mem_boundedPowerTwists.mpr ⟨d,hd,hdi.trans (Nat.le_succ i),c,hc⟩, hval⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

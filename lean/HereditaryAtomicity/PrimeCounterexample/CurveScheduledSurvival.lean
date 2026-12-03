import HereditaryAtomicity.PrimeCounterexample.CurveBalancedSuccessor
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinarySuccessor
import HereditaryAtomicity.PrimeCounterexample.DivisorCutoff
import HereditaryAtomicity.PrimeCounterexample.StageCriterion

/-! # Endpoint survival of scheduled primitive roots

Survival in the union is witnessed by evaluation at a geometric endpoint zero
in an ordinary stage. A balanced repair has two specified affine coordinates.
Their opposite specializations, followed by the ordinary endpoint-zero lift,
give survival witnesses for both coordinates of the same factorization.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open HereditaryAtomicity.CharTwoCounterexample
open scoped WithZero

variable {p : ℕ} [Fact p.Prime]

/-- Every geometric point on the old endpoint has a continuation at the new endpoint. -/
def Stage.LiftsEndpoint (S U : Stage (CurveSeed.Ring p) (CommonField p) p) (h : S.ring ≤ U.ring) : Prop :=
  ∀ φ : S.ring →+* AlgebraicClosure (ZMod p), φ S.endpoint = 0 →
    ∃ ψ : U.ring →+* AlgebraicClosure (ZMod p), ψ.comp (Subalgebra.inclusion h).toRingHom = φ ∧ ψ U.endpoint = 0

/-- Transport a geometric lift of a vanishing affine coordinate through the
equivalence with the embedded successor. -/
private theorem lift_vanishing_coordinate {S U : Stage (CurveSeed.Ring p) (CommonField p) p}
    (h : S.ring ≤ U.ring) {B : Type*} [CommRing B] [Algebra S.ring B]
    [Algebra (CurveSeed.Ring p) B] (f : B ≃ₐ[CurveSeed.Ring p] U.ring)
    (hbase : ∀ r : S.ring, (f (algebraMap S.ring B r) : CommonField p) = r)
    {φ : S.ring →+* AlgebraicClosure (ZMod p)} {b : B}
    (hl : ∃ ψ : B →+* AlgebraicClosure (ZMod p), ψ.comp (algebraMap S.ring B) = φ ∧ ψ b = 0) :
    ∃ χ : U.ring →+* AlgebraicClosure (ZMod p),
      χ.comp (Subalgebra.inclusion h).toRingHom = φ ∧ χ (f b) = 0 := by
  obtain ⟨ψ, hψ, he⟩ := hl
  refine ⟨ψ.comp f.symm.toRingHom, RingHom.ext fun r => ?_, ?_⟩
  · have hr : Subalgebra.inclusion h r = f (algebraMap S.ring B r) :=
      Subtype.ext (hbase r).symm
    change ψ (f.symm (Subalgebra.inclusion h r)) = φ r
    rw [hr, f.symm_apply_apply]
    exact DFunLike.congr_fun hψ r
  · change ψ (f.symm (f b)) = 0
    rwa [f.symm_apply_apply]

/-- The actual ordinary affine coordinates give both sorts of continuation of
every old endpoint point, one vanishing on each new coordinate. -/
theorem CurveEquation.lifts_of_equiv {S U : Stage (CurveSeed.Ring p) (CommonField p) p}
    (h : S.Ordinary U) {ι : Type*} [Fintype ι] {I : ι ↪ Ideal S.ring} {round : ℕ}
    {twists : Finset (AlgebraicClosure (ZMod p))ˣ} {v : Valuation (FractionRing S.ring) ℤᵐ⁰}
    (Q : CurveEquation p S.endpoint v I twists round) (f : Q.affine ≃ₐ[CurveSeed.Ring p] U.ring)
    (hx : f (OrdinaryPresentation.endpoint S.endpoint 0 Q.lower Q.m Q.n) = U.endpoint)
    (hy : f (OrdinaryPresentation.ratio S.endpoint 0 Q.lower Q.m Q.n) = U.ratio)
    (hbase : ∀ r : S.ring, (f (algebraMap S.ring Q.affine r) : CommonField p) = r) :
    S.LiftsEndpoint U h.le ∧ ∀ φ : S.ring →+* AlgebraicClosure (ZMod p), φ S.endpoint = 0 →
      ∃ ψ : U.ring →+* AlgebraicClosure (ZMod p),
        ψ.comp (Subalgebra.inclusion h.le).toRingHom = φ ∧ ψ U.ratio = 0 := by
  constructor <;> intro φ hφ
  · obtain ⟨ψ, hψ, he, _⟩ := (Q.lifts φ hφ).2
    rw [← hx]
    exact lift_vanishing_coordinate h.le f hbase ⟨ψ, hψ, he⟩
  · obtain ⟨ψ, hψ, he, _⟩ := (Q.lifts φ hφ).1
    rw [← hy]
    exact lift_vanishing_coordinate h.le f hbase ⟨ψ, hψ, he⟩

/-- The polynomial seed has its rational point given by evaluation at zero. -/
theorem seed_has_endpoint_point (p : ℕ) [Fact p.Prime] :
    ∃ φ : (seedStage p).ring →+* AlgebraicClosure (ZMod p), φ (seedStage p).endpoint = 0 := by
  let e := Algebra.botEquivOfInjective (seedMap_injective p)
  let φ := (Polynomial.eval₂RingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) 0).comp e.toRingHom
  refine ⟨φ, ?_⟩
  change Polynomial.eval₂ _ _ (e (algebraMap (CurveSeed.Ring p) _ (CurveSeed.endpoint p))) = 0
  rw [e.commutes]
  simp [CurveSeed.endpoint]

/-- The embedded affine cover and the two positive exponents of a selected repair. -/
def Stage.PresentedRepair (S U : Stage (CurveSeed.Ring p) (CommonField p) p) (w : CommonField p) : Prop :=
  ∃ (a : S.Request) (m n : ℕ) (ι : FactorCover.Ring a.val m n ≃ₐ[CurveSeed.Ring p] U.ring),
    (a.val : CommonField p) = w ∧ 0 < m ∧ 0 < n ∧ ¬ p ∣ m ∧ p ∣ m+n ∧
    ∀ r : S.ring, (ι (algebraMap S.ring _ r) : CommonField p) = r

variable {σ : Type*} {view : σ → Stage (CurveSeed.Ring p) (CommonField p) p} (T : Run view)

namespace Run

/-- The value of the union element is nonzero at an endpoint point of some
ordinary stage containing it. -/
def Survives (w : T.domain) : Prop :=
  ∃ (i : ℕ) (x : T.rings i) (φ : T.rings i →+* AlgebraicClosure (ZMod p)),
    StageUnion.inclusion T.rings i x = w ∧ φ (view (T.stage i)).endpoint = 0 ∧ φ x ≠ 0

theorem survives_of_not_dvd (i : ℕ) (x : T.rings i)
    (hrad : (Ideal.span {(view (T.stage i)).endpoint}).IsRadical)
    (hx : ¬ (view (T.stage i)).endpoint ∣ x) :
    T.Survives (StageUnion.inclusion T.rings i x) := by
  let A := T.rings i
  let : CharP A p := A.val.toRingHom.charP Subtype.val_injective p
  let : Algebra (ZMod p) A := ZMod.algebra _ _
  let : Module.Finite (CurveSeed.Ring p) A := (view (T.stage i)).finite
  let : Algebra.FiniteType (ZMod p) A := by
    apply RingHom.finiteType_algebraMap.mp
    have h : algebraMap (ZMod p) A = (algebraMap (CurveSeed.Ring p) A).comp
        (algebraMap (ZMod p) (CurveSeed.Ring p)) := Subsingleton.elim _ _
    rw [h]
    exact (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType (CurveSeed.Ring p) A)).comp
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨φ, he, hx'⟩ := DivisorCutoff.exists_surviving_point_of_not_dvd
    (k' := ZMod p) (B := A) (F := AlgebraicClosure (ZMod p)) (isRadical_iff_span_singleton.mpr hrad) hx
  exact ⟨i, x, φ, rfl, he, hx'⟩

/-- Integrality lifts old points to the prepared ring, whose endpoint agrees with the old one. -/
theorem lifts_prepared (i : ℕ) :
    (view (T.stage i)).LiftsEndpoint (view (T.prepared i)) (T.before i).le := by
  let S := view (T.stage i)
  let U := view (T.prepared i)
  let inc := Subalgebra.inclusion (T.before i).le
  let : Module.Finite (CurveSeed.Ring p) U.ring := U.finite
  have hint : inc.toRingHom.IsIntegral := RingHom.IsIntegral.tower_top
    (algebraMap (CurveSeed.Ring p) S.ring) inc.toRingHom (Algebra.IsIntegral.isIntegral (R := CurveSeed.Ring p) (A := U.ring))
  intro φ hφ
  obtain ⟨ψ, hψ, he⟩ := DivisorCutoff.exists_endpoint_lift_of_integral (T.before i).le
    hint S.endpoint φ hφ
  exact ⟨ψ, hψ, (congrArg ψ (Subtype.ext (T.frozen_endpoint i))).trans he⟩

variable (hord : ∀ i, (view (T.prepared i)).LiftsEndpoint (view (T.stage (i+1))) (T.ordinary i).le)

include hord

/-- Continuing through both half-steps gives the point-lifting hypothesis of divisor descent. -/
theorem lifts_next (i : ℕ) :
    (view (T.stage i)).LiftsEndpoint (view (T.stage (i+1))) (T.rings.monotone (Nat.le_succ i)) := by
  intro φ hφ
  obtain ⟨ψ, hψ, he⟩ := T.lifts_prepared i φ hφ
  obtain ⟨χ, hχ, he'⟩ := hord i ψ he
  refine ⟨χ, RingHom.ext fun r => ?_, he'⟩
  exact (DFunLike.congr_fun hχ (Subalgebra.inclusion (T.before i).le r)).trans
    (DFunLike.congr_fun hψ r)

/-- A single point of the polynomial seed continues to every ordinary stage. -/
theorem stage_has_endpoint_point (hseed : view (T.stage 0) = seedStage p) (i : ℕ) :
    ∃ φ : (view (T.stage i)).ring →+* AlgebraicClosure (ZMod p), φ (view (T.stage i)).endpoint = 0 := by
  induction i with
  | zero => rw [hseed]; exact seed_has_endpoint_point p
  | succ i ih =>
    obtain ⟨φ, hφ⟩ := ih
    obtain ⟨ψ, _, hψ⟩ := T.lifts_next hord i φ hφ
    exact ⟨ψ, hψ⟩

/-- A point on a prepared endpoint witnesses survival after continuing to the next
ordinary stage. Its values on the prepared ring are preserved. -/
theorem survives_of_prepared_point (i : ℕ) (x : (view (T.prepared i)).ring)
    (φ : (view (T.prepared i)).ring →+* AlgebraicClosure (ZMod p)) (he : φ (view (T.prepared i)).endpoint = 0)
    (hx : φ x ≠ 0) : T.Survives (Subalgebra.inclusion (T.prepared_le i) x) := by
  obtain ⟨ψ, hψ, h0⟩ := hord i φ he
  exact ⟨i+1, Subalgebra.inclusion (T.ordinary i).le x, ψ, rfl, h0,
    (DFunLike.congr_fun hψ x).trans_ne hx⟩

/-- At a nonempty job the two actual coordinates give both the balanced
factorization and surviving children in the union. -/
theorem surviving_children_of_repair (i : ℕ) {w : T.domain}
    (hpres : (view (T.stage i)).PresentedRepair (view (T.prepared i)) (w : CommonField p))
    (φ : (view (T.stage i)).ring →+* AlgebraicClosure (ZMod p)) (hφ : φ (view (T.stage i)).endpoint = 0) :
    ∃ (b c : T.domain) (m n : ℕ), b * c = w ∧ ¬ p ∣ m ∧ p ∣ m+n ∧
      b^m + c^n = 1 ∧ T.Survives b ∧ T.Survives c := by
  obtain ⟨a,m,n,ι,ha,hm,hn,hmp,hsum,hbase⟩ := hpres
  obtain ⟨left,right,_,hle,hre,hlb,_,_,hrc⟩ :=
    balanced_stage_zero_lifts a hm hn ι hbase (T.frozen_endpoint i) φ hφ
  let b := ι (FactorCover.B a.val m n)
  let c := ι (FactorCover.C a.val m n)
  let inc := Subalgebra.inclusion (T.prepared_le i)
  refine ⟨inc b, inc c, m, n, ?_, hmp, hsum, ?_,
    T.survives_of_prepared_point hord i b left hle (hlb.trans_ne one_ne_zero),
    T.survives_of_prepared_point hord i c right hre (hrc.trans_ne one_ne_zero)⟩
  · apply Subtype.ext
    change (ι (FactorCover.B a.val m n) * ι (FactorCover.C a.val m n) : (view (T.prepared i)).ring).val = _
    rw [← map_mul, FactorCover.mul_coordinates, hbase, ha]
  · simpa only [map_add, map_pow, map_one, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, b, c] using
      congrArg (inc.comp ι.toAlgHom)
      (FactorCover.add_powers a.val m n)

/-- Every power of a survivor is indivisible by all ratios from its witness
stage onward. At the tested index the endpoint point continues along the
ratio-zero branch, on which the original function is still nonzero. -/
theorem eventually_not_dvd_powers_of_survives
    (hzero : ∀ i (φ : (view (T.prepared i)).ring →+* AlgebraicClosure (ZMod p)),
      φ (view (T.prepared i)).endpoint = 0 →
        ∃ ψ : T.rings (i+1) →+* AlgebraicClosure (ZMod p),
          ψ.comp (Subalgebra.inclusion (T.ordinary i).le).toRingHom = φ ∧
          ψ (view (T.stage (i+1))).ratio = 0)
    {w : T.domain} (hw : T.Survives w) :
    ∃ j, ∀ i ≥ j, ∀ n : ℕ, ¬ T.ratio i ∣ w^n := by
  obtain ⟨j,x,φ,rfl,he,hx⟩ := hw
  refine ⟨j, fun i hji n => ?_⟩
  apply DivisorCutoff.not_dvd_pow_of_surviving_point (A := T.rings) (F := AlgebraicClosure (ZMod p))
    (fun l => (view (T.stage l)).endpoint)
    _ (T.lifts_next hord) hji φ he x hx (view (T.stage (i+1))).ratio _ n
  · intro l
    let f := Subalgebra.inclusion (T.rings.monotone (Nat.le_succ l))
    let : Module.Finite (CurveSeed.Ring p) (T.rings (l+1)) := (view (T.stage (l+1))).finite
    exact RingHom.IsIntegral.tower_top (algebraMap (CurveSeed.Ring p) (T.rings l)) f.toRingHom
      (Algebra.IsIntegral.isIntegral (R := CurveSeed.Ring p) (A := T.rings (l+1)))
  · intro ψ hψ
    obtain ⟨χ, hχ, h0⟩ := T.lifts_prepared i ψ hψ
    obtain ⟨τ, hτ, ht⟩ := hzero i χ h0
    exact ⟨τ, RingHom.ext fun r =>
      (DFunLike.congr_fun hτ (Subalgebra.inclusion (T.before i).le r)).trans
        (DFunLike.congr_fun hχ r), ht⟩

variable (hseed : view (T.stage 0) = seedStage p)
variable (hrad : ∀ i, (Ideal.span {(view (T.stage i)).endpoint}).IsRadical)
variable (hrepair : ∀ i w, job view i (fun j => T.stage j) = some w →
  (view (T.stage i)).PresentedRepair (view (T.prepared i)) w)

include hseed hrad hrepair

/-- Fair scheduling serves every primitive nonsurvivor in a single balanced
repair. The same pair of children satisfies the relation and the two survival tests. -/
theorem split_of_not_survives (i : ℕ) (x : T.rings i)
    (hprimitive : ∀ z : FractionRing (T.rings i), z^p ≠ algebraMap (T.rings i) _ x)
    (hns : ¬ T.Survives (StageUnion.inclusion T.rings i x)) :
    ∃ (b c : T.domain) (m n : ℕ), b * c = StageUnion.inclusion T.rings i x ∧
      ¬ p ∣ m ∧ p ∣ m+n ∧ b^m + c^n = 1 ∧ T.Survives b ∧ T.Survives c := by
  classical
  have hdvd : (view (T.stage i)).endpoint ∣ x := by
    by_contra h
    exact hns (T.survives_of_not_dvd i x (hrad i) h)
  let f : (view (T.stage i)).Request :=
    ⟨x, hdvd, (primitive_iff_stage p (T.rings i) x).mpr hprimitive⟩
  let code := (view (T.stage i)).enumerate.symm f
  let l := Nat.pair i code + 1
  have hj : job view l (fun j => T.stage j) = some (x : CommonField p) := by
    let read (ij : ℕ × ℕ) : CommonField p := ((view (T.stage ij.1)).enumerate ij.2).val
    change some (read (Nat.unpair (Nat.pair i code))) = _
    rw [Nat.unpair_pair]
    simp [read,code,f]
  obtain ⟨φ, hφ⟩ := T.stage_has_endpoint_point hord hseed l
  exact T.surviving_children_of_repair hord l (hrepair l (x : CommonField p) hj) φ hφ

/-- On this union, a positive-pole element has a maximal affine Frobenius root
in its own normal stage. Its survival or its scheduled repair supplies precisely
the two alternatives in the one-split criterion. -/
theorem isHereditarilyAtomic_of_surviving_floors [CharP T.domain p] [Algebra (ZMod p) T.domain]
    (L : NonnegativeAdditiveLength T.domain)
    (hconst : ∀ u : T.domain, u ≠ 0 → L.degree u = 0 → IsIntegral (ZMod p) u)
    (pole : (i : ℕ) → Valuation (FractionRing (T.rings i)) ℤᵐ⁰)
    (hpos : ∀ i (x : T.rings i), ¬ IsIntegral (ZMod p) (StageUnion.inclusion T.rings i x) →
      0 < (pole i (algebraMap (T.rings i) _ x)).log)
    (hfloor : ∀ x : T.domain, T.Survives x → ∀ a : ℕ, HasDivisorFloor L (x^(p^a)))
    (hreturn : ∀ S : Subring T.domain, ¬ WfDvdMonoid S →
      ∀ v : T.domain, ∃ a : ℕ, v^(p^a) ∈ S) : Factorization.IsHereditarilyAtomic T.domain := by
  apply isHereditarilyAtomic_of_elementwise_return L hconst _ hreturn
  intro u hu
  obtain ⟨i, hi⟩ := (StageUnion.mem_ring T.rings).mp u.property
  let x : T.rings i := ⟨u,hi⟩
  let inc := StageUnion.inclusion T.rings i
  let : IsIntegrallyClosed (T.rings i) := (view (T.stage i)).normal
  obtain ⟨a,w,hw,hprim,_⟩ := exists_affine_maximal_power_root p (Fact.out : p.Prime).one_lt
    (T.rings i) _ (pole i) x (hpos i x hu)
  have heq : inc w^(p^a) = u := (map_pow inc w _).symm.trans (congrArg inc hw)
  by_cases hs : T.Survives (inc w)
  · exact Or.inl (heq ▸ hfloor _ hs a)
  · obtain ⟨b,c,m,n,hbc,hmp,hsum,hrel,hb,hc⟩ :=
      T.split_of_not_survives hord hseed hrad hrepair i w hprim hs
    let split : PoweredSplit p u := ⟨b,c,a,m,n,hmp,hsum,hrel,hbc ▸ heq⟩
    exact Or.inr ⟨split, hfloor b hb a, hfloor c hc a⟩

end Run

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

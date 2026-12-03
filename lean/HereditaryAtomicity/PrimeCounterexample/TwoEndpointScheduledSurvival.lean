import HereditaryAtomicity.PrimeCounterexample.TwoEndpointUnion
import HereditaryAtomicity.PrimeCounterexample.BlockDivisorFloor
import HereditaryAtomicity.PrimeCounterexample.StageCriterion

/-! # Two-colour survival and balanced factorization on the alternating union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower

open CharTwoCounterexample Factorization
open scoped WithZero

variable {Ω F : Type*} [Field Ω] [Field F] [IsAlgClosed F]

/-- On an inactive colour, any extension of the point preserves its endpoint
value. On the active colour use the endpoint sheet of the ordinary cover. -/
theorem Ordinary.lift_colour {A B : Stage Ω} {b : Bool} (o : Ordinary F A B b)
    (c : Bool) (P : A.ring →+* F) (hP : P (A.endpoint c) = 0) :
    ∃ Q : B.ring →+* F, Q.comp (Subring.inclusion o.le) = P ∧ Q (B.endpoint c) = 0 := by
  by_cases h : c = b
  · subst c; exact (o.lifts P hP).1
  · obtain ⟨Q,hQ⟩ := exists_extend_geometric_point_of_isIntegral (Subring.inclusion o.le)
      (Subring.inclusion_injective _) o.integral P
    have he : B.endpoint c = Subring.inclusion o.le (A.endpoint c) := Subtype.ext (o.keep c h)
    exact ⟨Q,hQ,he ▸ (RingHom.congr_fun hQ _).trans hP⟩

namespace Run
variable {k σ : Type*} [Field k] {p : ℕ} {field : σ → IntermediateField k (AlgebraicClosure k)}
    {view : σ → Stage Ω} {eligible : σ → Ω → Prop} (T : Run field view eligible p F)

/-- Each colour has a geometric point at which the element survives, in a
stage containing it. Their stages and their points may differ. -/
def Survives (w : T.domain) : Prop :=
  ∀ b, ∃ (i : ℕ) (a : (T.atStage i).ring) (P : (T.atStage i).ring →+* F),
    T.inc i a = w ∧ P ((T.atStage i).endpoint b) = 0 ∧ P a ≠ 0

theorem eventually_not_dvd_powers {w : T.domain} (hw : T.Survives w) :
    ∃ j, ∀ i ≥ j, ∀ n : ℕ, ¬ T.y i ∣ w^n := by
  choose j a P ha he hu using hw
  refine ⟨max (j false) (j true),fun i hi n => ?_⟩
  let c := decide (i%2=1)
  have hji : j c ≤ i := (show j c ≤ max (j false) (j true) by
    cases c
    · exact Nat.le_max_left ..
    · exact Nat.le_max_right ..).trans hi
  rw [← ha c]
  exact DivisorCutoff.not_dvd_pow_of_surviving_point (A := T.rings)
    (fun j => (T.atStage j).endpoint c) (fun j => (T.ordinary j).integral)
    (fun j => (T.ordinary j).lift_colour c) hji (P c) (he c) (a c) (hu c)
    (T.atStage (i+1)).ratio (fun Q hQ => ((T.ordinary i).lifts Q hQ).2) n

/-- A single finite set of earlier ratio sizes bounds all positive small
divisors of each surviving power. -/
theorem floor_of_survives {k' : Type*} [Field k'] [Algebra k' T.domain]
    (L : NonnegativeAdditiveLength T.domain) (hy : ∀ i, 0 < L.degree (T.y i))
    (hsmall : ∀ w : T.domain, w ≠ 0 → 0 < L.degree w → HasSmallBlockDivisors L k' T.y w)
    {w : T.domain} (hw : T.Survives w) (n : ℕ) : HasDivisorFloor L (w^n) := by
  obtain ⟨j,x,P,hx,_,hn⟩ := hw false
  have hnz : w ≠ 0 := hx ▸ (map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr
    (fun h => hn (h ▸ P.map_zero))
  have hpow := pow_ne_zero n hnz
  by_cases hpos : 0 < L.degree (w^n)
  · obtain ⟨j,hj⟩ := T.eventually_not_dvd_powers hw
    exact hasDivisorFloor_of_smallBlocks_of_eventually_not_dvd L T.y hy hpow
      (hsmall _ hpow hpos) ⟨j,fun i hi => hj i hi n⟩
  · refine ⟨1,zero_lt_one,?_⟩
    rintro d ⟨c,hc⟩ hd _
    obtain ⟨hd0,hc0⟩ := mul_ne_zero_iff.mp (hc ▸ hpow)
    exact (hpos (by rw [hc,L.map_mul d c hd0 hc0]; linarith [L.nonneg c hc0])).elim

/-- A point on either seed divisor extends along that colour throughout the run. -/
theorem endpoint_point (hseed : ∀ c, ∃ P : (T.atStage 0).ring →+* F, P ((T.atStage 0).endpoint c) = 0)
    (i : ℕ) (c : Bool) : ∃ Q : (T.atStage i).ring →+* F, Q ((T.atStage i).endpoint c) = 0 := by
  induction i with
  | zero => exact hseed c
  | succ i ih =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,_,hQ⟩ := (T.ordinary i).lift_colour c P hP
    exact ⟨Q,hQ⟩

/-- A served job yields a single factorization in the union for which both
children survive on both colours. -/
theorem children_of_job
    (hseed : ∀ c, ∃ P : (T.atStage 0).ring →+* F, P ((T.atStage 0).endpoint c) = 0)
    {i : ℕ} {w : T.domain} (hj : T.job i = some (w : Ω)) :
    ∃ (x y : T.domain) (m n : ℕ), x*y=w ∧ ¬p ∣ m ∧ p ∣ m+n ∧ x^m+y^n=1 ∧
      T.Survives x ∧ T.Survives y := by
  obtain ⟨A,h,o,hkids⟩ := T.round i
  obtain ⟨x,y,m,n,hxy,hm,hs,hrel,hpt⟩ := hkids w hj
  let toD := (T.inc (i+1)).comp (Subring.inclusion o.le)
  have surv (a : A.ring)
      (hQ : ∀ P : (T.atStage i).ring →+* F, ∃ Q : A.ring →+* F,
        Q.comp (Subring.inclusion h.le) = P ∧ Q a ≠ 0) : T.Survives (toD a) := by
    intro c
    obtain ⟨P,hP⟩ := T.endpoint_point hseed i c
    obtain ⟨Q,he,hQ⟩ := hQ P
    have eq : A.endpoint c = Subring.inclusion h.le ((T.atStage i).endpoint c) := Subtype.ext (h.keep c)
    have hv : Q (A.endpoint c) = 0 := eq ▸ (RingHom.congr_fun he _).trans hP
    obtain ⟨V,hV,heV⟩ := o.lift_colour c Q hv
    exact ⟨i+1,Subring.inclusion o.le a,V,rfl,heV,(RingHom.congr_fun hV a).trans_ne hQ⟩
  exact ⟨toD x,toD y,m,n,Subtype.ext hxy,hm,hs,
    by simpa only [map_add,map_pow,map_one] using congrArg toD hrel,
    surv x (fun P => (hpt P).1),surv y (fun P => (hpt P).2)⟩

/-- If a primitive fails the two-colour survival test then at least one
radical marked endpoint divides it, giving eligibility for a balanced job. -/
theorem split_of_not_survives {k₀ : Type*} [Field k₀] [Algebra k₀ F]
    [∀ i, Algebra k₀ (T.atStage i).ring] [∀ i, Algebra.FiniteType k₀ (T.atStage i).ring]
    (L : NonnegativeAdditiveLength T.domain) (size : ∀ s, (view s).ring → ℝ)
    (hel : ∀ i w, eligible (T.stage i) w ↔ Eligible p (T.atStage i) (size (T.stage i)) w)
    (hs : ∀ i a, size (T.stage i) a = L.degree (T.inc i a))
    (h5 : ∀ i c, 5 ≤ L.degree (T.ep i c))
    (hrad : ∀ i c, IsRadical ((T.atStage i).endpoint c))
    (hseed : ∀ c, ∃ P : (T.atStage 0).ring →+* F, P ((T.atStage 0).endpoint c) = 0)
    (w : T.domain) (hw : w ≠ 0)
    (hprim : ∀ z : FractionRing T.domain, z^p ≠ algebraMap T.domain _ w)
    (hns : ¬T.Survives w) :
    ∃ (x y : T.domain) (m n : ℕ), x*y=w ∧ ¬p ∣ m ∧ p ∣ m+n ∧ x^m+y^n=1 ∧
      T.Survives x ∧ T.Survives y := by
  obtain ⟨i,hi⟩ := (StageUnion.mem_ring T.rings).mp w.property
  let a : (T.atStage i).ring := ⟨w,hi⟩
  have hd : ∃ c, (T.atStage i).endpoint c ∣ a := by
    by_contra! h
    apply hns
    intro c
    obtain ⟨P,hP,hQ⟩ := DivisorCutoff.exists_surviving_point_of_not_dvd (k' := k₀) (F := F) (hrad i c) (h c)
    exact ⟨i,a,P,rfl,hP,hQ⟩
  obtain ⟨c,z,hz⟩ := hd
  have he : w = T.ep i c * T.inc i z := (by change T.inc i a = _; rw [hz,map_mul]; rfl)
  obtain ⟨he0,hz0⟩ := mul_ne_zero_iff.mp (he ▸ hw)
  have hdeg : 5 ≤ L.degree w := by
    rw [he,L.map_mul _ _ he0 hz0]
    linarith [h5 i c,L.nonneg _ hz0]
  obtain ⟨j,hj,_⟩ := T.serves_primitive L size hel hs w hdeg hprim
  exact T.children_of_job hseed hj

/-- The extension of adjacent fraction fields induced by the literal inclusion. -/
def nextFractionMap (i : ℕ) : FractionRing (T.atStage i).ring →+* FractionRing (T.atStage (i+1)).ring :=
  IsFractionRing.lift (g := (algebraMap _ (FractionRing (T.atStage (i+1)).ring)).comp
    (Subring.inclusion (T.ordinary i).le)) ((IsFractionRing.injective _ _).comp (Subring.inclusion_injective _))

theorem nextFractionMap_algebraMap (i : ℕ) (x : (T.atStage i).ring) :
    T.nextFractionMap i (algebraMap _ _ x) = algebraMap _ _ (Subring.inclusion (T.ordinary i).le x) :=
  IsFractionRing.lift_algebraMap _ x

/-- Normality puts a hypothetical p-th root in the union itself, hence in
one common finite stage. Successive separability rules it out there. -/
theorem primitive_in_union [Fact p.Prime] [CharP T.domain p]
    [∀ j, IsIntegrallyClosed (T.atStage j).ring]
    (hsep : ∀ j, letI := (T.nextFractionMap j).toAlgebra
      Algebra.IsSeparable (FractionRing (T.atStage j).ring) (FractionRing (T.atStage (j+1)).ring))
    (i : ℕ) (w : (T.atStage i).ring)
    (hw : ∀ z : FractionRing (T.atStage i).ring, z^p ≠ algebraMap _ _ w) :
    ∀ z : FractionRing T.domain, z^p ≠ algebraMap _ _ (T.inc i w) := by
  have later (j : ℕ) (h : i ≤ j) : ∀ z : FractionRing (T.atStage j).ring,
      z^p ≠ algebraMap _ _ (Subring.inclusion (T.mono h) w) := by
    induction j,h using Nat.le_induction with
    | base => exact hw
    | succ j hj ih =>
      let := (T.nextFractionMap j).toAlgebra
      let : CharP (T.atStage j).ring p := (T.inc j).charP (Subalgebra.inclusion_injective _) p
      let : Algebra.IsSeparable (FractionRing (T.atStage j).ring) (FractionRing (T.atStage (j+1)).ring) := hsep j
      intro z
      have H := primitive_algebraMap_of_isSeparable p _ _ ih z
      change z^p ≠ T.nextFractionMap j (algebraMap _ _ _) at H
      rw [T.nextFractionMap_algebraMap] at H
      exact H
  let : IsIntegrallyClosed T.domain := T.normal fun _ => inferInstance
  intro z hz
  have hzint : IsIntegral T.domain z := IsIntegral.of_pow (Fact.out : p.Prime).pos (hz ▸ isIntegral_algebraMap)
  obtain ⟨a,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzint
  have ha : a^p = T.inc i w := (IsFractionRing.injective T.domain (FractionRing T.domain)) ((map_pow _ a p).trans hz)
  obtain ⟨j,hj⟩ := (StageUnion.mem_ring T.rings).mp a.property
  let t := max i j
  let q : (T.atStage t).ring := ⟨a,T.mono (Nat.le_max_right i j) hj⟩
  have hq : q^p = Subring.inclusion (T.mono (Nat.le_max_left i j)) w :=
    Subtype.ext (congrArg (fun a : T.domain => (a : Ω)) ha)
  apply later t (Nat.le_max_left i j) (algebraMap _ _ q)
  rw [← map_pow,hq]

/-- The primitive root is taken in a normal stage with a positive discrete
pole. Separability transfers its primitivity to the union. The scheduled
balanced job and the nonzero geometric evaluations give both divisor floors. -/
theorem hereditaryAtomic [Fact p.Prime] [CharP T.domain p] [Algebra (ZMod p) T.domain]
    {k' k₀ : Type*} [Field k'] [Algebra k' T.domain] [Field k₀] [Algebra k₀ F]
    [∀ i, Algebra k₀ (T.atStage i).ring] [∀ i, Algebra.FiniteType k₀ (T.atStage i).ring]
    [∀ i, IsIntegrallyClosed (T.atStage i).ring]
    (L : NonnegativeAdditiveLength T.domain) (size : ∀ s, (view s).ring → ℝ)
    (hel : ∀ i w, eligible (T.stage i) w ↔ Eligible p (T.atStage i) (size (T.stage i)) w)
    (hs : ∀ i a, size (T.stage i) a = L.degree (T.inc i a))
    (h5 : ∀ i c, 5 ≤ L.degree (T.ep i c)) (hy : ∀ i, 0 < L.degree (T.y i))
    (hrad : ∀ i c, IsRadical ((T.atStage i).endpoint c))
    (hseed : ∀ c, ∃ P : (T.atStage 0).ring →+* F, P ((T.atStage 0).endpoint c) = 0)
    (hconst : ∀ u : T.domain, u ≠ 0 → L.degree u = 0 → IsIntegral (ZMod p) u)
    (pole : (i : ℕ) → Valuation (FractionRing (T.atStage i).ring) ℤᵐ⁰)
    (hpos : ∀ i (x : (T.atStage i).ring), ¬ IsIntegral (ZMod p) (T.inc i x) →
      0 < (pole i (algebraMap (T.atStage i).ring _ x)).log)
    (hsep : ∀ i, letI := (T.nextFractionMap i).toAlgebra
      Algebra.IsSeparable (FractionRing (T.atStage i).ring) (FractionRing (T.atStage (i+1)).ring))
    (hsmall : ∀ w : T.domain, w ≠ 0 → 0 < L.degree w → HasSmallBlockDivisors L k' T.y w)
    (hreturn : ∀ S : Subring T.domain, ¬ WfDvdMonoid S → ∀ v : T.domain, ∃ a : ℕ, v^(p^a) ∈ S) :
    IsHereditarilyAtomic T.domain := by
  apply isHereditarilyAtomic_of_elementwise_return L hconst _ hreturn
  intro u hu
  obtain ⟨i,hi⟩ := (StageUnion.mem_ring T.rings).mp u.property
  let A := (T.atStage i).ring
  let x : A := ⟨u,hi⟩
  obtain ⟨a,w,hw,hp,_⟩ := exists_affine_maximal_power_root p (Fact.out : p.Prime).one_lt
    A _ (pole i) x (hpos i x hu)
  have heq : (T.inc i w)^(p^a) = u := (map_pow (T.inc i) w _).symm.trans (congrArg (T.inc i) hw)
  by_cases hsurv : T.Survives (T.inc i w)
  · exact Or.inl (heq ▸ T.floor_of_survives L hy hsmall hsurv _)
  · have hprim' := T.primitive_in_union hsep i w hp
    have hn : T.inc i w ≠ 0 := fun h => hprim' 0 (by
      rw [h,map_zero,zero_pow (Fact.out : p.Prime).ne_zero])
    obtain ⟨b,c,m,n,hbc,hm,hsum,hrel,hb,hc⟩ := T.split_of_not_survives (k₀ := k₀)
      L size hel hs h5 hrad hseed _ hn hprim' hsurv
    let split : PoweredSplit p u := ⟨b,c,a,m,n,hm,hsum,hrel,hbc ▸ heq⟩
    exact Or.inr ⟨split,T.floor_of_survives L hy hsmall hb _,T.floor_of_survives L hy hsmall hc _⟩

end Run
end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower

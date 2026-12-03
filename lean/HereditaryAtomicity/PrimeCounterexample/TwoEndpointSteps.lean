import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedStage
import HereditaryAtomicity.PrimeCounterexample.OrdinaryLocalDescent
import HereditaryAtomicity.PrimeCounterexample.BalancedCover

/-! # Embedded ordinary and balanced transitions with two marked endpoints

Both translations of the polynomial seed coordinate are marked. An integral
enlargement before the ordinary equation can include a change of constants
or a balanced preparation. The two ordinary zero lifts extend the original
point, including its values before that enlargement.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower

open CharTwoCounterexample Polynomial OrdinaryPresentation
open scoped Polynomial

variable {Ω F : Type*} [Field Ω] [Field F] [IsAlgClosed F]

/-- An affine stage in the common field with its two distinguished elements
and the most recent ordinary ratio. -/
structure Stage (Ω : Type*) [Field Ω] where
  ring : Subring Ω
  endpoint : Bool → ring
  ratio : ring

/-- The literal image of a marked algebra in the common field. -/
def Stage.image {C : Type*} [CommRing C] (g : C →+* Ω) (e : Bool → C) (t : C) : Stage Ω :=
  ⟨g.range, fun b => g.rangeRestrict (e b), g.rangeRestrict t⟩

/-- The two marked translations at the common mixed polynomial seed. -/
def seed {k l : Type*} [Field k] [Field l] (s : ℕ) (c : k →+* l) :
    Stage (MixedGeometricSeed.Ambient (Fin (s+1)) l) :=
  Stage.image (MixedGeometricSeed.seedMap (Fin (s+1)) c)
    (fun b => MvPolynomial.X 0 - MvPolynomial.C (if b then (1 : k) else 0)) 1

theorem seed_difference {k l : Type*} [Field k] [Field l] (s : ℕ) (c : k →+* l) :
    (seed s c).endpoint true = (seed s c).endpoint false - 1 := by
  apply Subtype.ext
  simp [seed, Stage.image]
  rfl

/-- The inclusion between consecutive embedded rings, with its integrality witness. -/
structure Extension (A B : Stage Ω) : Prop where
  le : A.ring ≤ B.ring
  integral : (Subring.inclusion le).IsIntegral

theorem Extension.refl (A : Stage Ω) : Extension A A :=
  ⟨le_rfl, (RingHom.id _).isIntegral_of_surjective Function.surjective_id⟩

theorem Extension.trans {A B C : Stage Ω} (h : Extension A B) (g : Extension B C) : Extension A C :=
  ⟨h.le.trans g.le, h.integral.trans _ _ g.integral⟩

/-- An integral embedding into the actual image of the top ring. -/
theorem Extension.image {A : Stage Ω} {C : Type*} [CommRing C] (i : A.ring →+* C)
    (hi : i.IsIntegral) (g : C →+* Ω) (hgi : g.comp i = A.ring.subtype)
    (e : Bool → C) (t : C) : Extension A (Stage.image g e t) := by
  have le : A.ring ≤ g.range := fun x hx => ⟨i ⟨x,hx⟩, RingHom.congr_fun hgi ⟨x,hx⟩⟩
  refine ⟨le, ?_⟩
  have h : Subring.inclusion le = g.rangeRestrict.comp i := RingHom.ext fun x =>
    Subtype.ext (RingHom.congr_fun hgi x).symm
  change (Subring.inclusion le).IsIntegral
  rw [h]
  exact hi.trans _ _ (g.rangeRestrict.isIntegral_of_surjective g.rangeRestrict_surjective)

/-- A balanced preparation keeps both endpoints and the last ratio. -/
structure Preparation (A B : Stage Ω) : Prop extends Extension A B where
  keep : ∀ b, (B.endpoint b : Ω) = A.endpoint b
  ratio : (B.ratio : Ω) = A.ratio

theorem Preparation.refl (A : Stage Ω) : Preparation A A := ⟨Extension.refl A, fun _ => rfl, rfl⟩

/-- The labelled ordinary step and the two different choices above each endpoint zero. -/
structure Ordinary (F : Type*) [Field F] (A B : Stage Ω) (b : Bool) : Prop extends Extension A B where
  keep : ∀ c, c ≠ b → (B.endpoint c : Ω) = A.endpoint c
  split : (A.endpoint b : Ω) = (B.endpoint b : Ω) * (B.ratio : Ω)
  lifts : ∀ P : A.ring →+* F, P (A.endpoint b) = 0 →
    (∃ Q : B.ring →+* F, Q.comp (Subring.inclusion le) = P ∧ Q (B.endpoint b) = 0) ∧
    (∃ Q : B.ring →+* F, Q.comp (Subring.inclusion le) = P ∧ Q B.ratio = 0)

/-- Extend an ordinary transition across its balanced preparation. -/
theorem Preparation.ordinary {A B C : Stage Ω} {b : Bool} (h : Preparation A B)
    (o : Ordinary F B C b) : Ordinary F A C b := by
  refine ⟨h.toExtension.trans o.toExtension, fun c hc => (o.keep c hc).trans (h.keep c),
    (h.keep b).symm.trans o.split, ?_⟩
  intro P hP
  obtain ⟨Q, hQ⟩ := exists_extend_geometric_point_of_isIntegral (Subring.inclusion h.le)
    (Subring.inclusion_injective _) h.integral P
  have eq : B.endpoint b = Subring.inclusion h.le (A.endpoint b) := Subtype.ext (h.keep b)
  obtain ⟨⟨V,hV,hx⟩,⟨W,hW,hy⟩⟩ := o.lifts Q (by rw [eq, ← hP]; exact RingHom.congr_fun hQ _)
  exact ⟨⟨V,RingHom.ext fun a => (RingHom.congr_fun hV _).trans (RingHom.congr_fun hQ a),hx⟩,
    ⟨W,RingHom.ext fun a => (RingHom.congr_fun hW _).trans (RingHom.congr_fun hQ a),hy⟩⟩

/-- Construct the ordinary step from its actual presented ring and a compatible
embedding. Only the intermediate base change must already be integral and injective. -/
theorem ordinary_image (A : Stage Ω) (b : Bool) {C : Type*} [CommRing C]
    (i : A.ring →+* C) (hi : Function.Injective i) (hint : i.IsIntegral)
    (w : C) (G : C[X]) {m n : ℕ} (hm : 0 < m) (hG : G.natDegree < n)
    (g : Ring (i (A.endpoint b)) w G m n →+* Ω) (hg : Function.Injective g)
    (hgi : (g.comp (algebraMap C _)).comp i = A.ring.subtype) :
    let e := i (A.endpoint b)
    let U := Ring e w G m n
    let T := Stage.image g (fun c => if c = b then endpoint e w G m n
      else algebraMap C U (i (A.endpoint c))) (ratio e w G m n)
    Ordinary F A T b := by
  intro e U T
  let j := algebraMap C U
  let E : U ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ h => hg (congrArg Subtype.val h), g.rangeRestrict_surjective⟩
  let : Module.Finite C U := finite e w G hm hG
  have extn : Extension A T :=
    Extension.image (j.comp i) (hint.trans _ _ (algebraMap_isIntegral_iff.mpr inferInstance)) g hgi _ _
  have ex (c : Bool) : T.endpoint c = E (if c = b then endpoint e w G m n else j (i (A.endpoint c))) := rfl
  have ey : T.ratio = E (ratio e w G m n) := rfl
  have commute (a : A.ring) : E (j (i a)) = Subring.inclusion extn.le a := Subtype.ext (RingHom.congr_fun hgi a)
  refine ⟨extn, ?_, ?_, ?_⟩
  · intro c hc
    rw [ex, ite_eq_right hc, commute]; rfl
  · rw [ex, ite_eq_left rfl, ey]
    change (A.endpoint b : Ω) = g (endpoint e w G m n) * g (ratio e w G m n)
    rw [← map_mul, mul_coordinates]
    exact (RingHom.congr_fun hgi (A.endpoint b)).symm
  · intro P hP
    obtain ⟨Q, hQ⟩ := exists_extend_geometric_point_of_isIntegral i hi hint P
    obtain ⟨⟨V,hV,hx⟩,⟨W,hW,hy⟩⟩ := exists_zero_point_extensions Q e w G hm hG
      ((RingHom.congr_fun hQ (A.endpoint b)).trans hP)
    have back (J : U →+* F) (hJ : J.comp j = Q) :
        (J.comp E.symm.toRingHom).comp (Subring.inclusion extn.le) = P := by
      ext a
      change J (E.symm (Subring.inclusion extn.le a)) = P a
      rw [← commute, E.symm_apply_apply]
      exact (RingHom.congr_fun hJ _).trans (RingHom.congr_fun hQ a)
    refine ⟨⟨V.comp E.symm.toRingHom,back V hV,?_⟩,⟨W.comp E.symm.toRingHom,back W hW,?_⟩⟩
    · rw [ex, ite_eq_left rfl]; change V (E.symm (E _)) = 0
      rwa [E.symm_apply_apply]
    · rw [ey]; change W (E.symm (E _)) = 0
      rwa [E.symm_apply_apply]

/-- A scheduled balanced split produces both of the required children in the
new ring, retaining both marked endpoints over the old ring. -/
theorem balanced_image (A : Stage Ω) (w : A.ring) (p : ℕ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : ¬p ∣ m) (hs : p ∣ m+n)
    (g : FactorCover.Ring w m n →+* Ω)
    (hg : g.comp (algebraMap A.ring _) = A.ring.subtype) :
    let j := algebraMap A.ring (FactorCover.Ring w m n)
    let T := Stage.image g (fun b => j (A.endpoint b)) (j A.ratio)
    Preparation A T ∧ ∃ u v : T.ring, (u : Ω) * (v : Ω) = w ∧
      ¬p ∣ m ∧ p ∣ m+n ∧ u^m + v^n = 1 := by
  intro j T
  let := FactorCover.finite w m n hm hn
  refine ⟨⟨Extension.image j (algebraMap_isIntegral_iff.mpr inferInstance) g hg _ _,
    fun b => RingHom.congr_fun hg (A.endpoint b), RingHom.congr_fun hg A.ratio⟩,
    g.rangeRestrict (FactorCover.B w m n),g.rangeRestrict (FactorCover.C w m n),?_,hp,hs,?_⟩
  · change g _ * g _ = _
    rw [← map_mul, FactorCover.mul_coordinates]
    exact RingHom.congr_fun hg w
  · change (g.rangeRestrict _ : g.range)^m + g.rangeRestrict _ ^n = 1
    exact (by simpa only [map_add, map_pow, map_one] using
      congrArg g.rangeRestrict (FactorCover.add_powers w m n))

/-- Each balanced child has a nonzero specialization over every old point.
For a zero of the input the two specializations may differ. -/
def Children (F : Type*) [Field F] (p : ℕ) (A B : Stage Ω) (le : A.ring ≤ B.ring) (w : Ω) : Prop :=
  ∃ (u v : B.ring) (m n : ℕ), (u : Ω)*(v : Ω) = w ∧ ¬p ∣ m ∧ p ∣ m+n ∧ u^m+v^n=1 ∧
    ∀ P : A.ring →+* F,
      (∃ Q : B.ring →+* F, Q.comp (Subring.inclusion le) = P ∧ Q u ≠ 0) ∧
      (∃ Q : B.ring →+* F, Q.comp (Subring.inclusion le) = P ∧ Q v ≠ 0)

/-- The two child lifts come from the distinct coordinate sheets of the
actual balanced algebra, even if both marked seeds give different old points. -/
theorem balanced_image_children (A : Stage Ω) (w : A.ring) (p : ℕ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : ¬p ∣ m) (hs : p ∣ m+n)
    (g : FactorCover.Ring w m n →+* Ω) (hinj : Function.Injective g)
    (hg : g.comp (algebraMap A.ring _) = A.ring.subtype) :
    let j := algebraMap A.ring (FactorCover.Ring w m n)
    let T := Stage.image g (fun b => j (A.endpoint b)) (j A.ratio)
    ∃ h : Preparation A T, Children F p A T h.le w := by
  intro j T
  let U := FactorCover.Ring w m n
  let E : U ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), g.rangeRestrict_surjective⟩
  let h := (balanced_image A w p hm hn hp hs g hg).1
  let u : T.ring := E (FactorCover.B w m n)
  let v : T.ring := E (FactorCover.C w m n)
  have prod : (u : Ω)*(v : Ω) = w := by
    change g _ * g _ = _
    rw [← map_mul, FactorCover.mul_coordinates]; exact RingHom.congr_fun hg w
  refine ⟨h,u,v,m,n,prod,hp,hs,?_,?_⟩
  · change (E (FactorCover.B w m n))^m+(E (FactorCover.C w m n))^n = (1 : g.range)
    simpa only [map_add,map_pow,map_one] using congrArg E (FactorCover.add_powers w m n)
  · intro P
    by_cases hz : P w = 0
    · obtain ⟨V,W,hV,hW,hVu,_,_,hWv⟩ := BalancedCover.zero_fibre_lifts P hz hm hn
      have back (J : U →+* F) (hJ : J.comp j = P) :
          (J.comp E.symm.toRingHom).comp (Subring.inclusion h.le) = P := by
        ext a
        have H : E (j a) = Subring.inclusion h.le a := Subtype.ext (RingHom.congr_fun hg a)
        change J (E.symm (Subring.inclusion h.le a)) = P a
        rw [← H, E.symm_apply_apply]; exact RingHom.congr_fun hJ a
      refine ⟨⟨V.comp E.symm.toRingHom,back V hV,?_⟩,⟨W.comp E.symm.toRingHom,back W hW,?_⟩⟩
      · change V (E.symm (E _)) ≠ 0
        rw [E.symm_apply_apply,hVu]; exact one_ne_zero
      · change W (E.symm (E _)) ≠ 0
        rw [E.symm_apply_apply,hWv]; exact one_ne_zero
    · obtain ⟨Q,hQ⟩ := exists_extend_geometric_point_of_isIntegral (Subring.inclusion h.le)
        (Subring.inclusion_injective _) h.integral P
      have eu : u*v = Subring.inclusion h.le w := Subtype.ext prod
      have nz : Q u * Q v ≠ 0 := by
        rw [← map_mul,eu]; exact (RingHom.congr_fun hQ w).trans_ne hz
      exact ⟨⟨Q,hQ,left_ne_zero_of_mul nz⟩,⟨Q,hQ,right_ne_zero_of_mul nz⟩⟩

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower

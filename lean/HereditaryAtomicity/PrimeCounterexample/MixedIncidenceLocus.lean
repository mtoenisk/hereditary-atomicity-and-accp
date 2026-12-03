import HereditaryAtomicity.PrimeCounterexample.MixedIncidenceFamily
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# The projected incidence bound on the old variety

The horizontal equation gives a quasi-finite candidate cover. On a
smooth old chart a point where the tagged cubic extension is singular
gives a common eliminant root on this cover.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedIncidence

open scoped Polynomial TensorProduct
open Polynomial MixedOrdinary OrdinaryPresentation
attribute [local instance] RingHom.ker_isPrime

/-- On the old chart where a coefficient of `H` is invertible, the
projection of the specialized horizontal/double-root incidence lies in
codimension at least two, uniformly in one principal open of cubics. -/
theorem exists_projected_incidence_open {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (e w : A) (T H : A[X]) (m n j : ℕ) (hj : IsUnit (H.coeff j)) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      ∀ {K : Type*} [Field K] (α : A →+* K) (y : K), y ≠ 0 → (H.map α).eval y = 0 →
        let d := α.comp (algebraMap k A)
        let P := ratioEliminant (α e) (α w)
          (T.map α + cubic (d (c 0)) (d (c 1)) (d (c 2)) (d (c 3))) m n
        P.eval y = 0 → P.derivative.eval y = 0 → 2 ≤ (RingHom.ker α).height := by
  let B := Localization.Away (AdjoinRoot.root H)
  let i := algebraMap A B
  let Hroot := AdjoinRoot.root H
  have hunit := IsLocalization.Away.algebraMap_isUnit (S := B) Hroot
  let u := hunit.unit
  have : Algebra.FiniteType A B := .trans (S := AdjoinRoot H) inferInstance inferInstance
  have : Algebra.FiniteType k B := .trans (S := A) inferInstance inferInstance
  have : Algebra.QuasiFinite A B := quasiFinite_horizontal_chart H j hj
  obtain ⟨a,ha,hopen⟩ := exists_double_root_open (k := k) (i e) (i w) (T.map i) m n u
  refine ⟨a,ha,?_⟩
  intro c hc K _ α y hy hH
  dsimp only
  intro h₀ h₁
  let ψ := AdjoinRoot.lift α y (show H.eval₂ α y = 0 by rwa [← Polynomial.eval_map])
  have hψ : IsUnit (ψ Hroot) := by simpa [ψ,Hroot] using isUnit_iff_ne_zero.mpr hy
  let φ := IsLocalization.Away.lift (S := B) Hroot hψ
  have hφ : φ.comp i = α := by
    ext b
    change φ (algebraMap A B b) = α b
    rw [IsScalarTower.algebraMap_apply A (AdjoinRoot H) B, IsLocalization.Away.lift_eq]
    exact AdjoinRoot.lift_of _
  have hφb (b : A) : φ (i b) = α b := DFunLike.congr_fun hφ b
  have hφk : φ.comp (algebraMap k B) = α.comp (algebraMap k A) := by
    ext b
    change φ (algebraMap k B b) = α (algebraMap k A b)
    rw [IsScalarTower.algebraMap_apply k A B]
    exact hφb _
  have hφu : φ (u : B) = y := by
    rw [show (u : B) = algebraMap (AdjoinRoot H) B Hroot from hunit.unit_spec,
      IsLocalization.Away.lift_eq]
    exact AdjoinRoot.lift_root _
  have hspec := hopen c hc φ
  dsimp only at hspec
  rw [hφb, hφb, Polynomial.map_map, hφ, hφk, hφu] at hspec
  have hprime := RingHom.ker_isPrime φ
  let q : PrimeSpectrum B := ⟨RingHom.ker φ,hprime⟩
  have he : q.asIdeal.under A = RingHom.ker α := by
    rw [← hφ]
    rfl
  have hle := height_le_height_under_of_quasiFinite (A := A) q
  rw [he] at hle
  exact (hspec h₀ h₁).trans hle

/-- It suffices that the detected coefficient be nonzero at the point in
question. Work on its principal open before choosing the parameter polynomial. -/
theorem exists_projected_incidence_open_at_coeff {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (e w : A) (T H : A[X]) (m n j : ℕ) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      ∀ {K : Type*} [Field K] (α : A →+* K) (y : K), α (H.coeff j) ≠ 0 →
        y ≠ 0 → (H.map α).eval y = 0 →
        let d := α.comp (algebraMap k A)
        let P := ratioEliminant (α e) (α w)
          (T.map α + cubic (d (c 0)) (d (c 1)) (d (c 2)) (d (c 3))) m n
        P.eval y = 0 → P.derivative.eval y = 0 → 2 ≤ (RingHom.ker α).height := by
  let s := H.coeff j
  let B := Localization.Away s
  let i := algebraMap A B
  have : Algebra.FiniteType k B := .trans (S := A) inferInstance inferInstance
  have hcoef : IsUnit ((H.map i).coeff j) := by
    rw [Polynomial.coeff_map]
    exact IsLocalization.Away.algebraMap_isUnit s
  obtain ⟨a,ha,hopen⟩ := exists_projected_incidence_open (k := k) (i e) (i w)
    (T.map i) (H.map i) m n j hcoef
  refine ⟨a,ha,?_⟩
  intro c hc K _ α y hs hy hH
  dsimp only
  intro h₀ h₁
  let φ := IsLocalization.Away.lift (S := B) (g := α) s (isUnit_iff_ne_zero.mpr hs)
  have hφ : φ.comp i = α := IsLocalization.Away.lift_comp s _
  have hφk : φ.comp (algebraMap k B) = α.comp (algebraMap k A) := by
    ext b
    change φ (algebraMap k B b) = α (algebraMap k A b)
    rw [IsScalarTower.algebraMap_apply k A B]
    exact DFunLike.congr_fun hφ _
  have hspec := hopen c hc φ y hy (by simpa [Polynomial.map_map, hφ] using hH)
  dsimp only at hspec
  rw [show φ (i e) = α e from DFunLike.congr_fun hφ _, show φ (i w) = α w from DFunLike.congr_fun hφ _,
    Polynomial.map_map, hφ, hφk] at hspec
  have hprime := RingHom.ker_isPrime φ
  let q : PrimeSpectrum B := ⟨RingHom.ker φ,hprime⟩
  have he : q.asIdeal.under A = RingHom.ker α := by rw [← hφ]; rfl
  have hle := height_le_height_under_of_quasiFinite (A := A) q
  rw [he] at hle
  exact (hspec h₀ h₁).trans hle

/-- A height bound on an upstairs prime also bounds its contraction under
going down, hence in particular under a flat algebra. -/
theorem under_height_le_of_goingDown {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.HasGoingDown A B] (n : ℕ) (Q : PrimeSpectrum B) (hQ : Q.asIdeal.height ≤ n) :
    (Q.asIdeal.under A).height ≤ n := by
  let p := PrimeSpectrum.comap (algebraMap A B)
  change (p Q).asIdeal.height ≤ n
  induction n generalizing Q with
  | zero =>
    rw [PrimeSpectrum.height_eq_orderHeight]
    apply Order.height_le_coe_iff.mpr
    intro r hr
    obtain ⟨S,hS,hpr,_⟩ := Q.asIdeal.exists_ideal_lt_liesOver_of_lt
      (R := A) (p := r.asIdeal) (q := Q.asIdeal.under A) hr
    rw [PrimeSpectrum.height_eq_orderHeight] at hQ
    have h := (Order.height_le_coe_iff.mp hQ) (⟨S, hpr⟩ : PrimeSpectrum B) hS
    exact (not_lt_of_ge (show 0 ≤ Order.height (⟨S,hpr⟩ : PrimeSpectrum B) from bot_le) h).elim
  | succ n ih =>
    rw [PrimeSpectrum.height_eq_orderHeight]
    apply Order.height_le_coe_iff.mpr
    intro r hr
    obtain ⟨S,hS,hpr,hunder⟩ := Q.asIdeal.exists_ideal_lt_liesOver_of_lt
      (R := A) (p := r.asIdeal) (q := Q.asIdeal.under A) hr
    rw [PrimeSpectrum.height_eq_orderHeight] at hQ
    let s : PrimeSpectrum B := ⟨S,hpr⟩
    have hs := (Order.height_le_coe_iff.mp hQ) s hS
    rw [Nat.cast_succ, ENat.lt_add_one_iff (by simp)] at hs ⊢
    have hs' : s.asIdeal.height ≤ n := by rwa [PrimeSpectrum.height_eq_orderHeight]
    have he : p s = r := PrimeSpectrum.ext (S.over_def r.asIdeal).symm
    have h := ih s hs'
    rw [he,PrimeSpectrum.height_eq_orderHeight] at h
    exact h

/-- At nonzero ratio, loss of smoothness forces both horizontal incidence
and the two independent cubic-jet conditions. On a detected tangent
chart these cannot occur over a prime of height at most one. -/
theorem exists_tagged_smooth_open_on_direction {k A ι : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] [Fintype ι]
    (e b : A) (N m n : ℕ) (hm : 0 < m) (h : ι → A) (slot : ι → ℕ)
    (hslot : Function.Injective slot) (j : ι) (hj : 0 < slot j) (D : Derivation k A A) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      let F := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
      ∀ {K : Type*} [Field K] (β : Ring e (b^N) F m n →+* K),
        let α := β.comp (algebraMap A (Ring e (b^N) F m n))
        (RingHom.ker α).height ≤ 1 → α (D (h j)) ≠ 0 → β (ratio e (b^N) F m n) ≠ 0 →
          Algebra.IsSmoothAt k (RingHom.ker β) := by
  let H := horizontalNumerator e b N m h slot D
  let T : A[X] := X^5 + X^6 + ∑ i, C (h i) * X ^ slot i
  obtain ⟨a,ha,hopen⟩ := exists_projected_incidence_open_at_coeff (k := k) e (b^N)
    T H m n (m + slot j)
  refine ⟨a,ha,?_⟩
  intro c hc
  let F := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
  dsimp only
  intro K _ β
  let α := β.comp (algebraMap A (Ring e (b^N) F m n))
  let y := β (ratio e (b^N) F m n)
  intro hdim hD hy
  by_contra hbad
  have hH : (H.map α).eval y = 0 := horizontal_root_of_missing_chart e b N m n hm h slot
    (c 0) (c 1) (c 2) (c 3) D β
    (minor_eq_zero_of_not_smoothAt e (b^N) F m n β hbad _ _)
  have hcoef : α (H.coeff (m+slot j)) ≠ 0 := by
    rwa [show H.coeff (m+slot j) = D (h j) from coeff_horizontalNumerator e b N m h slot D hslot j hj]
  have hr := double_root_of_not_smoothAt e (b^N) F hm β hbad
  change _ = 0 ∧ _ = 0 at hr
  have hF : F.map α = T.map α + cubic
      ((α.comp (algebraMap k A)) (c 0)) ((α.comp (algebraMap k A)) (c 1))
      ((α.comp (algebraMap k A)) (c 2)) ((α.comp (algebraMap k A)) (c 3)) := by
    change (T + (cubic (c 0) (c 1) (c 2) (c 3)).map (algebraMap k A)).map α = _
    simp [cubic]
  change (ratioEliminant (α e) (α (b^N)) (F.map α) m n).eval y = 0 ∧
    (ratioEliminant (α e) (α (b^N)) (F.map α) m n).derivative.eval y = 0 at hr
  rw [hF] at hr
  have htwo := hopen c hc α y hcoef hy hH hr.1 hr.2
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (htwo.trans hdim)

/-- A nonempty open works simultaneously at all height-at-most-one old
points on a smooth affine chart; the input cover may use infinitely
many derivations. Quasi-compactness cuts it down before intersecting the
parameter opens. -/
theorem exists_tagged_smooth_open_of_detected_directions {k A ι : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] [Fintype ι]
    (e b : A) (N m n : ℕ) (hm : 0 < m) (h : ι → A) (slot : ι → ℕ)
    (hslot : Function.Injective slot) (hpos : ∀ j, 0 < slot j)
    (hdet : ∀ p : PrimeSpectrum A, p.asIdeal.height ≤ 1 →
      ∃ (D : Derivation k A A) (j : ι), D (h j) ∉ p.asIdeal) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      let F := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
      ∀ P : PrimeSpectrum (Ring e (b^N) F m n), (P.asIdeal.under A).height ≤ 1 →
        ratio e (b^N) F m n ∉ P.asIdeal → Algebra.IsSmoothAt k P.asIdeal := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let S := {p : PrimeSpectrum A | p.asIdeal.height ≤ 1}
  let U (i : Derivation k A A × ι) := PrimeSpectrum.basicOpen (i.1 (h i.2))
  have hcov : S ⊆ ⋃ i, (U i : Set (PrimeSpectrum A)) := by
    intro p hp
    obtain ⟨D,j,hD⟩ := hdet p hp
    exact Set.mem_iUnion.mpr ⟨(D,j),hD⟩
  obtain ⟨L,hL⟩ := (TopologicalSpace.NoetherianSpace.isCompact S).elim_finite_subcover
    (fun i => (U i : Set (PrimeSpectrum A))) (fun i => (U i).isOpen) hcov
  let F (c : Fin 4 → k) := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
  let Good (i : ↥L) (c : Fin 4 → k) :=
    ∀ P : PrimeSpectrum (Ring e (b^N) (F c) m n), (P.asIdeal.under A).height ≤ 1 →
      i.val.1 (h i.val.2) ∉ P.asIdeal.under A →
      ratio e (b^N) (F c) m n ∉ P.asIdeal → Algebra.IsSmoothAt k P.asIdeal
  have good (i : ↥L) : ∃ a : Parameters k, a ≠ 0 ∧ ∀ c, MvPolynomial.eval c a ≠ 0 → Good i c := by
    obtain ⟨a,ha,ho⟩ := exists_tagged_smooth_open_on_direction e b N m n hm h slot hslot
      i.val.2 (hpos i.val.2) i.val.1
    refine ⟨a,ha,?_⟩
    intro c hc P hP hd hy
    let R := Ring e (b^N) (F c) m n
    let β := algebraMap R P.asIdeal.ResidueField
    let α := β.comp (algebraMap A R)
    have hβ : RingHom.ker β = P.asIdeal := P.asIdeal.ker_algebraMap_residueField
    have hα : RingHom.ker α = P.asIdeal.under A := by
      change (RingHom.ker β).comap (algebraMap A R) = P.asIdeal.under A
      rw [hβ]
    have hsm := ho c hc β (hα ▸ hP) (show i.val.1 (h i.val.2) ∉ RingHom.ker α by rwa [hα])
      (show ratio e (b^N) (F c) m n ∉ RingHom.ker β by rwa [hβ])
    exact (congrArg (fun p : PrimeSpectrum R => Algebra.IsSmoothAt k p.asIdeal)
      (show (⟨RingHom.ker β,inferInstance⟩ : PrimeSpectrum R) = P from PrimeSpectrum.ext hβ)).mp hsm
  obtain ⟨a,ha,ho⟩ := exists_common_cubic_open Good good
  refine ⟨a,ha,?_⟩
  intro c hc
  dsimp only
  intro P hP hy
  let p := PrimeSpectrum.comap (algebraMap A _) P
  have hcover := hL (show p ∈ S from hP)
  obtain ⟨i,hcover⟩ := Set.mem_iUnion.mp hcover
  obtain ⟨hi,hd⟩ := Set.mem_iUnion.mp hcover
  exact ho c hc ⟨i,hi⟩ P hP hd hy

/-- On a smooth old chart there is a single nonempty open of cubics that
is smooth in codimension one away from the simultaneous endpoint/ratio
zero set, including the zero-ratio vertical chart. -/
theorem exists_tagged_smooth_heightOne_open {k A ι : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.Smooth k A] [Fintype ι]
    (e b : A) (he : e ≠ 0) (N m n : ℕ) (hm : 0 < m) (hmk : (m : k) ≠ 0)
    (h : ι → A) (slot : ι → ℕ) (hslot : Function.Injective slot) (hpos : ∀ j, 0 < slot j)
    (hdeg : ∀ c : Fin 4 → k, (taggedTail h slot (c 0) (c 1) (c 2) (c 3)).natDegree < n)
    (hdet : ∀ p : PrimeSpectrum A, p.asIdeal.height ≤ 1 →
      ∃ (D : Derivation k A A) (j : ι), D (h j) ∉ p.asIdeal) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      let F := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
      ∀ P : PrimeSpectrum (Ring e (b^N) F m n), P.asIdeal.height ≤ 1 →
        (endpoint e (b^N) F m n ∉ P.asIdeal ∨ ratio e (b^N) F m n ∉ P.asIdeal) →
          Algebra.IsSmoothAt k P.asIdeal := by
  obtain ⟨a,ha,ho⟩ := exists_tagged_smooth_open_of_detected_directions e b N m n hm
    h slot hslot hpos hdet
  refine ⟨a,ha,?_⟩
  intro c hc
  let F := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
  let R := Ring e (b^N) F m n
  have : Module.Free A R := .of_basis (signedBasis e (b^N) F he hm (hdeg c))
  dsimp only
  intro P hP haxis
  by_cases hy : ratio e (b^N) F m n ∈ P.asIdeal
  · have hx := haxis.resolve_right (not_not.mpr hy)
    let β := algebraMap R P.asIdeal.ResidueField
    let κ := β.comp (algebraMap k R)
    have hmc : (m : P.asIdeal.ResidueField) ≠ 0 := by simpa using κ.injective.ne hmk
    have hv := vertical_chart_at_zero_ratio k e (b^N) F m n β
      (Ideal.algebraMap_residueField_eq_zero.mpr hy)
      (fun h => hx (Ideal.algebraMap_residueField_eq_zero.mp h)) hmc
    exact smoothAt_of_minor e (b^N) F m n (verticalDerivation k 0) (verticalDerivation k 1)
      P.asIdeal (fun h => hv (Ideal.algebraMap_residueField_eq_zero.mpr h))
  · exact ho c hc P (under_height_le_of_goingDown (A := A) 1 P hP) hy

/-- The old singular locus having codimension at least two provides
finitely many smooth affine principal charts covering every old prime
of height at most one. -/
theorem exists_finite_smooth_charts {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FinitePresentation k A]
    (h : ∀ p : PrimeSpectrum A, p.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k p.asIdeal) :
    ∃ L : Finset A, (∀ a ∈ L, Algebra.Smooth k (Localization.Away a)) ∧
      ∀ p : PrimeSpectrum A, p.asIdeal.height ≤ 1 → ∃ a ∈ L, a ∉ p.asIdeal := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let I := {a : A // Algebra.Smooth k (Localization.Away a)}
  let S := {p : PrimeSpectrum A | p.asIdeal.height ≤ 1}
  let U (i : I) := PrimeSpectrum.basicOpen i.val
  have hcov : S ⊆ ⋃ i, (U i : Set (PrimeSpectrum A)) := by
    intro p hp
    have := h p hp
    obtain ⟨a,ha,hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k p.asIdeal
    exact Set.mem_iUnion.mpr ⟨⟨a,hs⟩,ha⟩
  obtain ⟨L,hL⟩ := (TopologicalSpace.NoetherianSpace.isCompact S).elim_finite_subcover
    (fun i => (U i : Set (PrimeSpectrum A))) (fun i => (U i).isOpen) hcov
  refine ⟨L.image Subtype.val, ?_, ?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact i.property
  · intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hL hp)
    obtain ⟨hi,hp⟩ := Set.mem_iUnion.mp hi
    exact ⟨i.val,Finset.mem_image_of_mem _ hi,hp⟩

end HereditaryAtomicity.PrimeCounterexample.MixedIncidence

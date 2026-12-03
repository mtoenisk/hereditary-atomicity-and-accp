import HereditaryAtomicity.AdditiveLengthCriteria
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Endpoint fibres in the characteristic-two tower

A geometric point on the old endpoint has two kinds of lift in an ordinary
cover step. One keeps the endpoint zero. The other kills the new ratio
and hence detects its failure to divide a surviving element in the small-divisor argument.
All points in the finite-stage arguments are homomorphisms of rings.
-/

namespace HereditaryAtomicity.CharTwoCounterexample

open Polynomial
open scoped Polynomial

/-- At a zero of the old endpoint, the presentation `X * g - C e`
admits both a zero-coordinate lift and a lift annihilating the new endpoint. -/
theorem ordinary_endpoint_sheets
    {R Ω : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω]
    (P : R →+* Ω) (g : R[X]) (e : R)
    (he : P e = 0) (hg : g.Monic) (hdeg : g.degree ≠ 0) (hcoeff : P (g.coeff 0) ≠ 0) :
    let p := X * g - C e
    (∃ Q : AdjoinRoot p →+* Ω, Q.comp (AdjoinRoot.of p) = P ∧
      Q (AdjoinRoot.root p) = 0 ∧ Q (AdjoinRoot.mk p g) ≠ 0) ∧
    (∃ Q : AdjoinRoot p →+* Ω, Q.comp (AdjoinRoot.of p) = P ∧
      Q (AdjoinRoot.root p) ≠ 0 ∧ Q (AdjoinRoot.mk p g) = 0) := by
  dsimp only
  let p := X * g - C e
  have hzero : p.eval₂ P 0 = 0 := by simp [p, he]
  constructor
  · refine ⟨AdjoinRoot.lift P 0 hzero, AdjoinRoot.lift_comp_of _, AdjoinRoot.lift_root _, ?_⟩
    simpa [AdjoinRoot.lift_mk, Polynomial.eval₂_at_zero] using hcoeff
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (g.map P) (by rwa [hg.degree_map])
    have hr0 : g.eval₂ P r = 0 := by simpa [IsRoot, eval_map] using hr
    have hrne : r ≠ 0 := by
      rintro rfl
      exact hcoeff (by simpa [Polynomial.eval₂_at_zero] using hr0)
    have hrel : p.eval₂ P r = 0 := by simp [p, he, hr0]
    refine ⟨AdjoinRoot.lift P r hrel, AdjoinRoot.lift_comp_of _, ?_, ?_⟩
    · simpa using hrne
    · simpa using hr0

/-- The same two sheets for the monogenic presentation used by an ordinary
stage, with the new endpoint represented by the polynomial quotient by X. -/
theorem ordinary_endpoint_sheets_divX
    {R Ω : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω]
    (P : R →+* Ω) (f : R[X]) (e : R)
    (he : P e = 0) (hf : f.Monic) (hdeg : 1 < f.natDegree)
    (hf0 : f.coeff 0 = 0) (hf1 : P (f.coeff 1) ≠ 0) :
    let p := f - C e
    (∃ Q : AdjoinRoot p →+* Ω, Q.comp (AdjoinRoot.of p) = P ∧
      Q (AdjoinRoot.root p) = 0 ∧ Q (AdjoinRoot.mk p f.divX) ≠ 0) ∧
    (∃ Q : AdjoinRoot p →+* Ω, Q.comp (AdjoinRoot.of p) = P ∧
      Q (AdjoinRoot.root p) ≠ 0 ∧ Q (AdjoinRoot.mk p f.divX) = 0) := by
  have hX : X * f.divX = f := by simpa [hf0] using X_mul_divX_add f
  have hpred : f.natDegree - 1 + 1 = f.natDegree := by omega
  have hm : f.divX.Monic := by
    change f.divX.coeff f.divX.natDegree = 1
    rw [coeff_divX, natDegree_divX_eq_natDegree_tsub_one, hpred]
    exact hf
  have hpos : 0 < f.divX.natDegree := by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
  have h := ordinary_endpoint_sheets P f.divX e he hm
    (natDegree_pos_iff_degree_pos.mp hpos).ne' (by simpa [coeff_divX] using hf1)
  dsimp only at h ⊢
  rw [hX] at h
  exact h

/-- A geometric point extends across every injective integral extension, even if its
evaluation has a nontrivial kernel. -/
theorem exists_extend_geometric_point_of_isIntegral
    {A B Ω : Type*} [CommRing A] [CommRing B] [Field Ω] [IsAlgClosed Ω]
    (i : A →+* B) (hi : Function.Injective i) (hint : i.IsIntegral) (p : A →+* Ω) :
    ∃ q : B →+* Ω, q.comp i = p := by
  let := i.toAlgebra
  let : Algebra.IsIntegral A B := ⟨hint⟩
  let : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hi
  let : (RingHom.ker p).IsPrime := RingHom.ker_isPrime p
  obtain ⟨Q, -, hQ, hover⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker p) (⊥ : Ideal B)
    (by simp [← RingHom.ker_eq_comap_bot])
  let : Q.IsPrime := hQ
  let : Q.LiesOver (RingHom.ker p) := (Ideal.liesOver_iff _ _).2 hover.symm
  let : Algebra (A ⧸ (RingHom.ker p)) Ω := p.kerLift.toAlgebra
  let : Module.IsTorsionFree (A ⧸ (RingHom.ker p)) Ω :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr (RingHom.kerLift_injective p)
  let : Algebra.IsIntegral (A ⧸ (RingHom.ker p)) (B ⧸ Q) :=
    Algebra.IsIntegral.tower_top (R := A) (S := A ⧸ (RingHom.ker p))
  let lift : (B ⧸ Q) →ₐ[A ⧸ (RingHom.ker p)] Ω := IsAlgClosed.lift
  refine ⟨lift.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun a => ?_⟩
  exact lift.commutes (Ideal.Quotient.mk (RingHom.ker p) a)

section Tower

variable {D Ω : Type*} [CommRing D] [Field Ω]
    {A : ℕ → Subring D} (hA : Monotone A)

/-- A property of points preserved by at least one lift at each step can be
preserved to any specified later stage. -/
theorem exists_point_over_of_step
    (F : (n : ℕ) → (A n →+* Ω) → Prop)
    (hstep : ∀ n (P : A n →+* Ω), F n P → ∃ Q : A (n+1) →+* Ω,
      Q.comp (Subring.inclusion (hA (Nat.le_succ n))) = P ∧ F (n+1) Q)
    {i j : ℕ} (hij : i ≤ j) (P : A i →+* Ω) (hP : F i P) :
    ∃ Q : A j →+* Ω, Q.comp (Subring.inclusion (hA hij)) = P ∧ F j Q := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨P, RingHom.ext fun _ => rfl, hP⟩
  | succ j hij ih =>
    obtain ⟨Q, hQ, hF⟩ := ih
    obtain ⟨T, hT, hT'⟩ := hstep j Q hF
    refine ⟨T, RingHom.ext (fun x => ?_), hT'⟩
    exact (DFunLike.congr_fun hT (Subring.inclusion (hA hij) x)).trans
      (DFunLike.congr_fun hQ x)

/-- A surviving value can be followed up the endpoint fibre to the input
stage of a chosen ratio. Taking the zero-coordinate lift there yields a
geometric point killing the ratio but preserving the surviving value. -/
theorem exists_zero_ratio_point
    (endpoint : (n : ℕ) → A n)
    (hactive : ∀ n (P : A n →+* Ω), P (endpoint n) = 0 → ∃ Q : A (n+1) →+* Ω,
      Q.comp (Subring.inclusion (hA (Nat.le_succ n))) = P ∧ Q (endpoint (n+1)) = 0)
    {i j : ℕ} (hij : i ≤ j) (P : A i →+* Ω) (hP : P (endpoint i) = 0)
    (t : A (j+1)) (hzero : ∀ Q : A j →+* Ω, Q (endpoint j) = 0 →
      ∃ T : A (j+1) →+* Ω, T.comp (Subring.inclusion (hA (Nat.le_succ j))) = Q ∧ T t = 0) :
    ∃ T : A (j+1) →+* Ω, T.comp (Subring.inclusion (hA (hij.trans (Nat.le_succ j)))) = P ∧
      T t = 0 := by
  obtain ⟨Q, hQ, hE⟩ := exists_point_over_of_step hA
    (fun n p => p (endpoint n) = 0) hactive hij P hP
  obtain ⟨T, hT, ht⟩ := hzero Q hE
  refine ⟨T, RingHom.ext (fun x => ?_), ht⟩
  exact (DFunLike.congr_fun hT (Subring.inclusion (hA hij) x)).trans (DFunLike.congr_fun hQ x)

/-- A finite-stage geometric point that kills `t` and sees `w` excludes
divisibility `t ∣ w^n` in the whole union. Only a finite extension of the
point is needed to test any proposed cofactor. -/
theorem not_dvd_pow_in_union_of_point
    (hcover : ∀ x : D, ∃ n, x ∈ A n)
    (hlift : ∀ n (P : A n →+* Ω), ∃ Q : A (n+1) →+* Ω,
      Q.comp (Subring.inclusion (hA (Nat.le_succ n))) = P)
    {i : ℕ} (P : A i →+* Ω) {t w : A i} (ht : P t = 0) (hw : P w ≠ 0) (n : ℕ) :
    ¬ (t : D) ∣ (w : D) ^ n := by
  rintro ⟨u, hu⟩
  obtain ⟨j, hj⟩ := hcover u
  let m := max i j
  have him : i ≤ m := le_max_left _ _
  have hjm : j ≤ m := le_max_right _ _
  obtain ⟨Q, hQ, _⟩ := exists_point_over_of_step hA (fun _ _ => True)
    (fun l p _ => (hlift l p).imp fun _ h => ⟨h, trivial⟩) him P trivial
  let f := Subring.inclusion (hA him)
  have hrel : f w ^ n = f t * (⟨u, hA hjm hj⟩ : A m) := Subtype.ext hu
  have h := congrArg Q hrel
  rw [map_pow, map_mul, show Q (f w) = P w from DFunLike.congr_fun hQ w,
    show Q (f t) = P t from DFunLike.congr_fun hQ t, ht, zero_mul] at h
  exact pow_ne_zero n hw h

/-- Each later ordinary ratio is excluded from every power of a function
nonzero at an endpoint point. Factorization steps only need point extension
and preservation of the endpoint zero. -/
theorem not_dvd_pow_of_surviving_endpoint
    (hcover : ∀ x : D, ∃ n, x ∈ A n)
    [IsAlgClosed Ω]
    (hint : ∀ n, (Subring.inclusion (hA (Nat.le_succ n))).IsIntegral)
    (endpoint : (n : ℕ) → A n)
    (hactive : ∀ n (P : A n →+* Ω), P (endpoint n) = 0 → ∃ Q : A (n+1) →+* Ω,
      Q.comp (Subring.inclusion (hA (Nat.le_succ n))) = P ∧ Q (endpoint (n+1)) = 0)
    {i j : ℕ} (hij : i ≤ j) (P : A i →+* Ω) (hP : P (endpoint i) = 0)
    (w : A i) (hw : P w ≠ 0) (t : A (j+1))
    (hzero : ∀ Q : A j →+* Ω, Q (endpoint j) = 0 →
      ∃ T : A (j+1) →+* Ω, T.comp (Subring.inclusion (hA (Nat.le_succ j))) = Q ∧ T t = 0)
    (n : ℕ) : ¬ (t : D) ∣ (w : D) ^ n := by
  obtain ⟨T, hT, ht⟩ := exists_zero_ratio_point hA endpoint hactive hij P hP t hzero
  let f := Subring.inclusion (hA (hij.trans (Nat.le_succ j)))
  have hTw : T (f w) ≠ 0 := (DFunLike.congr_fun hT w).symm ▸ hw
  apply not_dvd_pow_in_union_of_point hA hcover _ T ht hTw n
  intro l p
  exact exists_extend_geometric_point_of_isIntegral
    (Subring.inclusion (hA (Nat.le_succ l))) (Subring.inclusion_injective _) (hint l) p

end Tower
/-- A reduced principal fibre in an affine algebra is detected by its geometric points. -/
theorem dvd_iff_vanishes_on_geometric_fibre
    {k A Ω : Type*} [Field k] [CommRing A] [Field Ω] [IsAlgClosed Ω]
    [Algebra k A] [Algebra k Ω] [Algebra.FiniteType k A]
    {e w : A} (he : IsRadical e) :
    e ∣ w ↔ ∀ φ : A →ₐ[k] Ω, φ e = 0 → φ w = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ φ hφ
    simp [hφ]
  · intro h
    let I : Ideal A := Ideal.span {e}
    have hrad : I.IsRadical := isRadical_iff_span_singleton.mp he
    have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
    apply Ideal.mem_span_singleton.mp
    change w ∈ I
    rw [← hrad.radical, I.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨hIm, hm⟩
    let : m.IsMaximal := hm
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    let : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
    let ι : (A ⧸ m) →ₐ[k] Ω := IsAlgClosed.lift
    have he₀ : Ideal.Quotient.mk m e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hIm (Ideal.subset_span (Set.mem_singleton e)))
    have hw := h (ι.comp (Ideal.Quotient.mkₐ k m)) (by simpa using congrArg ι he₀)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply ι.injective
    simpa using hw

/-- Any divisor of the nonzero reduced original endpoint retains the geometric
vanishing test in the current finite-stage ring. -/
theorem dvd_iff_vanishes_on_endpoint_fibre
    {k A Ω : Type*} [Field k] [CommRing A] [IsDomain A] [Field Ω] [IsAlgClosed Ω]
    [Algebra k A] [Algebra k Ω] [Algebra.FiniteType k A]
    {e e₁ w : A} (he₁ : IsRadical e₁) (he₁₀ : e₁ ≠ 0) (he : e ∣ e₁) :
    e ∣ w ↔ ∀ φ : A →ₐ[k] Ω, φ e = 0 → φ w = 0 :=
  dvd_iff_vanishes_on_geometric_fibre (he₁.of_dvd he₁₀ he)

/-- A nonzero affine function smaller than the current reduced endpoint
survives at a geometric point of its zero fibre. On the characteristic-two curve this applies to
every leaf of size less than 11/2 since every endpoint has size greater than 6. -/
theorem exists_endpoint_point_of_smaller_size
    {k A Ω : Type*} [Field k] [CommRing A] [IsDomain A] [Field Ω] [IsAlgClosed Ω]
    [Algebra k A] [Algebra k Ω] [Algebra.FiniteType k A]
    (L : NonnegativeAdditiveLength A) {e e₁ w : A} (he₁ : IsRadical e₁)
    (he₁₀ : e₁ ≠ 0) (he : e ∣ e₁) (hw : w ≠ 0) (hsize : L.degree w < L.degree e) :
    ∃ P : A →ₐ[k] Ω, P e = 0 ∧ P w ≠ 0 := by
  by_contra! h
  obtain ⟨u, hu⟩ := (dvd_iff_vanishes_on_endpoint_fibre he₁ he₁₀ he).mpr h
  have hne : e * u ≠ 0 := hu ▸ hw
  have hsum := L.map_mul e u (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)
  rw [hu, hsum] at hsize
  exact (not_lt_of_ge (L.nonneg u (right_ne_zero_of_mul hne)))
    ((add_lt_iff_neg_left _).mp hsize)

/-- Over a perfect field each reduced finite fibre remains reduced through
any essentially finite type formally unramified step on the fibre rings. -/
theorem isReduced_of_unramified_over_finite_fibre
    (k A B : Type*) [Field k] [PerfectField k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Module.Finite k A] [IsReduced A] [Algebra.EssFiniteType A B]
    [Algebra.FormallyUnramified A B] : IsReduced B := by
  let : IsArtinianRing A := IsArtinianRing.of_finite k A
  let (I : MaximalSpectrum A) : Field (A ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
  have (I : MaximalSpectrum A) : Algebra.FormallyEtale k (A ⧸ I.asIdeal) :=
    Algebra.FormallyEtale.of_isSeparable k _
  have : Algebra.FormallyEtale k A :=
    .of_equiv ((IsArtinianRing.equivPi A).restrictScalars k).symm
  have : Algebra.FormallyUnramified k B := .comp k A B
  have : Algebra.EssFiniteType k B := .comp k A B
  exact Algebra.FormallyUnramified.isReduced_of_field k B

/-- The original reduced endpoint remains radical at the next stage if the
transition on its zero fibre is formally unramified. -/
theorem isRadical_map_endpoint_of_unramified_fibre
    (k : Type*) {A B : Type*} [Field k] [PerfectField k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (e : A) (he : IsRadical e) [Module.Finite k (A ⧸ Ideal.span {e})]
    [Algebra.FiniteType A B]
    [Algebra.FormallyUnramified (A ⧸ Ideal.span {e})
      (B ⧸ (Ideal.span {e}).map (algebraMap A B))] :
    IsRadical (algebraMap A B e) := by
  let I : Ideal A := Ideal.span {e}
  let J := I.map (algebraMap A B)
  have : IsReduced (A ⧸ I) :=
    (Ideal.isRadical_iff_quotient_reduced I).mp (isRadical_iff_span_singleton.mp he)
  have : IsScalarTower k (A ⧸ I) (B ⧸ J) := IsScalarTower.to₁₃₄ k A (A ⧸ I) (B ⧸ J)
  have hJ : J.IsRadical := (Ideal.isRadical_iff_quotient_reduced J).mpr
    (isReduced_of_unramified_over_finite_fibre k (A ⧸ I) (B ⧸ J))
  apply isRadical_iff_span_singleton.mpr
  simpa only [J, I, Ideal.map_span, Set.image_singleton] using hJ

end HereditaryAtomicity.CharTwoCounterexample

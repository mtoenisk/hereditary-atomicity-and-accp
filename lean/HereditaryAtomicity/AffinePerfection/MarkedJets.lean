import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Prescribed finite jets in an affine chart

Finite families of jets at distinct closed points of an affine scheme can be
prescribed independently. On a standard projective chart, a solution lifts to
homogeneous polynomials of all sufficiently large degrees.

For rational marked points, sections with zero prescribed jets recover all
affine coordinate functions by ratios near each unmarked rational point.
These interpolation statements supply the linear systems in the affine slicing lemma.
-/

open MvPolynomial

namespace HereditaryAtomicity.AffinePerfection

/-- Chinese remainder interpolation at closed points, with independent orders. -/
theorem exists_prescribed_affine_jets {A ι : Type*} [CommRing A] [Finite ι]
    (M : ι → Ideal A) (hM : ∀ i, (M i).IsMaximal) (hd : Function.Injective M)
    (e : ι → ℕ) (jets : ∀ i, A ⧸ (M i) ^ (e i)) :
    ∃ a : A, ∀ i, Ideal.Quotient.mk _ a = jets i := by
  apply Ideal.pi_quotient_surjective
  intro i j hij
  have := hM i
  have := hM j
  exact (Ideal.isCoprime_of_isMaximal (hd.ne hij)).pow

/-- Restrict homogeneous coordinates to the chart whose new coordinate is one. -/
noncomputable def restrictStandardChart (k σ : Type*) [CommSemiring k] :
    MvPolynomial (Option σ) k →ₐ[k] MvPolynomial σ k :=
  aeval (fun i : Option σ => i.elim 1 X)

private theorem restrictStandardChart_rename {k σ : Type*} [CommSemiring k] (f : MvPolynomial σ k) :
    restrictStandardChart k σ (rename some f) = f := by
  exact (aeval_rename ..).trans (aeval_X_left_apply f)

/-- Homogenize an affine polynomial in any degree at least its total degree. -/
theorem exists_homogeneous_chart_lift {k σ : Type*} [CommSemiring k]
    (f : MvPolynomial σ k) (d : ℕ) (hd : f.totalDegree ≤ d) :
    ∃ F : MvPolynomial (Option σ) k, F.IsHomogeneous d ∧ restrictStandardChart k σ F = f := by
  classical
  let term (i : ℕ) : MvPolynomial (Option σ) k :=
    rename some (homogeneousComponent i f) * X none ^ (d - i)
  refine ⟨∑ i ∈ Finset.range (f.totalDegree + 1), term i, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro i hi
    have hle : i ≤ d := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hd
    have h := (IsHomogeneous.rename_isHomogeneous (f := some)
      (homogeneousComponent_isHomogeneous i f)).mul
      ((isHomogeneous_X (R := k) (none : Option σ)).pow (d - i))
    simpa [term, Nat.add_sub_of_le hle] using h
  · have hX : restrictStandardChart k σ (X none) = 1 := aeval_X _ _
    simp only [map_sum, term, map_mul, map_pow, restrictStandardChart_rename, hX, one_pow, mul_one]
    exact sum_homogeneousComponent f

/-- A jet of any finite order at a closed point of an affine algebra has finite
dimension over the coefficient field, including at a nonrational closed point. -/
theorem finiteDimensional_quotient_maximal_pow
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (M : Ideal A) [hM : M.IsMaximal] (e : ℕ) : FiniteDimensional k (A ⧸ M ^ e) := by
  apply (Module.finite_iff_krullDimLE_zero k _).mpr
  apply Ring.KrullDimLE.mk₀
  intro Q hQ
  let q := Q.comap (Ideal.Quotient.mk (M ^ e))
  have hq : q.IsPrime := hQ.comap _
  have hle : M ^ e ≤ q := by simpa [q] using Q.ker_le_comap (Ideal.Quotient.mk (M ^ e))
  have hMq : M ≤ q := fun x hx => hq.mem_of_pow_mem e (hle (Ideal.pow_mem_pow hx e))
  have heq : M = q := hM.eq_of_le hq.ne_top hMq
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) Q
  change q.IsMaximal
  rwa [← heq]

/-- A single degree bound works for all jets at the given points. We lift a
basis of the space of jets once, then homogenize the lifts in the chosen degree. -/
theorem exists_prescribed_homogeneous_jets {k A σ ι : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [Finite ι]
    (π : MvPolynomial σ k →ₐ[k] A) (hπ : Function.Surjective π)
    (M : ι → Ideal A) (hM : ∀ i, (M i).IsMaximal) (hd : Function.Injective M)
    (e : ι → ℕ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ jets : ∀ i, A ⧸ (M i) ^ (e i),
      ∃ F : MvPolynomial (Option σ) k, F.IsHomogeneous d ∧
        ∀ i, Ideal.Quotient.mk _ (π (restrictStandardChart k σ F)) = jets i := by
  classical
  let J := ∀ i, A ⧸ (M i) ^ (e i)
  let : ∀ i, FiniteDimensional k (A ⧸ (M i) ^ (e i)) := fun i =>
    finiteDimensional_quotient_maximal_pow k A (M i) (e i)
  let b := Module.finBasis k J
  let q : MvPolynomial σ k →ₗ[k] J := (LinearMap.pi fun i =>
    (Ideal.Quotient.mkₐ k ((M i) ^ (e i))).toLinearMap).comp π.toLinearMap
  have hq : Function.Surjective q := by
    intro j
    obtain ⟨a, ha⟩ := exists_prescribed_affine_jets M hM hd e j
    obtain ⟨f, hf⟩ := hπ a
    refine ⟨f, funext fun i => ?_⟩
    change Ideal.Quotient.mk _ (π f) = _
    exact hf ▸ ha i
  choose f hf using fun i => hq (b i)
  refine ⟨Finset.univ.sup (fun i => (f i).totalDegree), ?_⟩
  intro d h jets
  choose F hF hchart using fun i => exists_homogeneous_chart_lift (f i) d
    ((Finset.le_sup (f := fun i => (f i).totalDegree) (Finset.mem_univ i)).trans h)
  refine ⟨∑ i, b.repr jets i • F i, ?_, ?_⟩
  · exact (homogeneousSubmodule (Option σ) k d).sum_mem fun i _ =>
      (homogeneousSubmodule (Option σ) k d).smul_mem _ (hF i)
  · suffices hj : q (restrictStandardChart k σ (∑ i, b.repr jets i • F i)) = jets by
      exact congrFun hj
    simpa only [map_sum, map_smul, hchart, hf] using b.sum_repr jets

/-- The linear map from degree-`d` projective sections to the marked affine jets. -/
noncomputable def homogeneousJetMap {k A σ ι : Type*} [Field k] [CommRing A] [Algebra k A]
    (π : MvPolynomial σ k →ₐ[k] A) (M : ι → Ideal A) (e : ι → ℕ) (d : ℕ) :
    homogeneousSubmodule (Option σ) k d →ₗ[k] (∀ i, A ⧸ M i ^ e i) :=
  (LinearMap.pi fun i => (Ideal.Quotient.mkₐ k (M i ^ e i)).toLinearMap).comp
    (π.toLinearMap.comp ((restrictStandardChart k σ).toLinearMap.comp
    (homogeneousSubmodule (Option σ) k d).subtype))

theorem exists_homogeneousJetMap_surjective {k A σ ι : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [Finite ι]
    (π : MvPolynomial σ k →ₐ[k] A) (hπ : Function.Surjective π)
    (M : ι → Ideal A) (hM : ∀ i, (M i).IsMaximal) (hd : Function.Injective M) (e : ι → ℕ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, Function.Surjective (homogeneousJetMap π M e d) := by
  obtain ⟨d₀, h⟩ := exists_prescribed_homogeneous_jets π hπ M hM hd e
  refine ⟨d₀, fun d hd' jets => ?_⟩
  obtain ⟨F, hF, hjet⟩ := h d hd' jets
  exact ⟨⟨F, hF⟩, funext hjet⟩

/-- For any section with the prescribed jets, its whole fiber is parametrized
uniquely by a translate of a vector space in finitely many affine coordinates. -/
theorem exists_jet_fiber_coordinates {k A σ ι : Type*} [Field k] [CommRing A] [Algebra k A]
    [Finite σ] (π : MvPolynomial σ k →ₐ[k] A) (M : ι → Ideal A) (e : ι → ℕ) (d : ℕ)
    (F : homogeneousSubmodule (Option σ) k d) :
    ∃ (n : ℕ) (L : (Fin n → k) →ₗ[k] homogeneousSubmodule (Option σ) k d),
      Function.Injective L ∧ ∀ G, homogeneousJetMap π M e d G = homogeneousJetMap π M e d F ↔
        ∃ t, G = F + L t := by
  let E := homogeneousJetMap π M e d
  let : FiniteDimensional k (homogeneousSubmodule (Option σ) k d) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Option σ) k d)
  let : AddCommGroup (LinearMap.ker E) := inferInstance
  let : Module.Free k (LinearMap.ker E) := Module.Free.of_divisionRing k (LinearMap.ker E)
  let b := (Module.finBasis k (LinearMap.ker E)).equivFun.symm
  let L := (LinearMap.ker E).subtype.comp b.toLinearMap
  refine ⟨_, L, Subtype.val_injective.comp b.injective, fun G => ⟨?_, ?_⟩⟩
  · intro hG
    have h : G - F ∈ LinearMap.ker E := by
      change E (G - F) = 0
      rw [map_sub, sub_eq_zero]
      exact hG
    refine ⟨b.symm ⟨G - F, h⟩, ?_⟩
    dsimp [L]
    rw [b.apply_symm_apply]
    change G = F + (G - F)
    rw [add_comm F, sub_add_cancel]
  · rintro ⟨t, rfl⟩
    change E (F + L t) = E F
    rw [map_add, show E (L t) = 0 from (b t).property, add_zero]

/-- Any derivation with coefficients at a marked point depends only on the
first jet of a function. This compares the actual differentials at the point. -/
theorem derivation_eq_of_same_first_jet {k A V : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [AddCommGroup V] [Module k V] [Module A V]
    (δ : Derivation k A V) (M : Ideal A) (hM : ∀ a ∈ M, ∀ v : V, a • v = 0)
    {f g : A} (h : Ideal.Quotient.mk (M ^ 2) f = Ideal.Quotient.mk _ g) : δ f = δ g := by
  have hm := Ideal.Quotient.eq.mp h
  rw [pow_two] at hm
  have hzero : δ (f - g) = 0 := by
    refine Submodule.mul_induction_on (C := fun x => δ x = 0) hm ?_ ?_
    · intro a ha b hb
      rw [δ.leibniz, hM a ha, hM b hb, add_zero]
    · intro a b ha hb
      rw [map_add, ha, hb, add_zero]
  exact sub_eq_zero.mp ((map_sub δ f g).symm.trans hzero)

/-- Distinct rational marked points have distinct maximal ideals, so the
uniform degree bound applies directly to their evaluation maps. -/
theorem exists_prescribed_rational_point_jets {k A σ ι : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [Finite ι]
    (π : MvPolynomial σ k →ₐ[k] A) (hπ : Function.Surjective π)
    (x : ι → A →ₐ[k] k) (hx : Function.Injective x) (e : ι → ℕ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ jets : ∀ i, A ⧸ (RingHom.ker (x i).toRingHom) ^ (e i),
      ∃ F : MvPolynomial (Option σ) k, F.IsHomogeneous d ∧
        ∀ i, Ideal.Quotient.mk _ (π (restrictStandardChart k σ F)) = jets i := by
  apply exists_prescribed_homogeneous_jets π hπ
  · intro i
    exact RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k A c, (x i).commutes c⟩
  · intro i j hij
    change RingHom.ker (x i).toRingHom = RingHom.ker (x j).toRingHom at hij
    apply hx
    ext a
    have ha : a - algebraMap k A (x i a) ∈ RingHom.ker (x i).toRingHom := by
      change x i (a - _) = 0
      simp
    rw [hij] at ha
    change x j (a - _) = 0 at ha
    symm
    apply sub_eq_zero.mp
    simpa using ha

/-- A linear polynomial separates two distinct rational points of an affine chart. -/
private theorem exists_affine_linear_separator {k A σ : Type*} [Field k] [CommRing A]
    [Algebra k A] (π : MvPolynomial σ k →ₐ[k] A) (hπ : Function.Surjective π)
    {x y : A →ₐ[k] k} (hxy : x ≠ y) :
    ∃ f : MvPolynomial σ k, f.totalDegree ≤ 1 ∧ x (π f) = 0 ∧ y (π f) = 1 := by
  obtain ⟨s, hs⟩ : ∃ s : σ, x (π (X s)) ≠ y (π (X s)) := by
    by_contra! heq
    have H : x.comp π = y.comp π := MvPolynomial.algHom_ext heq
    apply hxy
    ext a
    obtain ⟨P, rfl⟩ := hπ a
    exact DFunLike.congr_fun H P
  let t := x (π (X s))
  let u := y (π (X s))
  have hut : u - t ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  refine ⟨(u - t)⁻¹ • (X s - C t), ?_, ?_, ?_⟩
  · exact (totalDegree_smul_le ..).trans ((totalDegree_sub_C_le ..).trans (totalDegree_X s).le)
  · simp [t, map_smul]
  · simp [Algebra.smul_def, hut, t, u]

/-- At every unmarked rational point, a polynomial of uniformly bounded degree
vanishes to the prescribed orders at all marks and takes value one at that point.
The bound depends only on the multiplicities. -/
theorem exists_bounded_mark_vanishing_polynomial {k A σ ι : Type*} [Field k] [CommRing A]
    [Algebra k A] [Fintype ι] (π : MvPolynomial σ k →ₐ[k] A) (hπ : Function.Surjective π)
    (x : ι → A →ₐ[k] k) (e : ι → ℕ) (y : A →ₐ[k] k) (hy : ∀ i, x i ≠ y) :
    ∃ h : MvPolynomial σ k, h.totalDegree ≤ ∑ i, e i ∧ y (π h) = 1 ∧
      ∀ i, π h ∈ (RingHom.ker (x i).toRingHom) ^ (e i) := by
  classical
  choose l hld hx hy' using fun i => exists_affine_linear_separator π hπ (hy i)
  refine ⟨∏ i, (l i) ^ (e i), ?_, ?_, ?_⟩
  · apply (totalDegree_finsetProd ..).trans
    apply Finset.sum_le_sum
    intro i _
    exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left (e i) (hld i)).trans_eq (Nat.mul_one _))
  · simp [map_prod, hy']
  · intro i
    simp only [map_prod, map_pow]
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      (Ideal.pow_mem_pow (hx i : π (l i) ∈ RingHom.ker (x i).toRingHom) (e i))

/-- Homogeneous sections with vanishing marked jets recover the affine
coordinates around each unmarked rational point. The degree bound is uniform
in the point. Over the principal open where the first section is invertible,
the restrictions of the remaining sections are its products with the coordinates. -/
theorem exists_coordinate_sections_away_from_marks {k A σ ι : Type*} [Field k] [CommRing A]
    [Algebra k A] [Fintype ι] (π : MvPolynomial σ k →ₐ[k] A) (hπ : Function.Surjective π)
    (x : ι → A →ₐ[k] k) (e : ι → ℕ) (y : A →ₐ[k] k) (hy : ∀ i, x i ≠ y)
    (d : ℕ) (hd : (∑ i, e i) + 1 ≤ d) :
    ∃ (H : MvPolynomial (Option σ) k) (G : σ → MvPolynomial (Option σ) k),
      H.IsHomogeneous d ∧ (∀ s, (G s).IsHomogeneous d) ∧
      y (π (restrictStandardChart k σ H)) = 1 ∧
      (∀ i, π (restrictStandardChart k σ H) ∈ (RingHom.ker (x i).toRingHom) ^ e i) ∧
      (∀ i s, π (restrictStandardChart k σ (G s)) ∈ (RingHom.ker (x i).toRingHom) ^ e i) ∧
      ∀ s, restrictStandardChart k σ (G s) = X s * restrictStandardChart k σ H := by
  obtain ⟨h, hdegree, hyh, hmarks⟩ := exists_bounded_mark_vanishing_polynomial π hπ x e y hy
  obtain ⟨H, hH, hchart⟩ := exists_homogeneous_chart_lift h d (by omega)
  have hs (s : σ) : (X s * h).totalDegree ≤ d := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X]; omega
  choose G hG hchartG using fun s => exists_homogeneous_chart_lift (X s * h) d (hs s)
  refine ⟨H, G, hH, hG, hchart ▸ hyh, hchart ▸ hmarks, ?_, ?_⟩
  · intro i s
    rw [hchartG, map_mul]
    exact Ideal.mul_mem_left _ _ (hmarks i)
  · intro s
    rw [hchart, hchartG]

end HereditaryAtomicity.AffinePerfection

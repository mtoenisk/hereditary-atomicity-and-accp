import HereditaryAtomicity.AffinePerfection.BertiniSpread
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Absolute irreducibility under specialization

For a finite family of hypersurfaces over a parameter domain, geometric generic
irreducibility persists on a nonempty principal open. The proof writes candidate
factors with finitely many coefficient variables of bounded degree, imposes their
product equation and two nonvanishing coefficients, and excludes each such chart
by specialization. On a finite-type parameter chart over an algebraically closed
field the hypersurfaces have a simultaneous absolutely irreducible rational fibre.
-/

namespace HereditaryAtomicity.AffinePerfection

open MvPolynomial

private noncomputable def formWithCoefficients {σ ι R : Type*} [Fintype ι] [CommSemiring R]
    (m : ι → σ →₀ ℕ) (c : ι → R) : MvPolynomial σ R :=
  ∑ i, monomial (m i) (c i)

private theorem map_formWithCoefficients {σ ι R S : Type*} [Fintype ι]
    [CommSemiring R] [CommSemiring S] (φ : R →+* S) (m : ι → σ →₀ ℕ) (c : ι → R) :
    map φ (formWithCoefficients m c) = formWithCoefficients m (fun i ↦ φ (c i)) := by
  simp [formWithCoefficients, map_monomial]

private theorem map_factorDifference {A E σ ι κ V : Type*} [CommRing A] [Field E]
    [Fintype ι] [Fintype κ] (φ : A →+* E) (x : V → E) (f : MvPolynomial σ A)
    (m : ι → σ →₀ ℕ) (n : κ → σ →₀ ℕ) (u : ι → V) (v : κ → V) :
    map (eval₂Hom φ x) (map C f - formWithCoefficients m (fun i ↦ X (u i)) *
        formWithCoefficients n (fun j ↦ X (v j))) = map φ f -
        formWithCoefficients m (x ∘ u) * formWithCoefficients n (x ∘ v) := by
  have hc : (eval₂Hom φ x).comp (C : A →+* MvPolynomial V A) = φ := by ext a; simp
  simp [map_map, hc, map_formWithCoefficients, Function.comp_def]

private theorem coeff_formWithCoefficients_subtype {σ R : Type*} [CommSemiring R]
    (s : Finset (σ →₀ ℕ)) (c : s → R) (i : s) :
    (formWithCoefficients Subtype.val c).coeff (i : σ →₀ ℕ) = c i := by
  classical
  simp [formWithCoefficients, coeff_monomial]

private theorem formWithCoefficients_eq_of_support_subset {σ R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) (s : Finset (σ →₀ ℕ)) (h : f.support ⊆ s) :
    formWithCoefficients Subtype.val (fun i : s ↦ f.coeff i) = f := by
  classical
  ext d
  by_cases hd : d ∈ s
  · exact coeff_formWithCoefficients_subtype s _ ⟨d, hd⟩
  · have hf : f.coeff d = 0 := by simpa using (mt (fun h' ↦ h h') hd)
    rw [hf]
    simp only [formWithCoefficients, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by rintro rfl; exact hd i.prop)

private theorem coeff_eq_zero_of_unit {σ E : Type*} [Field E] {f : MvPolynomial σ E}
    (hf : IsUnit f) {d : σ →₀ ℕ} (hd : d ≠ 0) : f.coeff d = 0 := by
  have h1 : f ∣ C (1 : E) := hf.dvd
  obtain ⟨c, _, rfl⟩ := (dvd_C_iff_exists one_ne_zero).mp h1
  exact coeff_C_of_ne_zero hd _

private theorem exists_coeff_of_nonzero_nonunit {σ E : Type*} [Field E] {f : MvPolynomial σ E}
    (hf : f ≠ 0) (hfu : ¬ IsUnit f) : ∃ d : σ →₀ ℕ, d ≠ 0 ∧ f.coeff d ≠ 0 := by
  by_contra! h
  have he : f = C (f.coeff 0) := by
    ext d
    by_cases hd : d = 0
    · simp [hd]
    · rw [h d hd, coeff_C_of_ne_zero hd]
  have hc : f.coeff 0 ≠ 0 := by intro hz; exact hf (by simpa [hz] using he)
  exact hfu (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)

variable {A F Ω : Type*} [CommRing A] [Field F] [Algebra A F]
  [frac : IsFractionRing A F] [Field Ω] [closed : IsAlgClosed Ω] [Algebra F Ω] [Algebra A Ω]
  [tower : IsScalarTower A F Ω]

include frac closed tower in
/-- A finite chart of possible factorizations can be excluded on a single principal
open. The two marked coefficients specify which coefficients of the factors must be nonzero. -/
private theorem exists_principalOpen_without_factor_chart {σ ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : MvPolynomial σ A) (m : ι → σ →₀ ℕ) (n : κ → σ →₀ ℕ) (i : ι) (j : κ)
    (h : ∀ (c : ι → Ω) (d : κ → Ω), c i ≠ 0 → d j ≠ 0 →
        map (algebraMap A Ω) f ≠ formWithCoefficients m c * formWithCoefficients n d) :
    ∃ a : A, a ≠ 0 ∧ ∀ {E : Type*} [Field E] (φ : A →+* E), φ a ≠ 0 →
      ∀ (c : ι → E) (d : κ → E), c i ≠ 0 → d j ≠ 0 →
        map φ f ≠ formWithCoefficients m c * formWithCoefficients n d := by
  classical
  let V := (ι ⊕ κ) ⊕ Unit
  let W := MvPolynomial V A
  let u (i : ι) : V := Sum.inl (.inl i)
  let v (j : κ) : V := Sum.inl (.inr j)
  let t : V := Sum.inr ()
  let g : MvPolynomial σ W := map C f -
    formWithCoefficients m (fun i ↦ X (u i)) * formWithCoefficients n (fun j ↦ X (v j))
  let q : W := X (u i) * X (v j) * X t - 1
  let P : Set W := insert q (Set.range (fun w ↦ g.coeff w))
  have hgen (x : V → Ω) : ∃ p ∈ P, aeval x p ≠ 0 := by
    by_contra! hx
    let ψ := eval₂Hom (algebraMap A Ω) x
    have hq : ψ q = 0 := hx q (Set.mem_insert q _)
    have hprod : x (u i) * x (v j) * x t = 1 := by
      simpa only [ψ, q, map_sub, map_mul, eval₂Hom_X', map_one, sub_eq_zero] using hq
    have hu : x (u i) ≠ 0 := by intro e; simp [e] at hprod
    have hv : x (v j) ≠ 0 := by intro e; simp [e] at hprod
    apply h (x ∘ u) (x ∘ v) hu hv
    apply sub_eq_zero.mp
    rw [← map_factorDifference (algebraMap A Ω) x f m n u v]
    change map ψ g = 0
    ext w
    rw [coeff_map]
    exact hx _ (Set.mem_insert_of_mem _ (Set.mem_range_self w))
  obtain ⟨a, ha, hall⟩ := exists_principalOpen_of_no_generic_solution (F := F) P hgen
  refine ⟨a, ha, fun {E} _ φ hφ c d hc hd he ↦ ?_⟩
  let x : V → E := Sum.elim (Sum.elim c d) (fun _ ↦ (c i * d j)⁻¹)
  obtain ⟨p, hp, hpne⟩ := hall φ hφ x
  apply hpne
  rcases hp with rfl | ⟨w, rfl⟩
  · simp only [q, map_sub, map_mul, eval₂Hom_X', map_one]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (mul_ne_zero hc hd))
  · have hzero : map (eval₂Hom φ x) g = 0 := by
      rw [show map (eval₂Hom φ x) g = _ from map_factorDifference φ x f m n u v]
      exact sub_eq_zero.mpr he
    rw [← coeff_map, hzero]
    rfl

include frac closed tower in
/-- Absolute irreducibility of an affine hypersurface spreads from the geometric
generic fibre to a principal open of the parameter scheme. The specializations
include arbitrary extension fields of every residue field on that open. -/
theorem exists_principalOpen_irreducible_hypersurface [IsDomain A]
    {σ : Type*} [Finite σ] (f : MvPolynomial σ A)
    (hf : Irreducible (map (algebraMap A Ω) f)) :
    ∃ a : A, a ≠ 0 ∧ ∀ {E : Type*} [Field E] (φ : A →+* E), φ a ≠ 0 →
      Irreducible (map φ f) := by
  classical
  obtain ⟨w, hw, hfw⟩ := exists_coeff_of_nonzero_nonunit hf.ne_zero hf.not_isUnit
  rw [coeff_map] at hfw
  have hc : f.coeff w ≠ 0 := fun e ↦ hfw (e ▸ map_zero _)
  let s := (Finsupp.finite_of_degree_le (σ := σ) f.totalDegree).toFinset
  let I := {i : s // (i.1 : σ →₀ ℕ) ≠ 0}
  let m (i : s) : σ →₀ ℕ := i.1
  have hgen (p : I × I) (c d : s → Ω) (hc : c p.1.1 ≠ 0) (hd : d p.2.1 ≠ 0) :
      map (algebraMap A Ω) f ≠ formWithCoefficients m c * formWithCoefficients m d := by
    intro he
    rcases hf.isUnit_or_isUnit he with h | h
    · exact hc ((coeff_formWithCoefficients_subtype s c p.1.1).symm.trans
        (coeff_eq_zero_of_unit h p.1.2))
    · exact hd ((coeff_formWithCoefficients_subtype s d p.2.1).symm.trans
        (coeff_eq_zero_of_unit h p.2.2))
  choose a ha hspecial using
    fun p : I × I ↦ exists_principalOpen_without_factor_chart (F := F) f m m p.1.1 p.2.1 (hgen p)
  refine ⟨f.coeff w * ∏ p, a p, mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha i), ?_⟩
  intro E _ φ hφ
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hφ
  have hcoeff : (map φ f).coeff w ≠ 0 := by simpa only [coeff_map] using hφ.1
  have hne : map φ f ≠ 0 := fun h ↦ hcoeff (by simp [h])
  refine ⟨fun h ↦ hcoeff (coeff_eq_zero_of_unit h hw), fun {b c} hbc ↦ ?_⟩
  by_contra! hnu
  have hz : b ≠ 0 ∧ c ≠ 0 := mul_ne_zero_iff.mp (hbc ▸ hne)
  obtain ⟨i, hi, hbi⟩ := exists_coeff_of_nonzero_nonunit hz.1 hnu.1
  obtain ⟨j, hj, hcj⟩ := exists_coeff_of_nonzero_nonunit hz.2 hnu.2
  have hbd (g : MvPolynomial σ E) (hg : g ∣ map φ f) : g.support ⊆ s := by
    intro d hd
    simp only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact (le_totalDegree hd).trans ((totalDegree_le_of_dvd_of_isDomain hg hne).trans
      (Finset.sup_mono (support_map_subset φ f)))
  have hb := hbd b (hbc ▸ dvd_mul_right b c)
  have hd := hbd c (hbc ▸ dvd_mul_left c b)
  let p : I × I := (⟨⟨i, hb (mem_support_iff.mpr hbi)⟩, hi⟩,
    ⟨⟨j, hd (mem_support_iff.mpr hcj)⟩, hj⟩)
  apply hspecial p φ (hφ.2 p (Finset.mem_univ p)) (fun k ↦ b.coeff k.1)
    (fun k ↦ c.coeff k.1) hbi hcj
  simpa only [m, formWithCoefficients_eq_of_support_subset _ s hb,
    formWithCoefficients_eq_of_support_subset _ s hd] using hbc

include frac closed tower in
/-- Finitely many generically absolutely irreducible hypersurfaces remain absolutely
irreducible at one rational parameter over the original algebraically closed field. -/
theorem exists_rationalPoint_simultaneous_irreducible_hypersurfaces [IsDomain A]
    {k : Type*} [Field k] [IsAlgClosed k] [Algebra k A] [Algebra.FiniteType k A]
    {ι : Type*} [Fintype ι] {σ : ι → Type*} [∀ i, Finite (σ i)]
    (f : (i : ι) → MvPolynomial (σ i) A) (hf : ∀ i, Irreducible (map (algebraMap A Ω) (f i))) :
    ∃ x : A →ₐ[k] k, ∀ i, ∀ {E : Type*} [Field E] (ψ : k →+* E),
      Irreducible (map (ψ.comp x.toRingHom) (f i)) := by
  classical
  choose a ha hspecial using fun i ↦
    exists_principalOpen_irreducible_hypersurface (F := F) (f i) (hf i)
  obtain ⟨x, hx⟩ := exists_rationalPoint_finite_principalOpen (k := k) Finset.univ a
    (fun i _ ↦ ha i)
  refine ⟨x, fun i {E} _ ψ ↦ hspecial i (ψ.comp x.toRingHom) ?_⟩
  exact (map_ne_zero ψ).mpr (hx i (Finset.mem_univ i))

end HereditaryAtomicity.AffinePerfection

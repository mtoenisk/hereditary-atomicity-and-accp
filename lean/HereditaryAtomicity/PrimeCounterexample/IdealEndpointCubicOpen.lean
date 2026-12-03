import HereditaryAtomicity.PrimeCounterexample.IdealEndpointIncidenceOpen
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDerivative
import HereditaryAtomicity.PrimeCounterexample.MixedIncidenceCharts

/-! # A common open of smooth cubics on the nonzero-ratio locus

The constant term of the eliminant is an arbitrary old function. The two
derivatives are taken in the old tangent direction and the polynomial
variable. A finite cover by smooth old charts and tangent directions gives
one parameter polynomial for all old primes of height at most one.
-/

noncomputable section

universe v
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointCubicOpen

open Polynomial MixedIncidence MixedOrdinary
open scoped Polynomial
attribute [local instance] RingHom.ker_isPrime

variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] [Fintype ι]

/-- The weighted monogenic equation with the chosen four cubic coefficients. -/
def equation (Z W : A) (m n : ℕ) (h : ι → A) (slot : ι → ℕ) (c : Fin 4 → k) : A[X] :=
  X^(m+n) + X^m*(taggedTail h slot (c 0) (c 1) (c 2) (c 3) - C W) + C Z

/-- At a geometric point, some ambient derivation is transverse to the equation. -/
def Transverse {K : Type v} [Field K] (G : A[X]) (α : A →+* K) (y : K) : Prop :=
  ∃ d : Derivation k A[X] A[X], (d G).eval₂ α y ≠ 0

/-- One detected generator and its old tangent direction exclude singular
nonzero roots above old primes of height at most one. -/
theorem exists_open_on_direction [Algebra.FiniteType k A] (Z W : A) (m n : ℕ) (hm : 0 < m)
    (h : ι → A) (slot : ι → ℕ) (hs : Function.Injective slot)
    (j : ι) (hj : 0 < slot j) (D : Derivation k A A) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      ∀ {K : Type v} [Field K] (α : A →+* K) (y : K), (RingHom.ker α).height ≤ 1 →
        α (D (h j)) ≠ 0 → y ≠ 0 → (equation Z W m n h slot c).eval₂ α y = 0 →
          Transverse (k := k) (equation Z W m n h slot c) α y := by
  let H := IdealEndpointDerivative.horizontal Z W m h slot D
  let T : A[X] := X^5 + X^6 + ∑ i, C (h i)*X^slot i
  obtain ⟨a, ha, ho⟩ := IdealEndpointIncidence.exists_projected_incidence_open_at_coeff
    (k := k) Z W T H m n (m + slot j) hm
  refine ⟨a, ha, ?_⟩
  intro c hc K _ α y hdim hd hy hroot
  let G := equation Z W m n h slot c
  let δ : Derivation k A[X] A[X] := IdealEndpointDerivative.vertical (k := k)
  by_cases hδ : (δ G).eval₂ α y ≠ 0
  · exact ⟨δ, hδ⟩
  let d := IdealEndpointDerivative.coefficientDerivation D
  refine ⟨d, ?_⟩
  intro hzero
  have hH : (H.map α).eval y = 0 := by
    rw [Polynomial.eval_map]
    have heq : d G = H := IdealEndpointDerivative.coefficientDerivation_tagged
      Z W m n h slot (c 0) (c 1) (c 2) (c 3) D
    exact (congrArg (fun P : A[X] => P.eval₂ α y) heq.symm).trans hzero
  have hcoeff : α (H.coeff (m+slot j)) ≠ 0 := by
    rwa [IdealEndpointDerivative.coeff_horizontal Z W m h slot D hs j hj]
  let γ := α.comp (algebraMap k A)
  have hmap : G.map α = X^(m+n) + X^m * (T.map α +
      cubic (γ (c 0)) (γ (c 1)) (γ (c 2)) (γ (c 3)) - C (α W)) + C (α Z) := by
    change ((X^(m+n) + X^m * ((T + (cubic (c 0) (c 1) (c 2) (c 3)).map
      (algebraMap k A)) - C W) + C Z) : A[X]).map α = _
    simp [cubic, γ]
  have h₀ : (G.map α).eval y = 0 := by rwa [Polynomial.eval_map]
  have h₁ : (G.map α).derivative.eval y = 0 := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    exact not_not.mp hδ
  rw [hmap] at h₀ h₁
  have bad := ho c hc α y hcoeff hy hH h₀ h₁
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (bad.trans hdim)

/-- Intersect the direction opens covering a smooth affine old chart. -/
theorem exists_open_on_chart [Algebra.FiniteType k A] (Z W : A) (m n : ℕ) (hm : 0 < m)
    (h : ι → A) (slot : ι → ℕ) (hs : Function.Injective slot) (hp : ∀ j, 0 < slot j)
    (hdet : ∀ p : PrimeSpectrum A, p.asIdeal.height ≤ 1 →
      ∃ (D : Derivation k A A) (j : ι), D (h j) ∉ p.asIdeal) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      ∀ {K : Type v} [Field K] (α : A →+* K) (y : K), (RingHom.ker α).height ≤ 1 →
        y ≠ 0 → (equation Z W m n h slot c).eval₂ α y = 0 →
          Transverse (k := k) (equation Z W m n h slot c) α y := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let S := {p : PrimeSpectrum A | p.asIdeal.height ≤ 1}
  let U (i : Derivation k A A × ι) := PrimeSpectrum.basicOpen (i.1 (h i.2))
  have hcov : S ⊆ ⋃ i, (U i : Set (PrimeSpectrum A)) := by
    intro p hp'
    obtain ⟨D,j,hD⟩ := hdet p hp'
    exact Set.mem_iUnion.mpr ⟨(D,j),hD⟩
  obtain ⟨L,hL⟩ := (TopologicalSpace.NoetherianSpace.isCompact S).elim_finite_subcover
    (fun i => (U i : Set (PrimeSpectrum A))) (fun i => (U i).isOpen) hcov
  let Good (i : ↥L) (c : Fin 4 → k) :=
    ∀ {K : Type v} [Field K] (α : A →+* K) (y : K), (RingHom.ker α).height ≤ 1 →
      α (i.val.1 (h i.val.2)) ≠ 0 → y ≠ 0 → (equation Z W m n h slot c).eval₂ α y = 0 →
        Transverse (k := k) (equation Z W m n h slot c) α y
  obtain ⟨a,ha,ho⟩ := exists_common_cubic_open Good (fun i =>
    exists_open_on_direction Z W m n hm h slot hs i.val.2 (hp i.val.2) i.val.1)
  refine ⟨a,ha,?_⟩
  intro c hc K _ α y hdim hy hr
  let p : PrimeSpectrum A := ⟨RingHom.ker α,inferInstance⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hL (show p ∈ S from hdim))
  obtain ⟨hi',hD⟩ := Set.mem_iUnion.mp hi
  exact ho c hc ⟨i,hi'⟩ α y hdim hD hy hr

/-- A smooth old principal neighborhood carrying a transverse derivative at the
given point of the weighted hypersurface. -/
def OnCoefficientOpen {K : Type v} [Field K] (G : A[X]) (α : A →+* K) (y : K) : Prop :=
  ∃ (t : A) (ht : IsUnit (α t)), Algebra.Smooth k (Localization.Away t) ∧
    Transverse (k := k) (G.map (algebraMap A (Localization.Away t)))
      (IsLocalization.Away.lift (S := Localization.Away t) t ht) y

/-- A single principal open of the four-dimensional coefficient space works
at all nonzero roots over the height-at-most-one locus of the old stage. -/
theorem exists_cubic_open [IsDomain A] [Algebra.FinitePresentation k A]
    (hinf : ¬ Module.Finite k A)
    (hold : ∀ p : PrimeSpectrum A, p.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k p.asIdeal)
    (Z W : A) (m n : ℕ) (hm : 0 < m)
    (h : ι → A) (hgen : Algebra.adjoin k (Set.range h) = ⊤)
    (slot : ι → ℕ) (hs : Function.Injective slot) (hp : ∀ j, 0 < slot j) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      ∀ {K : Type v} [Field K] (α : A →+* K) (y : K), (RingHom.ker α).height ≤ 1 →
        y ≠ 0 → (equation Z W m n h slot c).eval₂ α y = 0 →
          OnCoefficientOpen (k := k) (equation Z W m n h slot c) α y := by
  classical
  obtain ⟨L,hsm,hcover⟩ := exists_finite_smooth_charts hold
  let L' := L.filter (· ≠ 0)
  let Good (i : ↥L') (c : Fin 4 → k) :=
    ∀ {K : Type v} [Field K] (α : A →+* K) (y : K), (RingHom.ker α).height ≤ 1 →
      α i.val ≠ 0 → y ≠ 0 → (equation Z W m n h slot c).eval₂ α y = 0 →
        OnCoefficientOpen (k := k) (equation Z W m n h slot c) α y
  have hgood (i : ↥L') : ∃ a : Parameters k, a ≠ 0 ∧ ∀ c, MvPolynomial.eval c a ≠ 0 → Good i c := by
    let t := i.val
    let B := Localization.Away t
    let f := IsScalarTower.toAlgHom k A B
    have ht := (Finset.mem_filter.mp i.property).2
    have hB : Algebra.Smooth k B := hsm t (Finset.mem_filter.mp i.property).1
    have hdet (p : PrimeSpectrum B) (_ : p.asIdeal.height ≤ 1) :=
      exists_detected_old_tag_on_away t ht hinf h hgen p
    obtain ⟨a,ha,ho⟩ := exists_open_on_chart (f Z) (f W) m n hm (f ∘ h) slot hs hp hdet
    refine ⟨a,ha,?_⟩
    intro c hc K _ α y hdim hα hy hr
    let htα := isUnit_iff_ne_zero.mpr hα
    let β := IsLocalization.Away.lift (S := B) t htα
    have hβ : β.comp (algebraMap A B) = α := IsLocalization.Away.lift_comp t _
    let p : PrimeSpectrum B := ⟨RingHom.ker β,inferInstance⟩
    have hker : p.asIdeal.under A = RingHom.ker α := by rw [← hβ]; rfl
    have hle := height_le_height_under_of_quasiFinite (A := A) p
    rw [hker] at hle
    have hg : (equation Z W m n h slot c).map (algebraMap A B) =
        equation (f Z) (f W) m n (f ∘ h) slot c := by
      change (equation Z W m n h slot c).map f.toRingHom = _
      simp [equation, taggedTail, cubic, Polynomial.map_sum]
    refine ⟨t,htα,hB,?_⟩
    rw [hg]
    apply ho c hc β y (hle.trans hdim) hy
    rw [← hg, Polynomial.eval₂_map, hβ]
    exact hr
  obtain ⟨a,ha,ho⟩ := exists_common_cubic_open Good hgood
  refine ⟨a,ha,?_⟩
  intro c hc K _ α y hdim hy hr
  let p : PrimeSpectrum A := ⟨RingHom.ker α,inferInstance⟩
  obtain ⟨t,ht,hp'⟩ := hcover p hdim
  have ht' : t ≠ 0 := fun he => hp' (he ▸ p.asIdeal.zero_mem)
  exact ho c hc ⟨t,Finset.mem_filter.mpr ⟨ht,ht'⟩⟩ α y hdim hp' hy hr

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointCubicOpen

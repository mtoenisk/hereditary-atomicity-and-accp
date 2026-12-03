import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreRank
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSurvival
import HereditaryAtomicity.PrimeCounterexample.MixedOrdinary

/-! # Lifting geometric points at the ideal endpoint

Full fibre rank identifies the coordinate algebra with the ordinary model
after absorbing the leading unit. Thus evaluations on the two axes give
actual points even when the two axes meet or the special fibre is nonreduced.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open Polynomial
open scoped TensorProduct

open OrdinaryPresentation in
/-- Over an algebraically closed field the rank and the weighted chart
relations guarantee that both axis evaluations lift. This also handles an
unprotected point with repeated roots, provided the nonzero-ratio branch
has a nonzero root. -/
theorem active_weighted_evaluations {k D : Type*} [Field k] [IsAlgClosed k]
    [CommRing D] [Algebra k D] (v w : k) (F : k[X]) {m n : ℕ} (x y : D)
    (hv : v ≠ 0) (hm : 0 < m) (hF : F.natDegree < n) (hdiff : F ≠ C w)
    (hxy : x*y = 0) (hrel : algebraMap k D v*x^m + y^n + F.aeval y = algebraMap k D w)
    (hgen : Algebra.adjoin k ({x,y} : Set D) = ⊤)
    (hdim : Module.finrank k D = m+n) :
    (∃ f : D →ₐ[k] k, f x = 0 ∧ f y ≠ 0) ∧ ∃ g : D →ₐ[k] k, g y = 0 := by
  classical
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq v hm
  have ha0 : a ≠ 0 := fun hh => hv (ha.symm.trans (by simp [hh, hm.ne']))
  let O := Ring (0 : k) w F m n
  let X := endpoint (0 : k) w F m n
  let Y := OrdinaryPresentation.ratio (0 : k) w F m n
  let t : O →ₐ[k] D := lift 0 w F m n (algebraMap k D a*x) y
    (by rw [mul_assoc, hxy, mul_zero, map_zero]) (by rwa [mul_pow, ← map_pow, ha])
  have htX : t X = algebraMap k D a*x := lift_endpoint ..
  have htY : t Y = y := lift_ratio ..
  have hsurj : Function.Surjective t := by
    have h : Algebra.adjoin k ({x,y} : Set D) ≤ t.range := by
      apply Algebra.adjoin_le
      rintro u (rfl | hu)
      · refine ⟨algebraMap k O a⁻¹ * X, ?_⟩
        change t (algebraMap k O a⁻¹ * X) = _
        rw [map_mul, t.commutes, htX, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha0, map_one, one_mul]
      · exact ⟨Y, htY.trans (Set.mem_singleton_iff.mp hu).symm⟩
    rw [hgen] at h
    exact fun z => h (Algebra.mem_top : z ∈ (⊤ : Subalgebra k D))
  let := finite (0 : k) w F hm hF
  have hspan := span_signedPowers (0 : k) w F X Y hm hF
    (mul_coordinates ..) (coordinate_equation ..) (adjoin_coordinates ..)
  have hbound := finrank_le_of_span_eq_top hspan
  simp only [Fintype.card_sum, Fintype.card_fin] at hbound
  have hle : Module.finrank k O ≤ Module.finrank k D := by
    change Module.finrank k (Ring (0:k) w F m n) ≤ _
    omega
  let : Module.Finite k D := Module.Finite.of_surjective t.toLinearMap hsurj
  let e := AlgEquiv.ofBijective t
    (OrzechProperty.bijective_of_surjective_of_finrank_le t.toLinearMap hsurj hle)
  obtain ⟨f, hf, hf'⟩ := exists_endpoint_zero_lift (k := k) (0 : k) w F hm hF
    (map_zero _) (by simpa using hdiff)
  obtain ⟨g, hg⟩ := exists_ratio_zero_lift (k := k) (0 : k) w F hm
    ((Nat.zero_le _).trans_lt hF) (map_zero _)
  have hx : e.symm x = algebraMap k O a⁻¹ * X := by
    apply e.injective
    rw [e.apply_symm_apply]
    rw [map_mul, e.commutes, show e X = algebraMap k D a*x from htX, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha0, map_one, one_mul]
  have hy : e.symm y = Y := e.symm_apply_eq.mpr htY.symm
  exact ⟨⟨f.comp e.symm, by simp [hx, X, hf], by simpa [hy, Y] using hf'⟩,
    ⟨g.comp e.symm, by simpa [hy, Y] using hg⟩⟩

variable {A B E : Type*} [CommRing A] [CommRing B] [Field E]
variable [Algebra A E] [Algebra A B] [Algebra B E] [IsScalarTower A B E]

/-- At a nonvanishing ratio, a point over the marked ideal necessarily
annihilates every divided generator of the new ideal. -/
theorem nextIdeal_le_ker_of_active {k : Type*} [Field k] [Algebra A k]
    (J : Ideal A) {y : E} (hy : y ≠ 0) (hJ : J ≤ RingHom.ker (algebraMap A k))
    (f : extension J y →ₐ[A] k) (hf : f (ratio J y) ≠ 0) :
    nextIdeal J y ≤ RingHom.ker f.toRingHom := by
  apply Ideal.span_le.mpr
  rintro z ⟨a, rfl⟩
  change f (dividedGenerator J y a) = 0
  apply (mul_eq_zero.mp ?_).resolve_left hf
  rw [← map_mul, ratio_mul_dividedGenerator J y hy, f.commutes]
  exact hJ a.property

/-- A geometric point of the chart fibre restricts to an actual point of
the global ordinary extension. It extends the original scalar specialization. -/
def liftChartPoint {k : Type*} [Field k] [Algebra B k] [Algebra A k] [IsScalarTower A B k]
    (J : Ideal A) (y : E) (f : k ⊗[B] Chart B J y →ₐ[k] k) :
    extension J y →ₐ[A] k := by
  let ι : Chart B J y →ₐ[B] k ⊗[B] Chart B J y := Algebra.TensorProduct.includeRight
  let g := (f.toRingHom.comp ι.toRingHom).comp (chartInclusion (B := B) J y)
  refine ⟨g, fun a => ?_⟩
  change f (ι (chartInclusion (B := B) J y (algebraMap A (extension J y) a))) = _
  have hc : chartInclusion (B := B) J y (algebraMap A (extension J y) a) =
      algebraMap B (Chart B J y) (algebraMap A B a) := Subtype.ext (IsScalarTower.algebraMap_apply A B E a)
  rw [hc, ι.commutes, IsScalarTower.algebraMap_apply B k (k ⊗[B] Chart B J y), f.commutes,
    Algebra.algebraMap_self_apply, ← IsScalarTower.algebraMap_apply]

theorem liftChartPoint_ratio {k : Type*} [Field k] [Algebra B k] [Algebra A k] [IsScalarTower A B k]
    (J : Ideal A) (y : E) (f : k ⊗[B] Chart B J y →ₐ[k] k) :
    liftChartPoint J y f (ratio J y) = f (1 ⊗ₜ[B] chartRatio J y) := rfl

/-- The chart gives both actual lifts: one lies on the new marked ideal
with nonzero ratio, and the other annihilates the new ratio. -/
theorem active_chart_lifts {k : Type*} [Field k] [IsAlgClosed k] [Algebra B k]
    [Algebra A k] [IsScalarTower A B k] [IsDomain B] (J : Ideal A) {y : E} {σ : B}
    (hJ : J.map (algebraMap A B) = Ideal.span {σ}) (hzero : algebraMap B k σ = 0)
    {H W : A} {F : A[X]} {m n q ℓ : ℕ} (hy : y ≠ 0) (hm : 0 < m) (heq : m = ℓ*q)
    (hp : J^ℓ = Ideal.span {H}) (hF : F.natDegree < n)
    (hdiff : F.map (algebraMap A k) ≠ C (algebraMap A k W))
    (hgen : (eliminant H W F m n q).aeval y = 0)
    (hrank : Module.finrank k (k ⊗[B] Chart B J y) = m+n) :
    (∃ f : extension J y →ₐ[A] k, nextIdeal J y ≤ RingHom.ker f.toRingHom ∧ f (ratio J y) ≠ 0) ∧
       ∃ g : extension J y →ₐ[A] k, g (ratio J y) = 0 := by
  let C := Chart B J y
  let T := k ⊗[B] C
  let x : T := 1 ⊗ₜ[B] chartEndpoint J y hJ
  let z : T := 1 ⊗ₜ[B] chartRatio J y
  obtain ⟨V, hV⟩ := exists_chart_unit J hJ hp
  obtain ⟨hxy, hrel⟩ := chart_fibre_equations k J hJ V H W F hy heq hV hgen
  have hcomp := (IsScalarTower.algebraMap_eq A B k).symm
  rw [hzero, map_zero] at hxy
  rw [hcomp] at hrel
  obtain ⟨⟨f, _, hfn⟩, g, hg⟩ := active_weighted_evaluations
    (algebraMap B k ((V : B)^q)) (algebraMap A k W) (F.map (algebraMap A k)) x z
    (((V.isUnit.pow q).map (algebraMap B k)).ne_zero) hm (natDegree_map_le.trans_lt hF)
    hdiff hxy hrel (adjoin_chart_fibre_coordinates k J y hJ) hrank
  have hle : J ≤ RingHom.ker (algebraMap A k) := by
    rw [← hcomp, ← RingHom.comap_ker, ← Ideal.map_le_iff_le_comap, hJ, Ideal.span_singleton_le_iff_mem]
    exact hzero
  have hn : liftChartPoint J y f (ratio J y) ≠ 0 := hfn
  exact ⟨⟨_, nextIdeal_le_ker_of_active J hy hle _ hn, hn⟩, ⟨liftChartPoint J y g, hg⟩⟩


/-- A nonzero interior coefficient excludes a constant polynomial over every
geometric specialization where that coefficient survives. For the tagged
ordinary equation either fixed unit coefficient can serve here. -/
theorem specialization_ne_constant_of_slot {k : Type*} [Field k] [Algebra A k] (F : A[X])
    (W : A) (j : ℕ) (hj : j ≠ 0) (hc : algebraMap A k (F.coeff j) ≠ 0) :
    F.map (algebraMap A k) ≠ C (algebraMap A k W) := by
  intro h
  apply hc
  simpa [coeff_C, hj] using congrArg (fun u : k[X] => u.coeff j) h

/-- The fixed degree-five coefficient of the actual tagged ordinary
polynomial survives at every geometric point. -/
theorem tagged_specialization_ne_constant {k Ω ι : Type*} [CommRing k] [Field Ω]
    [Algebra k A] [Fintype ι] (φ : A →+* Ω) (h : ι → A) (slot : ι → ℕ)
    (hslot : ∀ j, slot j ≠ 5) (c₀ c₁ c₂ c₃ : k) (W : A) :
    (MixedOrdinary.taggedTail h slot c₀ c₁ c₂ c₃).map φ ≠ C (φ W) := by
  let : Algebra A Ω := φ.toAlgebra
  apply specialization_ne_constant_of_slot (k := Ω) _ _ 5 (by decide)
  have hc : (MixedOrdinary.taggedTail h slot c₀ c₁ c₂ c₃).coeff 5 = 1 := by
    classical
    simp [MixedOrdinary.taggedTail, MixedOrdinary.cubic, coeff_add, coeff_X_pow,
      finsetSum_coeff, fun j => (hslot j).symm]
  rw [hc, map_one]
  exact one_ne_zero

/-- Both active lifts for an arbitrary geometric point of the global
stage. Localization at its kernel constructs a principal generator of J,
and the independent generic powers give the full fibre rank at this very
point. No separability condition is needed for these two lifts. -/
theorem active_global_lifts [IsDomain A] {k : Type*} [Field k] [IsAlgClosed k] [Algebra A k]
    (J : Ideal A) {y : E} (hJ : J ≤ RingHom.ker (algebraMap A k))
    (hinj : Function.Injective (algebraMap A E))
    {H W : A} {F : A[X]} {m n q ℓ : ℕ} (hy : y ≠ 0) (hm : 0 < m) (heq : m=ℓ*q)
    (hp : J^ℓ = Ideal.span {H}) (hH : H ≠ 0) (hF : F.natDegree < n)
    (hdiff : F.map (algebraMap A k) ≠ C (algebraMap A k W))
    (hgen : (eliminant H W F m n q).aeval y = 0)
    (hli : LinearIndependent A (fun i : Fin (m+n) => y^i.val)) :
    (∃ f : extension J y →ₐ[A] k, nextIdeal J y ≤ RingHom.ker f.toRingHom ∧ f (ratio J y) ≠ 0) ∧
       ∃ g : extension J y →ₐ[A] k, g (ratio J y) = 0 := by
  let P := RingHom.ker (algebraMap A k)
  let : P.IsPrime := RingHom.ker_isPrime _
  let B' := Localization.AtPrime P
  let d := algebraMap A E
  have hE (r : P.primeCompl) : IsUnit (d r) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff d hinj).mpr (fun hz => r.property (hz ▸ P.zero_mem)))
  let e : B' →+* E := IsLocalization.lift hE
  let : Algebra B' E := e.toAlgebra
  let : IsScalarTower A B' E := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq hE a).symm
  have hk (r : P.primeCompl) : IsUnit (algebraMap A k r) :=
    isUnit_iff_ne_zero.mpr r.property
  let f : B' →+* k := IsLocalization.lift hk
  let : Algebra B' k := f.toAlgebra
  let : IsScalarTower A B' k := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq hk a).symm
  have hH' : algebraMap A B' H ≠ 0 := by
    intro hz
    apply (map_ne_zero_iff d hinj).mpr hH
    rw [show d H = algebraMap B' E (algebraMap A B' H) from IsScalarTower.algebraMap_apply ..,
      hz, map_zero]
  have hl : 0 < ℓ := Nat.pos_of_ne_zero fun h => hm.ne' (by simp [heq, h])
  obtain ⟨σ, hσ⟩ := exists_generator_of_principal_power (B := B') J hl hp hH'
  have hz : algebraMap B' k σ = 0 := by
    change σ ∈ RingHom.ker (algebraMap B' k)
    rw [← Ideal.span_singleton_le_iff_mem, ← hσ, Ideal.map_le_iff_le_comap,
      RingHom.comap_ker, ← IsScalarTower.algebraMap_eq A B' k]
    exact hJ
  exact active_chart_lifts J hσ hz hy hm heq hp hF hdiff hgen
    (chart_fibre_finrank (B := B') k P.primeCompl J hm heq hF hy hp hH hgen hli)


/-- Ring-map formulation for the continuation and ratio-zero steps in the
point-survival theorem. Both maps restrict to the specified old point. -/
theorem active_global_maps [IsDomain A] {k : Type*} [Field k] [IsAlgClosed k]
    (φ : A →+* k) (J : Ideal A) {y : E} (hJ : J ≤ RingHom.ker φ)
    (hinj : Function.Injective (algebraMap A E))
    {H W : A} {F : A[X]} {m n q ℓ : ℕ} (hy : y ≠ 0) (hm : 0 < m) (heq : m = ℓ*q)
    (hp : J^ℓ = Ideal.span {H}) (hH : H ≠ 0) (hF : F.natDegree < n)
    (hdiff : F.map φ ≠ C (φ W)) (hgen : (eliminant H W F m n q).aeval y = 0)
    (hli : LinearIndependent A (fun i : Fin (m+n) => y^i.val)) :
    (∃ f : extension J y →+* k, f.comp (algebraMap A (extension J y)) = φ ∧
      nextIdeal J y ≤ RingHom.ker f ∧ f (ratio J y) ≠ 0) ∧
    ∃ g : extension J y →+* k, g.comp (algebraMap A (extension J y)) = φ ∧
      g (ratio J y) = 0 := by
  let : Algebra A k := φ.toAlgebra
  obtain ⟨⟨f, hf, hr⟩, g, hg⟩ := active_global_lifts (k := k) J hJ hinj hy hm heq hp hH hF hdiff hgen hli
  exact ⟨⟨f.toRingHom, RingHom.ext f.commutes, hf, hr⟩,
    ⟨g.toRingHom, RingHom.ext g.commutes, hg⟩⟩

/-- Nonmembership in the old radical ideal is equivalent to survival at
an actual lift which still annihilates the evolving ideal after this round. -/
theorem notMem_iff_active_lift [IsDomain A] {k Ω : Type*} [Field k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] [Algebra k A] [Algebra.FiniteType k A]
    (J : Ideal A) (hJ : J.IsRadical) {y : E} (hinj : Function.Injective (algebraMap A E))
    {H W : A} {F : A[X]} {m n q ℓ : ℕ} (hy : y ≠ 0) (hm : 0 < m) (heq : m=ℓ*q)
    (hp : J^ℓ = Ideal.span {H}) (hH : H ≠ 0) (hF : F.natDegree < n)
    (hdiff : ∀ φ : A →ₐ[k] Ω, J ≤ RingHom.ker φ.toRingHom → F.map φ.toRingHom ≠ C (φ W))
    (hgen : (eliminant H W F m n q).aeval y = 0)
    (hli : LinearIndependent A (fun i : Fin (m+n) => y^i.val)) (x : A) :
    x ∉ J ↔ ∃ φ : A →ₐ[k] Ω, ∃ f : extension J y →+* Ω,
      f.comp (algebraMap A (extension J y)) = φ.toRingHom ∧
      nextIdeal J y ≤ RingHom.ker f ∧ f (ratio J y) ≠ 0 ∧ φ x ≠ 0 := by
  constructor
  · intro hx
    rw [IdealEndpointSurvival.mem_iff_vanishes (k := k) (F := Ω) J hJ x] at hx
    push Not at hx
    obtain ⟨φ, hφ, hφx⟩ := hx
    obtain ⟨⟨f, hc, hf, hr⟩, _⟩ := active_global_maps φ.toRingHom J hφ hinj hy hm heq hp hH hF
      (hdiff φ hφ) hgen hli
    exact ⟨φ, f, hc, hf, hr, hφx⟩
  · rintro ⟨φ, f, hc, hf, _, hx⟩ h
    apply hx
    have hq := hf (Ideal.subset_span (show dividedGenerator J y ⟨x, h⟩ ∈
      Set.range (dividedGenerator J y) from ⟨⟨x, h⟩, rfl⟩))
    change f (dividedGenerator J y ⟨x, h⟩) = 0 at hq
    have hz := congrArg f (ratio_mul_dividedGenerator J y hy ⟨x, h⟩)
    rw [map_mul, hq, mul_zero] at hz
    exact (RingHom.congr_fun hc x).symm.trans hz.symm

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

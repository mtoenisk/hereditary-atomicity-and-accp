import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointUnion
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibre
import Mathlib.RingTheory.Localization.BaseChange

/-! # Protected fibres of the ideal-endpoint chart

On a chart trivializing the old ideal, the two affine coordinates are
`σ/y` and `y`. Tensoring with any residue field preserves their generation
and carries the generic monic eliminant to the weighted ordinary equation.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open Polynomial
open scoped TensorProduct

variable {A B E : Type*} [CommRing A] [CommRing B] [Field E]
variable [Algebra A B] [Algebra A E] [Algebra B E] [IsScalarTower A B E]

/-- The chart ring written inside the common field of the construction. -/
abbrev Chart (B : Type*) [CommRing B] [Algebra B E] (J : Ideal A) (y : E) :=
  Algebra.adjoin B (extension J y : Set E)

/-- Over a local domain every ideal with a nonzero principal multiple by
another ideal is principal. Some product of individual elements generates
the principal ideal, since the maximal ideal cannot absorb its generator. -/
theorem exists_principal_factor [IsDomain B] [IsLocalRing B] (I L : Ideal B)
    {H : B} (hH : H ≠ 0) (hIL : I * L = Ideal.span {H}) :
    ∃ σ : B, I = Ideal.span {σ} := by
  classical
  let N := IsLocalRing.maximalIdeal B
  have hex : ∃ a ∈ I, ∃ b ∈ L, a*b ∉ Ideal.span {H} * N := by
    by_contra! hh
    have hle := Ideal.mul_le.mpr hh
    have hh' : H ∈ I * L := hIL ▸ Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨v, hv, hHv⟩ := Ideal.mem_span_singleton_mul.mp (hle hh')
    have hv1 : v = 1 := mul_left_cancel₀ hH (hHv.trans (mul_one H).symm)
    exact N.ne_top_iff_one.mp (IsLocalRing.maximalIdeal.isMaximal B).ne_top (hv1 ▸ hv)
  obtain ⟨a, ha, b, hb, hn⟩ := hex
  have hmem {x : B} (hx : x ∈ I) : x*b ∈ Ideal.span {H} :=
    hIL ▸ Ideal.mul_mem_mul hx hb
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hmem ha)
  have hcu : IsUnit c := by
    by_contra hcu
    exact hn (Ideal.mem_span_singleton_mul.mpr ⟨c,
      (IsLocalRing.mem_maximalIdeal _).mpr hcu, hc.symm⟩)
  have hb0 : b ≠ 0 := fun hz => hn (by simp [hz])
  have hd : a * b ∣ H := by
    rw [hc]
    exact (associated_mul_unit_left H c hcu).dvd
  refine ⟨a, le_antisymm (fun x hx => Ideal.mem_span_singleton.mpr ?_) (by simpa only [Ideal.span_singleton_le_iff_mem] using ha)⟩
  exact (mul_dvd_mul_iff_right hb0).mp (hd.trans (Ideal.mem_span_singleton.mp (hmem hx)))

/-- Every local chart of the marked ideal admits a generator as soon as
the power identity has a nonzero generator there. -/
theorem exists_generator_of_principal_power [IsDomain B] [IsLocalRing B] (J : Ideal A)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {H : A} (hH : J^ℓ = Ideal.span {H})
    (hne : algebraMap A B H ≠ 0) : ∃ σ : B, J.map (algebraMap A B) = Ideal.span {σ} := by
  let I := J.map (algebraMap A B)
  apply exists_principal_factor I (I^(ℓ-1)) hne
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]
  change (J.map (algebraMap A B))^ℓ = _
  rw [← Ideal.map_pow, hH, Ideal.map_span, Set.image_singleton]

/-- Trivializing the marked ideal and comparing its prescribed power
produce the unit coefficient on this chart. -/
theorem exists_chart_unit [IsDomain B] (J : Ideal A) {σ : B} {H : A} {ℓ : ℕ}
    (hJ : J.map (algebraMap A B) = Ideal.span {σ}) (hH : J^ℓ = Ideal.span {H}) :
    ∃ V : Bˣ, algebraMap A B H = (V : B) * σ^ℓ := by
  have h := congrArg (Ideal.map (algebraMap A B)) hH
  rw [Ideal.map_pow, hJ, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton] at h
  obtain ⟨V, hV⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  exact ⟨V, hV.symm.trans (mul_comm _ _)⟩

def chartEndpoint (J : Ideal A) (y : E) {σ : B}
    (hJ : J.map (algebraMap A B) = Ideal.span {σ}) : Chart B J y :=
  ⟨algebraMap B E σ / y, by
    rw [show Chart B J y = _ from adjoin_chart J y hJ]
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

def chartRatio (J : Ideal A) (y : E) : Chart B J y :=
  ⟨y, Algebra.subset_adjoin (ratio J y).property⟩

theorem adjoin_chart_coordinates (J : Ideal A) (y : E) {σ : B}
    (hJ : J.map (algebraMap A B) = Ideal.span {σ}) :
    Algebra.adjoin B {chartEndpoint J y hJ, chartRatio (B := B) J y} = ⊤ := by
  let C := Chart B J y
  apply Subalgebra.map_injective (f := C.val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Set.image_insert_eq, Set.image_singleton, Algebra.map_top,
    Subalgebra.range_val]
  change Algebra.adjoin B {algebraMap B E σ / y, y} = C
  rw [Set.pair_comm]
  exact (adjoin_chart J y hJ).symm

theorem chart_coordinate_relations (J : Ideal A) {y : E} {σ : B}
    (hJ : J.map (algebraMap A B) = Ideal.span {σ}) (V : B) (H W : A) (Q : A[X])
    {m n q ℓ : ℕ} (hy : y ≠ 0) (hm : m = ℓ*q)
    (hH : algebraMap A B H = V*σ^ℓ) (hgen : (eliminant H W Q m n q).aeval y = 0) :
    let C := Chart B J y
    let x := chartEndpoint J y hJ
    let z := chartRatio (B := B) J y
    x*z = algebraMap B C σ ∧
      algebraMap B C (V^q)*x^m + z^n + (Q.map (algebraMap A B)).aeval z =
        algebraMap B C (algebraMap A B W) := by
  have hH' := congrArg (algebraMap B E) hH
  have hg := chart_equations y (algebraMap B E σ) (algebraMap A E H) (algebraMap B E V)
    (algebraMap A E W) m n q ℓ (Q.map (algebraMap A E)) hy hm
    (by simpa only [← IsScalarTower.algebraMap_apply, map_mul, map_pow] using hH')
    (by simpa only [eliminant, map_add, map_mul, map_pow, aeval_X, map_sub, aeval_C,
          eval_map_algebraMap] using hgen)
  refine ⟨Subtype.ext hg.1, ?_⟩
  let C := Chart B J y
  let z := chartRatio (B := B) J y
  apply Subtype.ext
  change algebraMap B E (V^q) * (algebraMap B E σ / y)^m + y^n +
    C.val ((Q.map (algebraMap A B)).aeval z) = algebraMap B E (algebraMap A B W)
  rw [← aeval_algHom_apply, aeval_map_algebraMap, ← IsScalarTower.algebraMap_apply, map_pow]
  change (algebraMap B E V)^q * (algebraMap B E σ / y)^m + y^n + Q.aeval y = algebraMap A E W
  simpa only [eval_map_algebraMap] using hg.2

section Fibre
variable (k : Type*) [Field k] [Algebra B k]

/-- The normalized coordinates still generate the actual tensor fibre. -/
theorem adjoin_chart_fibre_coordinates (J : Ideal A) (y : E) {σ : B}
    (hJ : J.map (algebraMap A B) = Ideal.span {σ}) :
    Algebra.adjoin k ({1 ⊗ₜ[B] chartEndpoint J y hJ,
        1 ⊗ₜ[B] chartRatio (B := B) J y} : Set (k ⊗[B] Chart B J y)) = ⊤ := by
  simpa only [Set.image_insert_eq, Set.image_singleton] using
    Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := k) _ (adjoin_chart_coordinates J y hJ)

/-- Reduction of the chart coordinates and of the original generic eliminant
gives both weighted ordinary equations in the residue algebra. -/
theorem chart_fibre_equations (J : Ideal A) {y : E} {σ : B}
    (hJ : J.map (algebraMap A B) = Ideal.span {σ}) (V : B) (H W : A) (Q : A[X])
    {m n q ℓ : ℕ} (hy : y ≠ 0) (hm : m = ℓ*q)
    (hH : algebraMap A B H = V*σ^ℓ) (hgen : (eliminant H W Q m n q).aeval y = 0) :
    let T := k ⊗[B] Chart B J y
    let x : T := 1 ⊗ₜ[B] chartEndpoint J y hJ
    let z : T := 1 ⊗ₜ[B] chartRatio J y
    let f := (algebraMap B k).comp (algebraMap A B)
    x*z = algebraMap k T (algebraMap B k σ) ∧
      algebraMap k T (algebraMap B k (V^q))*x^m + z^n + (Q.map f).aeval z = algebraMap k T (f W) := by
  let C := Chart B J y
  let T := k ⊗[B] C
  let ι : C →ₐ[B] T := Algebra.TensorProduct.includeRight
  obtain ⟨hxy, hr⟩ := chart_coordinate_relations J hJ V H W Q hy hm hH hgen
  refine ⟨?_, ?_⟩
  · change ι _ * ι _ = _
    rw [← map_mul, hxy, ι.commutes]
    exact IsScalarTower.algebraMap_apply B k T σ
  · change algebraMap k T (algebraMap B k (V^q)) * (ι _)^m + (ι _)^n +
      (Q.map ((algebraMap B k).comp (algebraMap A B))).aeval (ι _) =
      algebraMap k T (algebraMap B k (algebraMap A B W))
    rw [← Polynomial.map_map, aeval_map_algebraMap, ← IsScalarTower.algebraMap_apply B k T,
      ← IsScalarTower.algebraMap_apply B k T]
    have h := congrArg ι hr
    change ι (algebraMap B C (V^q) * _^m + _^n + _) = ι (algebraMap B C _) at h
    simpa only [map_add, map_mul, map_pow, AlgHom.commutes, ← aeval_algHom_apply] using h

/-- Passing to a trivializing localization leaves the actual fibre unchanged
whenever the specialization extends to that localization. -/
def chartFibreEquiv (M : Submonoid A) [IsLocalization M B] [Algebra A k]
    [IsScalarTower A B k] (J : Ideal A) (y : E) :
    k ⊗[B] Chart B J y ≃ₐ[k] k ⊗[A] extension J y := by
  let U := extension J y
  let C := Chart B J y
  let : Algebra U C := (chartInclusion (B := B) J y).toAlgebra
  let : IsScalarTower A U C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsLocalization (Algebra.algebraMapSubmonoid U M) C := chart_isLocalization M J y
  let : Algebra.IsPushout A U B C := Algebra.isPushout_of_isLocalization M B U C
  let : Algebra.IsPushout A B U C := (Algebra.IsPushout.comm ..).mp ‹Algebra.IsPushout A U B C›
  let e := Algebra.IsPushout.equiv A B U C
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[k] k) e.symm).trans
    (Algebra.TensorProduct.cancelBaseChange A B k k U)

/-- On the trivializing chart the weighted ratio eliminant is the original
global polynomial reduced at this specialization. -/
theorem weightedEliminant_on_chart {σ V : B} (H W : A) (Q : A[X]) {m n q ℓ : ℕ}
    (hm : m = ℓ*q) (hH : algebraMap A B H = V*σ^ℓ) :
    let f := (algebraMap B k).comp (algebraMap A B)
    IdealEndpointFibre.weightedEliminant (algebraMap B k (V^q)) (algebraMap B k σ)
      (f W) (Q.map f) m n = (eliminant H W Q m n q).map f := by
  dsimp only
  have h : algebraMap B k (V^q) * (algebraMap B k σ)^m =
      ((algebraMap B k).comp (algebraMap A B) H)^q := by
    rw [RingHom.comp_apply, hH, map_mul, mul_pow, map_pow, map_pow, ← pow_mul, hm]
  rw [map_pow] at h
  simp only [IdealEndpointFibre.weightedEliminant, eliminant, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_pow, h]

/-- The degree-M sheet and the two branches of a zero endpoint supply
separability tests on the actual ideal chart. The nonzero test uses the
global eliminant and the zero test uses the unweighted degree-n polynomial. -/
theorem chart_fibre_isReduced [IsDomain B] (J : Ideal A) {y : E} {σ : B}
    (hJ : J.map (algebraMap A B) = Ideal.span {σ}) (H W : A) (Q : A[X]) {m n q ℓ : ℕ}
    (hy : y ≠ 0) (hm : 0 < m) (hmeq : m = ℓ*q) (hH : J^ℓ = Ideal.span {H})
    (hQ : Q.natDegree < n) (hgen : (eliminant H W Q m n q).aeval y = 0)
    (hzero : algebraMap B k σ = 0 →
      let f := (algebraMap B k).comp (algebraMap A B)
      f W - (Q.map f).coeff 0 ≠ 0 ∧ (m : k) ≠ 0 ∧
        (OrdinaryPresentation.endpointZeroPolynomial (f W) (Q.map f) n).Separable)
    (hnz : algebraMap B k σ ≠ 0 →
      ((eliminant H W Q m n q).map ((algebraMap B k).comp (algebraMap A B))).Separable) :
    IsReduced (k ⊗[B] Chart B J y) := by
  obtain ⟨V, hV⟩ := exists_chart_unit J hJ hH
  obtain ⟨hxy, hrel⟩ := chart_fibre_equations k J hJ V H W Q hy hmeq hV hgen
  apply IdealEndpointFibre.reduced_weighted_coordinates _ _ _ _ _ _
    (((V.isUnit.pow q).map (algebraMap B k)).ne_zero) hm (natDegree_map_le.trans_lt hQ)
    (adjoin_chart_fibre_coordinates k J y hJ) hxy hrel hzero
  rw [weightedEliminant_on_chart k H W Q hmeq hV]
  exact hnz

/-- A specialization factoring through the chart measures the original
global affine ring in the same fibre. -/
theorem global_fibre_isReduced_of_chart (M : Submonoid A) [IsLocalization M B]
    [Algebra A k] [IsScalarTower A B k] (J : Ideal A) (y : E)
    (h : IsReduced (k ⊗[B] Chart B J y)) :
    IsReduced (k ⊗[A] extension J y) := by
  let e := chartFibreEquiv (B := B) k M J y
  exact isReduced_of_injective e.symm e.symm.injective

/-- Over a protected prime, the chart fibre test gives the actual radical
extension ideal used in the tower. Flatness follows from the projective
description of the global ordinary extension. -/
theorem radical_map_of_protected_chart (P : Ideal A) [P.IsPrime] (M : Submonoid A)
    [IsLocalization M B] [Algebra B P.ResidueField] [IsScalarTower A B P.ResidueField]
    (J : Ideal A) (y : E) [Module.Flat A (extension J y)]
    (h : IsReduced (P.ResidueField ⊗[B] Chart B J y)) :
    (P.map (algebraMap A (extension J y))).IsRadical := by
  let := global_fibre_isReduced_of_chart P.ResidueField M J y h
  exact IdealEndpointUnion.map_prime_isRadical_of_reduced_generic_fibre P

end Fibre

/-- For an old protected prime one can state the two separability tests
in its residue field, independently of a chart choice. This theorem
constructs the generator and its unit coefficient after localization. -/
theorem radical_map_at_protected_prime [IsDomain A] (P : Ideal A) [P.IsPrime]
    (J : Ideal A) {y : E} [Module.Flat A (extension J y)]
    (hinj : Function.Injective (algebraMap A E)) (H W : A) (Q : A[X]) {m n q ℓ : ℕ}
    (hy : y ≠ 0) (hm : 0 < m) (hℓ : 0 < ℓ) (hmeq : m = ℓ*q)
    (hH : J^ℓ = Ideal.span {H}) (hH0 : H ≠ 0) (hQ : Q.natDegree < n)
    (hgen : (eliminant H W Q m n q).aeval y = 0)
    (hzero : J ≤ P →
      let f := algebraMap A P.ResidueField
      f W - (Q.map f).coeff 0 ≠ 0 ∧ (m : P.ResidueField) ≠ 0 ∧
        (OrdinaryPresentation.endpointZeroPolynomial (f W) (Q.map f) n).Separable)
    (hnz : ¬ J ≤ P → ((eliminant H W Q m n q).map (algebraMap A P.ResidueField)).Separable) :
    (P.map (algebraMap A (extension J y))).IsRadical := by
  let B' := Localization.AtPrime P
  let d := algebraMap A E
  have hden (r : P.primeCompl) : IsUnit (d r) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff d hinj).mpr (fun hz => r.property (hz ▸ P.zero_mem)))
  let f : B' →+* E := IsLocalization.lift hden
  let : Algebra B' E := f.toAlgebra
  let : IsScalarTower A B' E := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq hden a).symm
  have hH' : algebraMap A B' H ≠ 0 := by
    intro hz
    apply (map_ne_zero_iff d hinj).mpr hH0
    rw [show d H = algebraMap B' E (algebraMap A B' H) from IsScalarTower.algebraMap_apply ..,
      hz, map_zero]
  obtain ⟨σ, hJ⟩ := exists_generator_of_principal_power (B := B') J hℓ hH hH'
  let k' := P.ResidueField
  have hcomp : (algebraMap B' k').comp (algebraMap A B') = algebraMap A k' :=
    (IsScalarTower.algebraMap_eq A B' k').symm
  have htest : algebraMap B' k' σ = 0 ↔ J ≤ P := by
    change σ ∈ RingHom.ker (algebraMap B' k') ↔ _
    rw [← Ideal.span_singleton_le_iff_mem, ← hJ, Ideal.map_le_iff_le_comap,
      RingHom.comap_ker, hcomp, Ideal.ker_algebraMap_residueField]
  apply radical_map_of_protected_chart P P.primeCompl J y (B := B')
  apply chart_fibre_isReduced P.ResidueField J hJ H W Q hy hm hmeq hH hQ hgen
  · intro hz
    dsimp only
    rw [← IsScalarTower.algebraMap_eq A B' P.ResidueField]
    exact hzero (htest.mp hz)
  · intro hz
    rw [← IsScalarTower.algebraMap_eq A B' P.ResidueField]
    exact hnz (fun h => hz (htest.mpr h))

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

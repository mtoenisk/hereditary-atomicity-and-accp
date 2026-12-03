import HereditaryAtomicity.PrimeCounterexample.MixedCommonLineMap
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricFinite

/-! # The discriminant open for a vertical line with independent slopes -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedVerticalGeometricChart

open Polynomial MixedCommonLineCritical MixedProductDiscriminant
open scoped Polynomial

variable {k L I J : Type*} [Field k] [Field L] [Algebra k L] [Fintype I] [Fintype J]
variable (b : Fin 3 → L) (e w : I → k) (h : I → J → k) (slot : J → ℕ) (m n : ℕ)

/-- The labelled polynomials on the common vertical line. -/
abbrev family (i : I) : L[X][X] :=
  (MixedTaggedGeometricChart.family e w h slot m n i).map (verticalMap (k := k) b)

/-- The inverse image of the degree-three and joint-separability locus. -/
def openParameter : L[X] :=
  verticalMap (k := k) b (MixedTaggedGeometricChart.openParameter e w h slot m n)

abbrev Base := Localization.Away (openParameter b e w h slot m n)

abbrev localized (i : I) : (Base b e w h slot m n)[X] :=
  (family b e w h slot m n i).map (algebraMap L[X] (Base b e w h slot m n))

abbrev Chart := MixedLabelledRootAlgebra.Chart (localized b e w h slot m n)

omit [Fintype I] in
theorem family_monic (hn : 6 < n) (hs : ∀ j, slot j < n) (i : I) :
    (family b e w h slot m n i).Monic :=
  (MixedTaggedGeometricChart.family_monic e w h slot m n hn hs i).map _

/-- The vertical family has the same derivative resultant after substitution.
Algebraic independence makes substitution injective, including on the derivative's leading term. -/
theorem openParameter_eq (hb : AlgebraicIndependent k b) :
    openParameter b e w h slot m n = parameter (C (b 2)) (family b e w h slot m n) := by
  let φ := verticalMap (k := k) b
  let P := MixedTaggedGeometricChart.family e w h slot m n
  let Q := ∏ i, P i
  have hi : Function.Injective φ := verticalMap_injective hb
  have hQ : Q.map φ = ∏ i, family b e w h slot m n i :=
    Polynomial.map_prod φ P Finset.univ
  have hb₃ : φ (MvPolynomial.X (3 : Fin 4)) = C (b 2) := verticalMap_succ b 2
  change φ (MvPolynomial.X 3 * Q.resultant Q.derivative) =
    C (b 2) * (∏ i, family b e w h slot m n i).resultant (∏ i, family b e w h slot m n i).derivative
  rw [map_mul, hb₃, ← hQ, derivative_map]
  simp only [natDegree_map_eq_of_injective hi, resultant_map_map]

/-- The common vertical-line open is nonempty. -/
theorem openParameter_ne_zero [Infinite k] [IsAlgClosed k] (hb : AlgebraicIndependent k b)
    (htags : Function.Injective h) (hslot : Function.Injective slot)
    (hm : 0 < m) (hn : 6 < n) (hs : ∀ j, 6 < slot j ∧ slot j < n) :
    openParameter b e w h slot m n ≠ 0 :=
  (map_ne_zero_iff _ (verticalMap_injective hb)).mpr
    (MixedTaggedGeometricChart.openParameter_ne_zero e w h slot m n htags hslot hm hn hs)

theorem localized_monic (hn : 6 < n) (hs : ∀ j, slot j < n) (i : I) :
    (localized b e w h slot m n i).Monic :=
  (family_monic b e w h slot m n hn hs i).map _

theorem localized_separable (hb : AlgebraicIndependent k b) (hn : 6 < n)
    (hs : ∀ j, slot j < n) (i : I) : (localized b e w h slot m n i).Separable := by
  let P := family b e w h slot m n
  let S := Base b e w h slot m n
  let f := algebraMap L[X] S
  let Q := ∏ j, P j
  have hm : Q.Monic := monic_prod_of_monic _ _ fun j _ => family_monic b e w h slot m n hn hs j
  have hu := IsLocalization.Away.algebraMap_isUnit (S := S) (openParameter b e w h slot m n)
  have hprod : IsUnit (f (C (b 2)) * f (Q.resultant Q.derivative)) := by
    rw [← map_mul]
    change IsUnit (algebraMap L[X] S (parameter (C (b 2)) P))
    rw [← openParameter_eq b e w h slot m n hb]
    exact hu
  have hsep := MixedOrderedRootAlgebra.separable_map_of_resultant_unit hm f
    (isUnit_of_mul_isUnit_right hprod)
  exact hsep.of_dvd (map_dvd (mapRingHom f) (Finset.dvd_prod_of_mem P (Finset.mem_univ i)))

/-- The actual vertical frame algebra is finite étale and faithfully flat over the principal open. -/
theorem chart_finite_etale_faithfullyFlat (hb : AlgebraicIndependent k b) (hn : 6 < n)
    (hs : ∀ j, slot j < n) :
    let S := Base b e w h slot m n
    let D := Chart b e w h slot m n
    Module.Finite S D ∧ Algebra.Etale S D ∧ Module.FaithfullyFlat S D := by
  let P := localized b e w h slot m n
  have hm := localized_monic b e w h slot m n hn hs
  have hsep := localized_separable b e w h slot m n hb hn hs
  exact ⟨MixedLabelledRootAlgebra.chart_finite P hm hsep, MixedLabelledRootAlgebra.chart_etale P hm hsep,
    MixedLabelledRootAlgebra.chart_faithfullyFlat P hm hsep⟩

/-- The joint vertical polynomial is separable over any fraction-field model. -/
theorem generic_separable [Infinite k] [IsAlgClosed k] (K : Type*) [Field K]
    [Algebra L[X] K] [IsFractionRing L[X] K] (hb : AlgebraicIndependent k b)
    (htags : Function.Injective h) (hslot : Function.Injective slot)
    (hm : 0 < m) (hn : 6 < n) (hs : ∀ j, 6 < slot j ∧ slot j < n) :
    (∏ i, (family b e w h slot m n i).map (algebraMap L[X] K)).Separable := by
  let φ := (algebraMap L[X] K).comp (verticalMap (k := k) b)
  have hφ := (IsFractionRing.injective L[X] K).comp (verticalMap_injective hb)
  simpa only [family, Polynomial.map_map] using
    MixedTangentLineMap.universalJoint_separable φ hφ e w h htags slot hslot hm hn hs

end HereditaryAtomicity.PrimeCounterexample.MixedVerticalGeometricChart

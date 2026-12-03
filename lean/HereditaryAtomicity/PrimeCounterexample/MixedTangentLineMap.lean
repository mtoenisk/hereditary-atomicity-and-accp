import HereditaryAtomicity.PrimeCounterexample.MixedTangentLine
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Coefficient specialization from the universal cubic to a tangent line -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedTangentLineMap

open Polynomial MixedSpecialization MixedTangentLine
open scoped Polynomial

variable {K J : Type*} [Field K] [Fintype J]

/-- The four independent coefficients of the generic cubic over its coefficient ring. -/
def universalCubic (K : Type*) [Field K] : (MvPolynomial (Fin 4) K)[X] :=
  MixedOrdinary.cubic (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 2) (MvPolynomial.X 3)

/-- The integral model of the generic tagged section. -/
def universalTagged (e w : K) (h : J → K) (slot : J → ℕ) (m n : ℕ) :
    (MvPolynomial (Fin 4) K)[X] :=
  ((taggedGraph e w h slot m n).map (mapRingHom MvPolynomial.C)).eval (universalCubic K)

open Classical in
/-- Integral monicity and the sheet degree of every universal tagged factor. -/
theorem universalTagged_monicOfDegree (e w : K) (h : J → K) (slot : J → ℕ) {m n : ℕ}
    (hn : 6 < n) (hs : ∀ j, slot j < n) :
    (universalTagged e w h slot m n).IsMonicOfDegree (if e = 0 then n else m+n) := by
  let G := taggedGraph e w h slot m n
  let φ : K →+* MvPolynomial (Fin 4) K := MvPolynomial.C
  have hd := eval_zero_taggedGraph_isMonicOfDegree (m := m) e w h slot hn hs
  have hc : (universalCubic K).natDegree ≤ 3 := by
    unfold universalCubic MixedOrdinary.cubic
    compute_degree
  have heq : universalTagged e w h slot m n =
      (G.eval 0).map φ + (MixedTangentLine.slope e m).map φ * universalCubic K := by
    by_cases he : e = 0 <;>
      simp [universalTagged, G, φ, taggedGraph, graph, he, MixedTangentLine.slope, coe_mapRingHom] <;> ring
  rw [heq]
  apply IsMonicOfDegree.add_right ⟨(hd.monic.natDegree_map φ).trans hd.natDegree_eq, hd.monic.map φ⟩
  apply natDegree_mul_le.trans_lt
  have hv := natDegree_map_le (p := MixedTangentLine.slope e m) (f := φ)
  by_cases he : e = 0 <;> simp [MixedTangentLine.slope, he] at hv ⊢ <;> omega

/-- Base change of the universal tagged polynomial to any four coefficients. -/
theorem universalTagged_map {A : Type*} [CommRing A] (φ : MvPolynomial (Fin 4) K →+* A)
    (e w : K) (h : J → K) (slot : J → ℕ) (m n : ℕ) :
    (universalTagged e w h slot m n).map φ =
      ((taggedGraph e w h slot m n).map (mapRingHom (φ.comp MvPolynomial.C))).eval
        (MixedOrdinary.cubic (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1))
          (φ (MvPolynomial.X 2)) (φ (MvPolynomial.X 3))) := by
  rw [universalTagged, ← map_mapRingHom_eval_map, Polynomial.map_map, ← mapRingHom_comp]
  simp [universalCubic, MixedOrdinary.cubic]

/-- The coefficient map to the constant-translation line through a specified cubic. -/
def coefficientMap (c : Parameters K) : MvPolynomial (Fin 4) K →+* K[X] :=
  MvPolynomial.eval₂Hom C ![C c.1-X,C c.2.1,C c.2.2.1,C c.2.2.2]

@[simp] theorem coefficientMap_C (c : Parameters K) (r : K) :
    coefficientMap c (MvPolynomial.C r) = C r := by simp [coefficientMap]

/-- The translation parameter lifts to the difference of the old and
universal constant coefficients. -/
theorem coefficientMap_surjective (c : Parameters K) : Function.Surjective (coefficientMap c) := by
  let s : K[X] →+* MvPolynomial (Fin 4) K :=
    eval₂RingHom MvPolynomial.C (MvPolynomial.C c.1 - MvPolynomial.X 0)
  have h : (coefficientMap c).comp s = RingHom.id K[X] := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [s, coefficientMap]
    · simp [s, coefficientMap]
  exact fun p => ⟨s p, DFunLike.congr_fun h p⟩

/-- Restricting every universal label to this same line gives the actual
one-parameter family used by the joint inertia theorem. -/
theorem universalTagged_coefficientMap (e w : K) (h : J → K) (slot : J → ℕ) (m n : ℕ)
    (c : Parameters K) :
    (universalTagged e w h slot m n).map (coefficientMap c) = taggedLine e w h slot m n c := by
  have hc : (coefficientMap c).comp MvPolynomial.C = C :=
    RingHom.ext (coefficientMap_C c)
  rw [universalTagged_map, hc, taggedLine_eq_graph_eval]
  congr 1
  simp [coefficientMap, polynomial, MixedOrdinary.cubic]
  ring

/-- Monicity keeps the resultant compatible with coefficient maps even when
the degree of the second polynomial drops in the target. -/
private theorem resultant_map_of_monic {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B]
    {P : A[X]} (hm : P.Monic) (D : A[X]) (φ : A →+* B) :
    resultant (P.map φ) (D.map φ) = φ (resultant P D) := by
  let d := (D.map φ).natDegree
  have hd : d ≤ D.natDegree := natDegree_map_le
  have hp := (hm.map φ).coeff_natDegree
  calc
    _ = resultant (P.map φ) (D.map φ) (P.map φ).natDegree (d + (D.natDegree-d)) := by
      rw [resultant_add_right_deg _ _ _ _ _ (le_refl d), hp, one_pow, one_mul]
    _ = φ (resultant P D) := by
      rw [Nat.add_sub_of_le hd, hm.natDegree_map, resultant_map_map]

/-- A separable specialization of a monic polynomial certifies that any
embedding of the coefficient ring into a field gives a separable polynomial. -/
theorem separable_of_separable_specialization {A F L : Type*} [CommRing A] [Field F] [Field L]
    {P : A[X]} (hm : P.Monic) (φ : A →+* F) (ψ : A →+* L) (hψ : Function.Injective ψ)
    (hs : (P.map φ).Separable) : (P.map ψ).Separable := by
  rw [separable_def, derivative_map, ← isUnit_resultant_iff_isCoprime (hm.map φ),
    resultant_map_of_monic hm, isUnit_iff_ne_zero] at hs
  rw [separable_def, derivative_map, ← isUnit_resultant_iff_isCoprime (hm.map ψ),
    resultant_map_of_monic hm, isUnit_iff_ne_zero, map_ne_zero_iff ψ hψ]
  exact fun hz => hs (by rw [hz, map_zero])

variable {I : Type*} [Fintype I]

/-- The product of the universal tagged sections is separable over every field
containing the four independent coefficients. -/
theorem universalJoint_separable [Infinite K] [IsAlgClosed K] {L : Type*} [Field L]
    (ψ : MvPolynomial (Fin 4) K →+* L) (hψ : Function.Injective ψ)
    (e w : I → K) (h : I → J → K) (htags : Function.Injective h) (slot : J → ℕ)
    (hslot : Function.Injective slot) {m n : ℕ} (hm : 0 < m) (hn : 6 < n)
    (hs : ∀ j, 6 < slot j ∧ slot j < n) :
    (∏ i, (universalTagged (e i) (w i) (h i) slot m n).map ψ).Separable := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [separable_one]
  obtain ⟨c, _, _, _, _, hsep, _⟩ :=
    exists_tagged_tangent_line e w h htags slot hslot hm hn hs (Classical.choice hI)
  let φ := (algebraMap K[X] (RatFunc K)).comp (coefficientMap c)
  have hmon : (∏ i, universalTagged (e i) (w i) (h i) slot m n).Monic :=
    monic_prod_of_monic _ _ fun i _ => (universalTagged_monicOfDegree
      (e i) (w i) (h i) slot hn (fun j => (hs j).2)).monic
  rw [← Polynomial.map_prod]
  apply separable_of_separable_specialization hmon φ ψ hψ
  simpa only [Polynomial.map_prod, φ, ← Polynomial.map_map,
    universalTagged_coefficientMap] using! hsep

end HereditaryAtomicity.PrimeCounterexample.MixedTangentLineMap

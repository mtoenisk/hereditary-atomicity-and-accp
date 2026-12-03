import HereditaryAtomicity.PrimeCounterexample.MixedIncidenceLocus
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Projected cubic incidence with an arbitrary constant term

Adjoining an auxiliary root in the coefficient algebra lets the ordinary cubic
incidence theorem handle a marked constant term. Every field-valued point lifts
after embedding its residue field into an algebraic closure. Finiteness of the
auxiliary algebra carries the codimension bound back to the original stage.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointIncidence

open Polynomial MixedOrdinary MixedIncidence OrdinaryPresentation
open scoped Polynomial

/-- A single nonempty open in the four cubic coefficients rules out the
horizontal equation and a double nonzero eliminant root above every old
prime of height at most one on the detected coefficient chart. -/
theorem exists_projected_incidence_open_at_coeff {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (Z w : A) (T H : A[X]) (m n j : ℕ) (hm : 0 < m) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      ∀ {K : Type*} [Field K] (α : A →+* K) (y : K), α (H.coeff j) ≠ 0 →
        y ≠ 0 → (H.map α).eval y = 0 →
        let d := α.comp (algebraMap k A)
        let P := X^(m+n) + X^m *
          (T.map α + cubic (d (c 0)) (d (c 1)) (d (c 2)) (d (c 3)) - C (α w)) + C (α Z)
        P.eval y = 0 → P.derivative.eval y = 0 → 2 ≤ (RingHom.ker α).height := by
  let f : A[X] := X^m - C Z
  let B := AdjoinRoot f
  let i := algebraMap A B
  let e := AdjoinRoot.root f
  have : Module.Finite A B := (monic_X_pow_sub_C Z hm.ne').finite_adjoinRoot
  have : Algebra.FiniteType k B := .trans (S := A) inferInstance inferInstance
  obtain ⟨a, ha, hopen⟩ := MixedIncidence.exists_projected_incidence_open_at_coeff
    (k := k) e (i w) (T.map i) (H.map i) m n j
  refine ⟨a, ha, ?_⟩
  intro c hc K _ α y hcoeff hy hH
  let d := α.comp (algebraMap k A)
  let P := X^(m+n) + X^m *
    (T.map α + cubic (d (c 0)) (d (c 1)) (d (c 2)) (d (c 3)) - C (α w)) + C (α Z)
  change P.eval y = 0 → P.derivative.eval y = 0 → _
  intro hvalue hslope
  let L := AlgebraicClosure K
  let b := algebraMap K L
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (b (α Z)) hm
  have hroot : f.eval₂ (b.comp α) z = 0 := by simp [f, hz]
  let φ : B →+* L := AdjoinRoot.lift (b.comp α) z hroot
  have hφ : φ.comp i = b.comp α := AdjoinRoot.lift_comp_of hroot
  have hφa (x : A) : φ (i x) = b (α x) := DFunLike.congr_fun hφ x
  have hφe : φ e = z := AdjoinRoot.lift_root hroot
  have hφk : φ.comp (algebraMap k B) = b.comp d := by
    ext x
    change φ (algebraMap k B x) = b (α (algebraMap k A x))
    rw [IsScalarTower.algebraMap_apply k A B]
    exact hφa _
  have hH' : ((H.map i).map φ).eval (b y) = 0 := by
    rw [Polynomial.map_map, hφ, ← Polynomial.map_map, eval_map_apply, hH, map_zero]
  have hc' : φ ((H.map i).coeff j) ≠ 0 := by
    rw [Polynomial.coeff_map, hφa]
    exact (map_ne_zero b).mpr hcoeff
  have hspec := hopen c hc φ (b y) hc' ((map_ne_zero b).mpr hy) hH'
  dsimp only at hspec
  have hpoly : ratioEliminant (φ e) (φ (i w))
      ((T.map i).map φ + cubic ((φ.comp (algebraMap k B)) (c 0))
        ((φ.comp (algebraMap k B)) (c 1)) ((φ.comp (algebraMap k B)) (c 2))
        ((φ.comp (algebraMap k B)) (c 3))) m n = P.map b := by
    simp [P, ratioEliminant, hφe, hz, hφk, hφa, cubic, Polynomial.map_map, hφ]
  rw [hpoly, eval_map_apply, derivative_map, eval_map_apply, hvalue, hslope, map_zero] at hspec
  have hp := RingHom.ker_isPrime φ
  let q : PrimeSpectrum B := ⟨RingHom.ker φ, hp⟩
  have hcomap : q.asIdeal.under A = RingHom.ker α := by
    ext x
    change φ (i x) = 0 ↔ α x = 0
    rw [hφa, map_eq_zero]
  have hle := height_le_height_under_of_quasiFinite (A := A) q
  rw [hcomap] at hle
  exact (hspec rfl rfl).trans hle

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointIncidence

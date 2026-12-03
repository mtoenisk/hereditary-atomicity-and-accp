import HereditaryAtomicity.PrimeCounterexample.MixedSpecialization
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Testing geometric parameter hypersurfaces over finite constant fields

A nonzero linear functional on one coefficient projects the equation to
the finite parameter field. Its total degree does not increase, and every
rational point on the geometric exceptional hypersurface remains a zero.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedExceptionalDescent

open MvPolynomial Polynomial
open scoped IntermediateField Polynomial

theorem exists_rational_equation {k L σ : Type*} [Field k] [Field L] [Algebra k L]
    (H : MvPolynomial σ L) (hH : H ≠ 0) :
    ∃ G : MvPolynomial σ k, G ≠ 0 ∧ G.totalDegree ≤ H.totalDegree ∧
      ∀ c : σ → k, MvPolynomial.eval (algebraMap k L ∘ c) H = 0 → MvPolynomial.eval c G = 0 := by
  classical
  obtain ⟨d,hd⟩ := MvPolynomial.exists_coeff_ne_zero hH
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero k hd
  let G := ∑ j ∈ H.support, MvPolynomial.monomial j (f (H.coeff j))
  have hG (j : σ →₀ ℕ) : G.coeff j = f (H.coeff j) := by
    by_cases hj : j ∈ H.support
    · simp [G, MvPolynomial.coeff_monomial, hj]
    · simp [G, MvPolynomial.coeff_monomial, hj,
        MvPolynomial.notMem_support_iff.mp hj]
  have hsub : G.support ⊆ H.support := by
    intro j hj
    contrapose! hj
    simp [hG, MvPolynomial.notMem_support_iff.mp hj]
  refine ⟨G, MvPolynomial.ne_zero_iff.mpr ⟨d, (hG d) ▸ hf⟩, ?_, ?_⟩
  · unfold MvPolynomial.totalDegree
    exact Finset.sup_mono hsub
  · intro c hc
    have hc' : MvPolynomial.eval c G = f (MvPolynomial.eval (algebraMap k L ∘ c) H) := by
      conv_rhs => rw [H.as_sum]
      simp only [G, map_sum, MvPolynomial.eval_monomial]
      apply Finset.sum_congr rfl
      intro j _
      let r : k := j.prod fun i a => c i ^ a
      have hprod : (algebraMap k L) r =
          j.prod (fun i a => (algebraMap k L ∘ c) i ^ a) := by
        simp [r, Finsupp.prod]
      rw [← hprod, mul_comm (H.coeff j), ← Algebra.smul_def, f.map_smul]
      exact mul_comm _ _
    rw [hc', hc, map_zero]

open MixedSpecialization in
/-- Entin's explicit lower bound may be combined directly with an open
defined over the geometric constant field. The finite parameter field
need not contain the coefficients of its equation. -/
theorem exists_tagged_cubic_avoiding_geometric_equation
    {k K Ω : Type*} [Field k] [Finite k] [Field K] [Fintype K] [Algebra k K]
    [FiniteDimensional k K] [Field Ω] [Algebra K Ω] {I ι : Type*} [Fintype I] [Fintype ι]
    (L : I → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)] [∀ i, IsGalois K (L i)]
    (e w : (i : I) → L i) (h : (i : I) → ι → L i) (slot : ι → ℕ) {m n : ℕ}
    (hn : 6 < n) (hs : ∀ j, slot j < n) (hprime : (Module.finrank k K).Prime)
    (excluded : Finset K) (H : MvPolynomial (Fin 4) Ω) (hH : H ≠ 0)
    (D : ℕ) (hsize : 2 * D * (H.totalDegree + (Nat.card k + excluded.card)) < Nat.card K)
    (hEntin : (Nat.card K)^4 ≤ 2*D*(irreducibleCubics (labelOrbit (K := K) L e w h slot m n)).card) :
    ∃ c : Parameters K, MvPolynomial.eval (algebraMap K Ω ∘ coordinates c) H ≠ 0 ∧
      c.1 ∉ excluded ∧ k⟮c.1⟯ = ⊤ ∧ c.2.2.2 ≠ 0 ∧
      ∀ i, let φ := algebraMap K (L i)
        Irreducible (taggedFibre (e i) (w i) (h i) slot (φ c.1) (φ c.2.1)
          (φ c.2.2.1) (φ c.2.2.2) m n) := by
  classical
  obtain ⟨G,hG,hd,hval⟩ := exists_rational_equation (k := K) H hH
  let bad := Finset.univ.filter (fun c : Parameters K =>
    MvPolynomial.eval (algebraMap K Ω ∘ coordinates c) H = 0)
  obtain ⟨c,hc,ha,hgen,hl,hi⟩ := exists_tagged_cubic_of_entin_bound (k := k) L e w h slot hn hs
    hprime bad excluded G hG (fun c hc => hval _ (Finset.mem_filter.mp hc).2) D
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right hd _)).trans_lt hsize) hEntin
  exact ⟨c,fun hz => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩),ha,hgen,hl,hi⟩

end HereditaryAtomicity.PrimeCounterexample.MixedExceptionalDescent

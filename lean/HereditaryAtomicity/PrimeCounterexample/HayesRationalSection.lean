import HereditaryAtomicity.PrimeCounterexample.HayesFinitePoint
import HereditaryAtomicity.PrimeCounterexample.HayesAffineTower
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Rational sections above one on both models of the Hayes curve

At the Laurent coordinate one the upper and lower scales are one. A single
finite sequence of Artin–Schreier roots therefore defines maps out of both
chains by the universal property of adjoining one root.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample

open scoped TensorProduct

private theorem eval_chain {A F : Type*} [CommRing A] [Field F] [Algebra A F]
    (q : ℕ) (c : A) (hc : algebraMap A F c = 1) (n : ℕ) (s : ArtinSchreierStage A)
    (h : s.ring →ₐ[A] F) (z : ℕ → F) (h₀ : h s.last = z 0)
    (hz : ∀ i < n, z (i+1)^q - z (i+1) = z i) :
    Nonempty ((s.chain q c n).ring →ₐ[A] F) := by
  induction n generalizing s z with
  | zero => exact ⟨h⟩
  | succ n ih =>
    let f := artinSchreierPolynomial q (algebraMap A s.ring c * s.last)
    have hf : f.eval₂ h.toRingHom (z 1) = 0 := by
      change Polynomial.eval₂ h.toRingHom (z 1)
        (Polynomial.X ^ q - Polynomial.X - Polynomial.C (algebraMap A s.ring c * s.last)) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      change z 1 ^ q - z 1 - h (algebraMap A s.ring c * s.last) = 0
      rw [map_mul, h.commutes, hc, one_mul, h₀, sub_eq_zero]
      exact hz 0 (Nat.zero_lt_succ _)
    let g : (s.next q c).ring →ₐ[A] F := AdjoinRoot.liftAlgHom f h (z 1) hf
    have hg : g (s.next q c).last = z 1 := AdjoinRoot.liftAlgHom_root f h (z 1) hf
    rw [show s.chain q c (n+1) = (s.next q c).chain q c n from Function.iterate_succ_apply ..]
    exact ih (s.next q c) g (fun i => z (i+1)) hg
      (fun i hi => hz (i+1) (Nat.succ_lt_succ hi))

private theorem section_of_root_sequence (k F : Type*) [Field k] [Field F] [Algebra k F]
    (q l r : ℕ) (u : Fin (max l r + 1) → F) (hu₀ : u 0 = 1)
    (hu : ∀ i : Fin (max l r), u i.succ ^ q - u i.succ = u i.castSucc) :
    let _ := hayesAffineBaseAlgebra k q l r
    ∃ ψ : HayesAffineCoordinateRing k q l r →ₐ[k] F,
      ψ (algebraMap (LaurentPolynomial k) _ (LaurentPolynomial.T 1)) = 1 := by
  let A := LaurentPolynomial k
  let _ : Algebra A F := (LaurentPolynomial.eval₂ (algebraMap k F) 1).toAlgebra
  have hT (n : ℤ) : algebraMap A F (LaurentPolynomial.T n) = 1 := by
    change LaurentPolynomial.eval₂ (algebraMap k F) 1 (LaurentPolynomial.T n) = 1
    rw [LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]
  let _ : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap k F a = LaurentPolynomial.eval₂ (algebraMap k F) 1 (algebraMap k A a)
    rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.eval₂_C]
  let z (i : ℕ) : F := if hi : i < max l r + 1 then u ⟨i,hi⟩ else 0
  have h₀ : z 0 = 1 := by simpa [z] using hu₀
  have hz (i : ℕ) (hi : i < max l r) : z (i+1)^q - z (i+1) = z i := by
    simp only [z, dite_eq_left (Nat.succ_lt_succ hi), dite_eq_left (Nat.lt_succ_of_lt hi)]
    exact hu ⟨i,hi⟩
  let base := ArtinSchreierStage.initial A
  let c : A := LaurentPolynomial.T (q-1 : ℕ)
  let d : A := LaurentPolynomial.T (-((q-1 : ℕ) : ℤ))
  let top := base.chain q c l
  obtain ⟨g⟩ := eval_chain q c (hT _) l base (Algebra.ofId A F) z
    ((map_one (Algebra.ofId A F)).trans h₀.symm)
    (fun i hi => hz i (hi.trans_le (Nat.le_max_left _ _)))
  obtain ⟨h⟩ := eval_chain q d (hT _) r top.restart g z ((map_one g).trans h₀.symm)
    (fun i hi => hz i (hi.trans_le (Nat.le_max_right _ _)))
  let _ := hayesAffineBaseAlgebra k q l r
  let _ : IsScalarTower k A (HayesAffineCoordinateRing k q l r) := IsScalarTower.of_algebraMap_eq' rfl
  let ψ : HayesAffineCoordinateRing k q l r →ₐ[A] F := h
  exact ⟨ψ.restrictScalars k, (ψ.commutes (LaurentPolynomial.T 1)).trans (hT 1)⟩

/-- Over a single finite extension, the tower built directly over that field has
a rational point on the fibre of the Laurent coordinate one. The exponent is
the original `q` throughout the construction. -/
theorem exists_hayes_model_rational_section (k : Type*) [Field k] (q : ℕ) (hq : 1 < q)
    (l r : ℕ) :
    ∃ E : IntermediateField k (AlgebraicClosure k), FiniteDimensional k E ∧
      let _ := hayesAffineBaseAlgebra E q l r
      ∃ ψ : HayesAffineCoordinateRing E q l r →ₐ[E] E,
        ψ (algebraMap (LaurentPolynomial E) _ (LaurentPolynomial.T 1)) = 1 := by
  obtain ⟨E, hE, u, h₀, hu⟩ := exists_finite_artinSchreier_chain k q hq (max l r)
  exact ⟨E, hE, section_of_root_sequence E E q l r u h₀ hu⟩

/-- The scalar extension of the original coordinate algebra likewise admits an
evaluation on the same Laurent fibre. -/
theorem exists_hayes_rational_section (k : Type*) [Field k] (q : ℕ) (hq : 1 < q) (l r : ℕ) :
    let _ := hayesAffineBaseAlgebra k q l r
    ∃ E : IntermediateField k (AlgebraicClosure k), FiniteDimensional k E ∧
      ∃ ψ : E ⊗[k] HayesAffineCoordinateRing k q l r →ₐ[E] E,
        ψ (1 ⊗ₜ[k] algebraMap (LaurentPolynomial k) _ (LaurentPolynomial.T 1)) = 1 := by
  let _ := hayesAffineBaseAlgebra k q l r
  obtain ⟨E, hE, u, h₀, hu⟩ := exists_finite_artinSchreier_chain k q hq (max l r)
  obtain ⟨f, hf⟩ := section_of_root_sequence k E q l r u h₀ hu
  refine ⟨E, hE, (AlgHom.liftEquiv k E _ E) f, ?_⟩
  simpa only [AlgHom.liftEquiv_tmul, one_smul] using hf

end HereditaryAtomicity.PrimeCounterexample

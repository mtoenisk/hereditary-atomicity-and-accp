import HereditaryAtomicity.PrimeCounterexample.OrdinarySmooth
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Finiteness of the protected locus of an ordinary curve step

A single global derivation detects the nonzero endpoint differential.
Every critical point lies over a zero of the chosen derivative.
-/

namespace HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation

open scoped TensorProduct
open IsDedekindDomain

/-- The union of zeros and critical points of an endpoint with nonzero
differential is finite on a smooth Dedekind curve. -/
theorem finite_protected_points {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [IsDedekindDomain A] [Algebra.FormallySmooth k A]
    (e : A) (he : e ≠ 0) (hde : KaehlerDifferential.D k A e ≠ 0) :
    {T : HeightOneSpectrum A | e ∈ T.asIdeal ∨ CriticalAtIdeal k T.asIdeal e}.Finite := by
  have zeros (a : A) (ha : a ≠ 0) : {T : HeightOneSpectrum A | a ∈ T.asIdeal}.Finite := by
    have hI : Ideal.span ({a} : Set A) ≠ 0 := mt Ideal.span_singleton_eq_bot.mp ha
    simpa only [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] using Ideal.finite_factors hI
  have hd1 : (1 : A) ⊗ₜ[A] (KaehlerDifferential.D k A e) ≠ 0 := by
    intro hz
    exact hde (by simpa using congrArg (TensorProduct.lid A _) hz)
  obtain ⟨d, hd⟩ := (noncritical_iff_exists_derivation (k := k) (K := A) e).mp hd1
  have hd' : d e ≠ 0 := by simpa using hd
  refine ((zeros e he).union (zeros (d e) hd')).subset ?_
  intro T hT
  rcases hT with h | h
  · exact Or.inl h
  · refine Or.inr (by_contra fun hT => ?_)
    exact ((noncritical_iff_exists_derivation (k := k) (K := A ⧸ T.asIdeal) e).mpr
      ⟨d, fun hz => hT (Ideal.Quotient.eq_zero_iff_mem.mp hz)⟩) h

/-- The list of protected closed ideals is finite, in the form accepted by
the residue-field smoothness test. -/
theorem finite_protected_maximals {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [IsDedekindDomain A] [Algebra.FormallySmooth k A]
    (e : A) (he : e ≠ 0) (hde : KaehlerDifferential.D k A e ≠ 0) :
    {M : Ideal A | M.IsMaximal ∧ (e ∈ M ∨ CriticalAtIdeal k M e)}.Finite := by
  let S := {T : HeightOneSpectrum A | e ∈ T.asIdeal ∨ CriticalAtIdeal k T.asIdeal e}
  have hS : S.Finite := finite_protected_points e he hde
  refine ((hS.image HeightOneSpectrum.asIdeal).insert ⊥).subset ?_
  rintro M ⟨hm,he⟩
  by_cases hM : M = ⊥
  · exact Or.inl hM
  · exact Or.inr ⟨⟨M, hm.isPrime, hM⟩, he, rfl⟩

/-- A surviving cotangent differential at one geometric zero supplies the
global nonzero differential required at the next step. -/
theorem differential_ne_zero_of_noncritical {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (α : A →ₐ[k] AlgebraicClosure k) (e : A) (h : ¬ CriticalAt α e) :
    KaehlerDifferential.D k A e ≠ 0 := by
  intro he
  apply h
  unfold CriticalAt
  rw [he, TensorProduct.tmul_zero]

end HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation

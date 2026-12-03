import HereditaryAtomicity.PrimeCounterexample.BalancedCover
import HereditaryAtomicity.PrimeCounterexample.ArtinSchreierStep
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointUnion
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# Radical marked ideals through balanced repairs

A projective module admits a linear section into a free module. The
coordinates of that section test membership in an extended ideal, including
an arbitrary intersection of minimal primes. In a balanced repair all
residue fibres are finite étale, so adjoining the balanced coordinates
preserves every radical ideal.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open CharTwoCounterexample
open scoped TensorProduct

namespace IdealEndpointUnion

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

private theorem linear_mem_of_mem_map (J : Ideal A) (φ : B →ₗ[A] A)
    {x : B} (hx : x ∈ J.map (algebraMap A B)) : φ x ∈ J := by
  change x ∈ (J.map (algebraMap A B)).restrictScalars A at hx
  rw [← Ideal.smul_top_eq_map] at hx
  have hle : (J • (⊤ : Submodule A B)).map φ ≤ J := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_le.mpr (fun c hc r _ => J.mul_mem_right r hc)
  exact hle (Submodule.mem_map_of_mem hx)

/-- Pullbacks of the minimal primes suffice for a radical ideal under a
projective algebra extension. There is no finiteness or comaximality
requirement on these primes. -/
theorem map_isRadical_of_projective_minimalPrimes [Module.Projective A B]
    (J : Ideal A) (hJ : J.IsRadical)
    (h : ∀ P ∈ J.minimalPrimes, (P.map (algebraMap A B)).IsRadical) :
    (J.map (algebraMap A B)).IsRadical := by
  classical
  obtain ⟨s,hs⟩ := (inferInstance : Module.Projective A B).out
  intro x hx
  have hm (i : B) : s x i ∈ J := by
    apply hJ
    rw [← J.sInf_minimalPrimes, Ideal.mem_sInf]
    intro P hP
    have hxP : x ∈ P.map (algebraMap A B) :=
      h P hP (Ideal.radical_mono (Ideal.map_mono hP.1.2) hx)
    exact linear_mem_of_mem_map P ((Finsupp.lapply i).comp s) hxP
  rw [← hs x, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Ideal.sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact (J.map _).mul_mem_right _ (Ideal.mem_map_of_mem _ (hm i))

/-- In particular, projective algebras with unramified finite-type fibres over
the minimal primes of a radical ideal preserve that ideal's radicality. -/
theorem map_isRadical_of_projective_unramified_fibres [Module.Projective A B]
    (J : Ideal A) (hJ : J.IsRadical)
    (h : ∀ (P : Ideal A) (hP : P ∈ J.minimalPrimes),
      let := hP.1.1
      Algebra.EssFiniteType P.ResidueField (P.ResidueField ⊗[A] B) ∧
      Algebra.FormallyUnramified P.ResidueField (P.ResidueField ⊗[A] B)) :
    (J.map (algebraMap A B)).IsRadical := by
  apply map_isRadical_of_projective_minimalPrimes J hJ
  intro P hP
  have := hP.1.1
  obtain ⟨_,_⟩ := h P hP
  exact map_prime_isRadical_of_unramified_generic_fibre P

/-- Every radical ideal remains radical in a finite projective étale algebra. -/
theorem map_isRadical_of_finite_projective_etale [Module.Projective A B] [Module.Finite A B]
    [Algebra.Etale A B] (J : Ideal A) (hJ : J.IsRadical) :
    (J.map (algebraMap A B)).IsRadical := by
  apply map_isRadical_of_projective_minimalPrimes J hJ
  intro P hP
  have := hP.1.1
  exact map_prime_isRadical_of_unramified_generic_fibre P

/-- An increasing tower preserves the initial marked ideal as soon as each
projective step preserves its old minimal primes. -/
theorem radical_union_of_projective_minimalPrimes {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (U : ℕ →o Subalgebra R K) [∀ i, Algebra (U i) (U (i+1))]
    [∀ i, IsScalarTower R (U i) (U (i+1))] [∀ i, Module.Projective (U i) (U (i+1))]
    (I : Ideal R) (h₀ : (I.map (algebraMap R (U 0))).IsRadical)
    (h : ∀ i, ∀ P ∈ (I.map (algebraMap R (U i))).minimalPrimes,
      (P.map (algebraMap (U i) (U (i+1)))).IsRadical) :
    (I.map (algebraMap R (StageUnion.ring U))).IsRadical := by
  apply map_isRadical_of_cofinal U I
  intro i
  refine ⟨i, le_rfl, ?_⟩
  induction i with
  | zero => exact h₀
  | succ i ih =>
    have H := map_isRadical_of_projective_minimalPrimes _ ih (h i)
    rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq R (U i) (U (i+1))] at H

end IdealEndpointUnion

namespace BalancedCover

variable {A : Type*} [CommRing A]

/-- The presented balanced repair preserves every radical ideal of the
old stage, even if its minimal primes meet. -/
theorem map_isRadical (p : ℕ) [Fact p.Prime] [CharP A p] (f : A) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hpm : ¬ p ∣ m) (hsum : p ∣ m + n)
    (J : Ideal A) (hJ : J.IsRadical) :
    (J.map (algebraMap A (FactorCover.Ring f m n))).IsRadical := by
  have : Nontrivial A := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  obtain ⟨_,_,_,_⟩ := finite_free_etale p f hm hn hpm hsum
  exact IdealEndpointUnion.map_isRadical_of_finite_projective_etale J hJ

end BalancedCover

/-- The shifted Artin–Schreier step preserves any radical marked ideal. -/
theorem artinSchreierStep_map_isRadical {A : Type*} [CommRing A] {p e : ℕ}
    [Fact p.Prime] [CharP A p] (he : 0 < e) (a : A) (J : Ideal A) (hJ : J.IsRadical) :
    (J.map (algebraMap A (AdjoinRoot (artinSchreierPolynomial (p ^ e) a)))).IsRadical := by
  obtain ⟨_,_,_,_⟩ := artinSchreierStep_finite_free_etale (p := p) he a
  exact IdealEndpointUnion.map_isRadical_of_finite_projective_etale J hJ

end HereditaryAtomicity.PrimeCounterexample

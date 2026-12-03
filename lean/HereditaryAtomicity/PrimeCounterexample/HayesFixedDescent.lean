import HereditaryAtomicity.PrimeCounterexample.HayesBaseChange
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Descent of fixed two-ended Hayes classes -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial

variable {k Ω : Type*} [Field k] [Field Ω]

/-- At the first degree where the two coefficient windows are disjoint they cover every
coefficient below the leading term, so a Hayes class has a unique monic representative. -/
theorem eq_of_hayesClass_eq_of_canonical_degree {l r : ℕ} {f g : k[X]}
    (hf : f.Monic) (hg : g.Monic) (hfd : f.natDegree = l + (r+1))
    (hgd : g.natDegree = l + (r+1)) (hfc : f.coeff 0 ≠ 0) (hgc : g.coeff 0 ≠ 0)
    (he : hayesClass l r f hf hfc = hayesClass l r g hg hgc) : f = g := by
  obtain ⟨ht, hb⟩ := (hayesClass_eq_iff_matches (by omega : l ≤ l + (r+1))
    g f hg hf hgd hfd hgc hfc).mp he
  ext n
  by_cases hlo : n < r+1
  · exact hb ⟨n, hlo⟩
  by_cases hhi : n < l + (r+1)
  · let j : Fin l := ⟨l + (r+1) - (n+1), by omega⟩
    have hj : l + (r+1) - (j.val+1) = n := by dsimp [j]; omega
    simpa only [hj] using ht j
  by_cases heq : n = l + (r+1)
  · rw [heq]
    calc
      f.coeff (l + (r+1)) = (1 : k) := by simpa only [hfd] using hf.coeff_natDegree
      _ = _ := by simpa only [hgd] using hg.coeff_natDegree.symm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n),
      coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n)]

private theorem hayesClass_congr_poly {l r : ℕ} {f g : k[X]} {hf : f.Monic} {hg : g.Monic}
    {hfc : f.coeff 0 ≠ 0} {hgc : g.coeff 0 ≠ 0} (he : f = g) :
    hayesClass l r f hf hfc = hayesClass l r g hg hgc := by subst g; rfl

/-- If the coefficient field is precisely the fixed field of `φ`, the scalar-extended Hayes
classes are precisely the ones fixed by the induced endomorphism. -/
theorem range_hayesClassMap_eq_fixed (ι : k →+* Ω) (φ : Ω →+* Ω)
    (hφ : ∀ z : Ω, φ z = z ↔ z ∈ Set.range ι) (l r : ℕ) :
    Set.range (hayesClassMap ι l r) = {a | hayesClassMap φ l r a = a} := by
  ext a
  change (∃ b, hayesClassMap ι l r b = a) ↔ hayesClassMap φ l r a = a
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨f, hm, _, hc, hf⟩ := exists_monic_of_hayesClass (le_refl (l+(r+1))) b
    rw [← hf]
    simp only [hayesClassMap_class]
    apply hayesClass_congr_poly
    ext n
    simp only [coeff_map]
    exact (hφ _).mpr ⟨_, rfl⟩
  · intro hfix
    obtain ⟨f, hm, hd, hc, hf⟩ := exists_monic_of_hayesClass (le_refl (l+(r+1))) a
    have hmc : (f.map φ).coeff 0 ≠ 0 := by simpa only [coeff_map, ne_eq, map_eq_zero] using hc
    have he : f.map φ = f := by
      apply eq_of_hayesClass_eq_of_canonical_degree (hm.map φ) hm
        ((natDegree_map φ).trans hd) hd hmc hc
      rw [← hayesClassMap_class φ l r f hm hc, hf]
      exact hfix
    have hlift : f ∈ Polynomial.lifts ι := (lifts_iff_coeff_lifts f).mpr fun n =>
      (hφ _).mp (by simpa only [coeff_map] using congrArg (fun g : Ω[X] => g.coeff n) he)
    obtain ⟨g, rfl⟩ := (mem_lifts f).mp hlift
    have hgm : g.Monic := monic_map_iff.mp hm
    have hgc : g.coeff 0 ≠ 0 := by simpa only [coeff_map, ne_eq, map_eq_zero] using hc
    exact ⟨hayesClass l r g hgm hgc, (hayesClassMap_class ι l r g hgm hgc).trans hf⟩

/-- Count fixed classes over an arbitrary ambient field by descent to the coefficient field. -/
theorem natCard_fixed_hayesClassMap (ι : k →+* Ω) (φ : Ω →+* Ω)
    (hφ : ∀ z : Ω, φ z = z ↔ z ∈ Set.range ι) (l r : ℕ) :
    Nat.card {a : HayesClassGroup Ω l r // hayesClassMap φ l r a = a} =
      Nat.card (HayesClassGroup k l r) := by
  have he := Nat.card_congr (Equiv.ofInjective (hayesClassMap ι l r) (hayesClassMap_injective ι l r))
  rw [range_hayesClassMap_eq_fixed ι φ hφ l r] at he
  exact he.symm

/-- Over any extension of a finite field of order `q`, the roots of `X^q-X` are the scalars. -/
theorem pow_card_eq_self_iff_mem_range (k : Type*) [Field k] [Fintype k]
    {Ω : Type*} [Field Ω] [Algebra k Ω] (z : Ω) :
    z ^ Fintype.card k = z ↔ z ∈ Set.range (algebraMap k Ω) := by
  let P : k[X] := X ^ Fintype.card k - X
  have hs : (P.map (algebraMap k k)).Splits := (FiniteField.isSplittingField_sub k k).splits
  have himage : (algebraMap k Ω) '' P.rootSet k = P.rootSet Ω := hs.image_rootSet_algebraMap
  constructor
  · intro hz
    have hne : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card
    have hr : z ∈ P.rootSet Ω := (mem_rootSet_of_ne hne).mpr (by
      simp only [P, map_sub, map_pow, aeval_X, hz, sub_self])
    rw [← himage] at hr
    obtain ⟨x, _, hx⟩ := hr
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

/-- The classes over a finite field count the geometric classes fixed by its Frobenius. -/
theorem natCard_hayesClass_frobenius_fixed (k Ω : Type*) [Field k] [Fintype k] [Field Ω]
    [Algebra k Ω] (l r : ℕ) :
    Nat.card {a : HayesClassGroup Ω l r //
      hayesClassMap (FiniteField.frobeniusAlgHom k Ω).toRingHom l r a = a} =
      Nat.card (HayesClassGroup k l r) :=
  natCard_fixed_hayesClassMap (algebraMap k Ω) (FiniteField.frobeniusAlgHom k Ω).toRingHom
    (pow_card_eq_self_iff_mem_range k) l r

end HereditaryAtomicity.PrimeCounterexample

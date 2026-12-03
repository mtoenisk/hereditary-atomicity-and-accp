import HereditaryAtomicity.PrimeCounterexample.RadicialReturn

/-!
# Frobenius return in residue fields

Field-valued point separation descends to the residue field of every prime.
Clearing denominators gives an equation in the original rings, localized only
at the contraction of the prime.
-/

namespace HereditaryAtomicity.PrimeCounterexample

universe u v

variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]

/-- Separation of the values of `b` by the base ring forces a Frobenius
power of its residue in `κ(Q)` to lie in `κ(Q ∩ R)`. -/
theorem exists_pow_residue_of_field_points
    (p : ℕ) [Fact p.Prime] [CharP B p] (Q : Ideal B) [Q.IsPrime] (b : B)
    (h : ∀ (K : Type v) [Field K] (f g : B →+* K),
      f.comp (algebraMap R B) = g.comp (algebraMap R B) → f b = g b) :
    ∃ n : ℕ, (algebraMap B Q.ResidueField b) ^ p ^ n ∈ Set.range
      (Ideal.ResidueField.map (Q.comap (algebraMap R B)) Q (algebraMap R B) rfl) := by
  let P := Q.comap (algebraMap R B)
  let i := Ideal.ResidueField.map P Q (algebraMap R B) rfl
  let := i.toAlgebra
  have : CharP Q.ResidueField p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      simpa only [map_natCast, map_zero] using
        congrArg (algebraMap B Q.ResidueField) (CharP.cast_eq_zero B p))
  apply exists_pow_mem_range_of_faithfullyFlat_of_field_points (R := P.ResidueField) p
  intro K _ f g hfg
  apply h K (f.comp (algebraMap B Q.ResidueField)) (g.comp (algebraMap B Q.ResidueField))
  ext r
  have heq := DFunLike.congr_fun hfg (algebraMap R P.ResidueField r)
  change f (i (algebraMap R P.ResidueField r)) = g (i (algebraMap R P.ResidueField r)) at heq
  simpa [i] using heq

/-- At any prime of `B`, clear the denominator of the residue-field Frobenius
lift. The denominator avoids the contraction, including for nonclosed primes. -/
theorem exists_denominator_pow_sub_mem_prime_of_field_points
    (p : ℕ) [Fact p.Prime] [CharP B p] (Q : Ideal B) [Q.IsPrime] (b : B)
    (h : ∀ (K : Type v) [Field K] (f g : B →+* K),
      f.comp (algebraMap R B) = g.comp (algebraMap R B) → f b = g b) :
    ∃ (n : ℕ) (s t : R), s ∉ Q.comap (algebraMap R B) ∧
      algebraMap R B s * b ^ p ^ n - algebraMap R B t ∈ Q := by
  let P := Q.comap (algebraMap R B)
  let i := Ideal.ResidueField.map P Q (algebraMap R B) rfl
  obtain ⟨n, x, hx⟩ := exists_pow_residue_of_field_points p Q b h
  obtain ⟨num, den, hd, hfrac⟩ := IsFractionRing.div_surjective (R ⧸ P) x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective den
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective num
  have hs := nonZeroDivisors.ne_zero hd
  have hsm : s ∉ P := fun hs' => hs (Ideal.Quotient.eq_zero_iff_mem.mpr hs')
  refine ⟨n, s, t, hsm, (Ideal.algebraMap_residueField_eq_zero (I := Q)).mp ?_⟩
  change algebraMap R P.ResidueField t / algebraMap R P.ResidueField s = x at hfrac
  have hs' : algebraMap R P.ResidueField s ≠ 0 := fun eq =>
    hsm (Ideal.algebraMap_residueField_eq_zero.mp eq)
  have hclear := congrArg i ((div_eq_iff hs').mp hfrac)
  change i x = _ at hx
  simp only [map_mul, i, Ideal.ResidueField.map_algebraMap] at hclear
  rw [map_sub, map_mul, map_pow, sub_eq_zero]
  rw [mul_comm, ← hx]
  exact hclear.symm

end HereditaryAtomicity.PrimeCounterexample

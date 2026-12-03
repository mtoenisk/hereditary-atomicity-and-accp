import HereditaryAtomicity.PrimeCounterexample.NonnormalCoverParameter

/-! # Preserving prepared requests through the earlier covers of a finite batch -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open HereditaryAtomicity.CharP IntermediateField IsDedekindDomain
open scoped IntermediateField WithZero

/-- A separating root prepared just after the ordinary step remains
separating after any number of separable common-divisor covers, or
after separable extension of the constants. -/
theorem nonpower_after_separable_extension (p : ℕ) [Fact p.Prime] {K L : Type*}
    [Field K] [Field L] [CharP K p] [CharP L p] [Algebra K L] [Algebra.IsSeparable K L]
    {g : K} (hg : g ∉ pthPowers K p) : algebraMap K L g ∉ pthPowers L p := by
  rintro ⟨x,hx⟩
  change x^p=algebraMap K L g at hx
  have hB : K⟮x⟯ ≤ ⊥ := by
    rw [adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable' K L x p,hx]
    exact adjoin_simple_le_iff.mpr (IntermediateField.algebraMap_mem _ _)
  obtain ⟨c,hc⟩ := mem_bot.mp (hB (mem_adjoin_simple_self K x))
  exact hg ⟨c,(algebraMap K L).injective ((map_pow _ _ _).trans ((congrArg (·^p) hc).trans hx))⟩

/-- An old residue period works on every later normalized curve, since
any prime on its zero locus contracts to a nonzero old prime. This also
works for extension to the algebraic constant field. -/
theorem zeros_of_transported_parameters {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] (f : A →+* B) {T z H : A} (hT : T≠0)
    (h : ∀ P : HeightOneSpectrum A, T ∈ P.asIdeal → z ∈ P.asIdeal ∧ H-1 ∈ P.asIdeal)
    (Q : HeightOneSpectrum B) (hQ : f T ∈ Q.asIdeal) :
    f z ∈ Q.asIdeal ∧ f H-1 ∈ Q.asIdeal := by
  let q := Q.asIdeal.comap f
  have hTq : T ∈ q := hQ
  let P : HeightOneSpectrum A :=
    ⟨q,Ideal.comap_isPrime f Q.asIdeal,fun he => hT (show T ∈ (⊥ : Ideal A) from he ▸ hTq)⟩
  obtain ⟨hz,hH⟩ := h P hTq
  exact ⟨hz,by simpa only [map_sub,map_one] using (show f (H-1) ∈ Q.asIdeal from hH)⟩

/-- Both the firing test and its strict lower bound are unchanged when
a previous cover multiplies the discrete pole by its degree and the
normalized pole size is divided by the same degree. -/
theorem firing_pole_after_ramification {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰) (c : ℚ) {M : ℕ} (hM : 0<M)
    (hs : ∀ x : K,w (algebraMap K L x)=(v x)^M) (T : K) :
    c/M*(w (algebraMap K L T)).log=c*(v T).log := by
  rw [hs,WithZero.log_pow,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
  field_simp [show (M : ℚ)≠0 by exact_mod_cast hM.ne']

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

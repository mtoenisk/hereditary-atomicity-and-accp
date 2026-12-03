import HereditaryAtomicity.AffinePerfection.PerfectedDvrMark
import HereditaryAtomicity.CharTwoCounterexample.FactorCover
import HereditaryAtomicity.CharTwoCounterexample.FactorCoverBound
import HereditaryAtomicity.CharTwoCounterexample.OrdinaryCover
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Branches of the two-coordinate factorization cover

An odd pole order in the finite étale factor cover forces the full degree at infinity. The order
of the largest new affine function is attained by one of the coordinates.
-/

noncomputable section
namespace HereditaryAtomicity.CharTwoCounterexample.FactorCover

open Polynomial

theorem factorEliminant_separable {K : Type*} [Field K] [CharP K 2] {f : K} (hf : f ≠ 0)
    {m n : ℕ} (hm : Odd (m+1)) (hn : Odd (n+1)) : (factorEliminant f m n).Separable := by
  have heven : Even (m+n+2) := by convert hm.add_odd hn using 1; omega
  have hcast0 : ((m+n+2 : ℕ) : K) = 0 :=
    natCast_eq_zero_of_even_of_two_eq_zero heven CharTwo.two_eq_zero
  have hcast1 : ((n+1 : ℕ) : K) = 1 :=
    natCast_eq_one_of_odd_of_two_eq_zero hn CharTwo.two_eq_zero
  have hd : derivative (factorEliminant f m n) = X^n := by
    rw [factorEliminant, derivative_add, derivative_sub, derivative_C,
      derivative_X_pow, derivative_X_pow, hcast0, hcast1]
    simp [CharTwo.sub_eq_add]
  rw [separable_def, hd]
  apply IsCoprime.pow_right
  apply IsCoprime.symm
  apply irreducible_X.coprime_iff_not_dvd.mpr
  rw [X_dvd_iff]
  simp [factorEliminant, coeff_X_pow, -map_pow, hf]

/-- Select a concrete finite separable extension and both coordinates inside a fixed algebraic closure. -/
theorem exists_factor_branch (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [CharP K 2] {f : K} (hf : f ≠ 0) {m n : ℕ} (hm : Odd (m+1)) (hn : Odd (n+1)) :
    ∃ E : IntermediateField K Ω,
      FiniteDimensional K E ∧ Algebra.IsSeparable K E ∧ Module.finrank K E ≤ m+n+2 ∧
      ∃ b c : E, b*c = algebraMap K E f ∧ b^(m+1) + c^(n+1) = 1 ∧
        IntermediateField.adjoin K {(b : Ω)} = E ∧ Algebra.adjoin K ({b,c} : Set E) = ⊤ := by
  let p := factorEliminant f m n
  have hdeg : p.natDegree = m+n+2 := factorEliminant_natDegree f m n
  have hp : p ≠ 0 := fun h => by simp [h] at hdeg
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω p (by
    rw [degree_eq_natDegree hp, hdeg]; exact_mod_cast (show m+n+2 ≠ 0 by omega))
  have hxint : IsIntegral K x := IsAlgebraic.isIntegral ⟨p,hp,hx⟩
  have hdvd := minpoly.dvd K x hx
  let E := IntermediateField.adjoin K {x}
  let b : E := ⟨x, IntermediateField.subset_adjoin K {x} (by simp)⟩
  have heq : b^(m+n+2) - b^(n+1) + (algebraMap K E f)^(n+1) = 0 := by
    apply Subtype.ext
    change x^(m+n+2) - x^(n+1) + (algebraMap K Ω f)^(n+1) = 0
    simpa [p,factorEliminant] using hx
  have hb : b ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : m+n+2 ≠ 0),zero_pow (by omega : n+1 ≠ 0),
      sub_zero,zero_add] at heq
    exact (pow_ne_zero _ ((map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hf)) heq
  let c := algebraMap K E f / b
  have hbc : b*c = algebraMap K E f := by dsimp [c]; field_simp
  have hrel : b^(m+1)+c^(n+1)=1 := by
    apply mul_left_cancel₀ (pow_ne_zero (n+1) hb)
    have hpow : b^(n+1)*c^(n+1) = (algebraMap K E f)^(n+1) := by rw [←mul_pow,hbc]
    rw [show m+n+2 = (n+1)+(m+1) by omega,pow_add] at heq
    linear_combination (norm := ring_nf) heq + hpow
  refine ⟨E,IntermediateField.adjoin.finiteDimensional hxint,?_,?_,b,c,hbc,hrel,rfl,?_⟩
  · exact (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K Ω).2
      ((factorEliminant_separable hf hm hn).of_dvd hdvd)
  · calc
      Module.finrank K E = _ := IntermediateField.adjoin.finrank hxint
      _ ≤ p.natDegree := natDegree_le_of_dvd hdvd hp
      _ = _ := hdeg
  · apply top_unique
    have htop : Algebra.adjoin K ({b} : Set E) = ⊤ :=
      (IntermediateField.adjoin.powerBasis hxint).adjoin_gen_eq_top
    rw [← htop]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

open IsDedekindDomain

section Prolongation

variable (A K E : Type*) [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field E] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]

include K

omit [IsDedekindDomain A] [FiniteDimensional K E] [Algebra.IsSeparable K E] in
private theorem faithful_field : FaithfulSMul A E := by
  apply (faithfulSMul_iff_algebraMap_injective ..).mpr
  rw [IsScalarTower.algebraMap_eq A K E]
  exact (algebraMap K E).injective.comp (IsFractionRing.injective A K)

/-- The actual integral closure is Dedekind and finite flat, has the specified
fraction field, and has the degree of that field extension. -/
theorem integralClosure_finiteFlat_degree :
    let B := integralClosure A E
    IsDedekindDomain B ∧ Module.Finite A B ∧ Module.Flat A B ∧ IsFractionRing B E ∧
      Module.finrank A B = Module.finrank K E := by
  let B := integralClosure A E
  let : FaithfulSMul A E := faithful_field A K E
  let : Module.IsTorsionFree A E := inferInstance
  let : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A E
  let : IsFractionRing B E := IsIntegralClosure.isFractionRing_of_finite_extension A K E B
  exact ⟨integralClosure.isDedekindDomain A K E, IsIntegralClosure.finite A K E B,
    inferInstance, inferInstance, (IsFractionRing.finrank_eq A K B E).symm⟩

/-- Every height-one place has a height-one prolongation to the integral closure,
and only finitely many primes lie above it. -/
theorem exists_heightOne_liesOver (p : HeightOneSpectrum A) :
    (∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver p.asIdeal) ∧
      (p.asIdeal.primesOver (integralClosure A E)).Finite := by
  let B := integralClosure A E
  let : FaithfulSMul A E := faithful_field A K E
  let : FaithfulSMul A B := by
    apply (faithfulSMul_iff_algebraMap_injective ..).mpr
    intro x y h
    apply FaithfulSMul.algebraMap_injective A E
    simpa only [← IsScalarTower.algebraMap_apply A B E] using congrArg (algebraMap B E) h
  let : IsDedekindDomain B := integralClosure.isDedekindDomain A K E
  obtain ⟨w, hmax, hw⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) p.asIdeal
  exact ⟨⟨⟨w, hmax.isPrime, Ideal.ne_bot_of_mem_primesOver p.ne_bot ⟨hmax.isPrime, hw⟩⟩, hw⟩,
    IsDedekindDomain.primesOver_finite p.asIdeal B⟩

end Prolongation

/-- At a branch over a pole, the denominator in the first coordinate order
divides the actual ideal-theoretic ramification index. -/
theorem degree_dvd_factor_ramificationIdx {A K F S : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing S] [IsDedekindDomain S] [Algebra A S]
    [Module.Finite A S] [Module.IsTorsionFree A S] [Field K] [Field F] [Algebra K F]
    [Algebra A K] [IsFractionRing A K] [Algebra A F] [IsScalarTower A K F]
    [Algebra S F] [IsFractionRing S F] [IsScalarTower A S F]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum S) [w.asIdeal.LiesOver v.asIdeal]
    {f : K} {b c : F} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hprod : b * c = algebraMap K F f) (hrel : b^m + c^n = 1)
    (hp : 1 < v.valuation K f)
    (hcop : (m+n).Coprime (n * (WithZero.log (v.valuation K f)).natAbs)) :
    m+n ∣ w.asIdeal.ramificationIdx A := by
  have hw : 1 < w.valuation F (b*c) := by
    rw [hprod, ← v.valuation_liesOver F w f,
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]
    exact one_lt_pow₀ hp (w.asIdeal.ramificationIdx_pos A).ne'
  apply OrdinaryCover.dvd_ramificationIdx_of_coprime_pole_order (t := b) (e := f^n) v w
  · simpa only [map_pow, WithZero.log_pow, Int.nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
      using hcop
  · simpa only [hprod, map_pow] using (pole_values (w.valuation F) hm hn hrel hw).2.2.1

/-- At full reduced denominator one branch consumes the entire extension
degree, and its residue field degree is one. -/
theorem totally_ramified_factor_fibre {A K F S : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing S] [IsDedekindDomain S] [Algebra A S]
    [Module.Finite A S] [Module.Flat A S] [Module.IsTorsionFree A S]
    [Field K] [Field F] [Algebra K F]
    [Algebra A K] [IsFractionRing A K] [Algebra A F] [IsScalarTower A K F]
    [Algebra S F] [IsFractionRing S F] [IsScalarTower A S F]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum S) [w.asIdeal.LiesOver v.asIdeal]
    [Fintype (v.asIdeal.primesOver S)]
    {f : K} {b c : F} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hprod : b * c = algebraMap K F f) (hrel : b^m + c^n = 1)
    (hp : 1 < v.valuation K f)
    (hcop : (m+n).Coprime (n * (WithZero.log (v.valuation K f)).natAbs))
    (hdeg : Module.finrank A S ≤ m + n) :
    w.asIdeal.ramificationIdx A = m+n ∧ w.asIdeal.inertiaDeg A = 1 ∧
      Module.finrank A S = m+n ∧ ∀ p ∈ v.asIdeal.primesOver S, p = w.asIdeal := by
  let W : v.asIdeal.primesOver S := ⟨w.asIdeal, w.isPrime, inferInstance⟩
  obtain ⟨he, hf, hr, hu⟩ := OrdinaryCover.totally_ramified_of_index_dvd_and_rank_le
    v.asIdeal W (degree_dvd_factor_ramificationIdx v w hm hn hprod hrel hp hcop) hdeg
  exact ⟨he, hf, hr, fun p hp => congrArg Subtype.val (hu ⟨p, hp⟩)⟩

/-- Evaluation in a field generated by the two coordinates is surjective. -/
theorem lift_surjective_of_generates {K E : Type*} [Field K] [Field E] [Algebra K E]
    {f : K} {b c : E} {m n : ℕ}
    (hbc : b*c = algebraMap K E f) (hrel : b^m+c^n=1)
    (hgen : Algebra.adjoin K ({b,c} : Set E) = ⊤) :
    Function.Surjective (lift f m n b c hbc hrel) := by
  let φ := lift f m n b c hbc hrel
  have htop : ⊤ ≤ φ.range := by
    rw [← hgen]
    apply Algebra.adjoin_le
    rintro z (rfl | hz)
    · exact ⟨B f m n, lift_B ..⟩
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact ⟨C f m n, lift_C ..⟩
  exact fun z => htop (show z ∈ (⊤ : Subalgebra K E) from trivial)

/-- A branch attaining the whole degree identifies the generic affine cover with its field. -/
def equivOfFullDegree {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] {f : K} {b c : E} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hbc : b*c = algebraMap K E f) (hrel : b^m+c^n=1)
    (hgen : Algebra.adjoin K ({b,c} : Set E) = ⊤) (hdim : Module.finrank K E = m+n) :
    Ring f m n ≃ₐ[K] E := by
  let φ := lift f m n b c hbc hrel
  have hs := lift_surjective_of_generates hbc hrel hgen
  let := finite f m n hm hn
  have hrs : Module.finrank K (Ring f m n) = Module.finrank K E :=
    (free_and_finrank f hm hn).2.trans hdim.symm
  exact AlgEquiv.ofBijective φ
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap) hrs).mpr hs, hs⟩

/-- An index lower bound in the *actual* integral closure rules out all other
prolongations and identifies the extension degree, even before the dimension
or the number of prolongations has been computed. -/
theorem full_degree_of_indices {A K E : Type*}
    [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field E] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (v : HeightOneSpectrum A) {M : ℕ}
    (hidx : ∀ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal →
      M ∣ w.asIdeal.ramificationIdx A) (hdim : Module.finrank K E ≤ M) :
    Module.finrank K E = M ∧
      ∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal ∧
        w.asIdeal.ramificationIdx A = M ∧ w.asIdeal.inertiaDeg A = 1 ∧
        ∀ p ∈ v.asIdeal.primesOver (integralClosure A E), p = w.asIdeal := by
  classical
  let S := integralClosure A E
  let : FaithfulSMul A E := faithful_field A K E
  let : Module.IsTorsionFree A S := IsIntegralClosure.isTorsionFree A E
  obtain ⟨hDed, hfinite, hflat, hFrac, hr⟩ := integralClosure_finiteFlat_degree A K E
  let : IsDedekindDomain S := hDed
  let : Module.Finite A S := hfinite
  let : Module.Flat A S := hflat
  let : IsFractionRing S E := hFrac
  obtain ⟨⟨w, hwo⟩, hfin⟩ := exists_heightOne_liesOver A K E v
  let : w.asIdeal.LiesOver v.asIdeal := hwo
  let : Fintype (v.asIdeal.primesOver S) := hfin.fintype
  let W : v.asIdeal.primesOver S := ⟨w.asIdeal, w.isPrime, hwo⟩
  obtain ⟨he, hf, hd, hu⟩ := OrdinaryCover.totally_ramified_of_index_dvd_and_rank_le
    v.asIdeal W (hidx w hwo) (hr.le.trans hdim)
  exact ⟨hr.symm.trans hd, w, hwo, he, hf, fun p h => congrArg Subtype.val (hu ⟨p, h⟩)⟩

/-- For any finite separable field containing the two generating coordinates
within the rank bound, a pole with coprime denominator has a unique
prolongation, which is totally ramified and attains the full field degree. -/
theorem full_degree_at_pole {A K E : Type*}
    [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field E] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (v : HeightOneSpectrum A) {f : K} {b c : E} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hprod : b*c = algebraMap K E f) (hrel : b^m + c^n = 1)
    (hp : 1 < v.valuation K f)
    (hcop : (m+n).Coprime (n * (WithZero.log (v.valuation K f)).natAbs))
    (hdim : Module.finrank K E ≤ m+n) :
    Module.finrank K E = m+n ∧
      ∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal ∧
        w.asIdeal.ramificationIdx A = m+n ∧ w.asIdeal.inertiaDeg A = 1 ∧
        ∀ p ∈ v.asIdeal.primesOver (integralClosure A E), p = w.asIdeal := by
  apply full_degree_of_indices (K := K) (E := E) v (hdim := hdim)
  intro w hwo
  let : FaithfulSMul A E := faithful_field A K E
  let : Module.IsTorsionFree A (integralClosure A E) := IsIntegralClosure.isTorsionFree A E
  obtain ⟨hDed, hfinite, _, hFrac, _⟩ := integralClosure_finiteFlat_degree A K E
  let : IsDedekindDomain (integralClosure A E) := hDed
  let : Module.Finite A (integralClosure A E) := hfinite
  let : IsFractionRing (integralClosure A E) E := hFrac
  let : w.asIdeal.LiesOver v.asIdeal := hwo
  exact degree_dvd_factor_ramificationIdx v w hm hn hprod hrel hp hcop

/-- Construct the generic factorization field from the ramification index at the
old pole. The hypothesis can be verified separately in each pole-order parity. -/
theorem exists_branch_of_indices {A K Ω : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [CharP K 2] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (v : HeightOneSpectrum A) {f : K} {m n : ℕ} (hm : Odd m) (hn : Odd n) (hf : f ≠ 0)
    (hi : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E] [Algebra.IsSeparable K E]
      (b c : E), b*c = algebraMap K E f → b^m + c^n = 1 →
      (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
       ∀ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal →
         m+n ∣ w.asIdeal.ramificationIdx A)) :
    ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = m+n ∧
      Nonempty (Ring f m n ≃ₐ[K] E) ∧
      (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
       ∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal ∧
         w.asIdeal.ramificationIdx A = m+n ∧ w.asIdeal.inertiaDeg A = 1 ∧
         ∀ p ∈ v.asIdeal.primesOver (integralClosure A E), p = w.asIdeal) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.pos.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.pos.ne'
  obtain ⟨E, hfinite, hsep, hdeg, b, c, hbc, hrel, _, hgen⟩ :=
    exists_factor_branch K Ω hf hm hn
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional K E := hfinite
  let : Algebra.IsSeparable K E := hsep
  obtain ⟨hr, hw⟩ := full_degree_of_indices (K := K) (E := E) v (hi E b c hbc hrel) (by omega)
  exact ⟨E, hsep, hr, ⟨equivOfFullDegree hm.pos hn.pos hbc hrel hgen hr⟩, hw⟩

/-- The generic cover of a field in characteristic two, with the full
denominator at a specified old pole, is a field. Its unique prolongation
at that pole is totally ramified with the original residue field degree one. -/
theorem exists_full_degree_branch {A K Ω : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [CharP K 2] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (v : HeightOneSpectrum A) {f : K} {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (hp : 1 < v.valuation K f)
    (hcop : (m+n).Coprime (n * (WithZero.log (v.valuation K f)).natAbs)) :
    ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = m+n ∧
      Nonempty (Ring f m n ≃ₐ[K] E) ∧
      (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
       ∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal ∧
         w.asIdeal.ramificationIdx A = m+n ∧ w.asIdeal.inertiaDeg A = 1 ∧
         ∀ p ∈ v.asIdeal.primesOver (integralClosure A E), p = w.asIdeal) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.pos.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.pos.ne'
  have hf : f ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨E, hfinite, hsep, hdeg, b, c, hbc, hrel, _, hgen⟩ :=
    exists_factor_branch K Ω hf hm hn
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional K E := hfinite
  let : Algebra.IsSeparable K E := hsep
  obtain ⟨hr, hw⟩ := full_degree_at_pole (K := K) (E := E) v hm.pos hn.pos hbc hrel hp hcop (by omega)
  exact ⟨E, hsep, hr, ⟨equivOfFullDegree hm.pos hn.pos hbc hrel hgen hr⟩, hw⟩

/-- Apply the full-degree theorem to the exponents of the finite étale factor cover. -/
theorem exists_odd_prime_branch {A K Ω : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [CharP K 2] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (v : HeightOneSpectrum A) {f : K} (hpole : 1 < v.valuation K f)
    (L : ℕ) (hprime : L.Prime) (hL : 3 < L)
    (hodd : Odd (WithZero.log (v.valuation K f)).natAbs)
    (hlt : (WithZero.log (v.valuation K f)).natAbs < L) :
    ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = 2*L ∧
      Nonempty (Ring f (L-2) (L+2) ≃ₐ[K] E) ∧
      (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
       ∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal ∧
         w.asIdeal.ramificationIdx A = 2*L ∧ w.asIdeal.inertiaDeg A = 1 ∧
         ∀ p ∈ v.asIdeal.primesOver (integralClosure A E), p = w.asIdeal) := by
  have hdeg : L-2 + (L+2) = 2*L := by omega
  have hpodd := hprime.odd_of_ne_two (by omega)
  have hm : Odd (L-2) := by
    obtain ⟨d, hd⟩ := hpodd
    exact ⟨d-1, by omega⟩
  have hn : Odd (L+2) := hpodd.add_even (by decide : Even 2)
  have hcop := (coprime_odd_pole_denominator hprime hL hodd hlt).symm
  rw [← hdeg] at hcop
  simpa only [hdeg] using exists_full_degree_branch (Ω := Ω) v hm hn hpole hcop

/-- At an odd-pole branch, the greatest additive order among the new affine
functions is attained by one of the two coordinates. The coefficient bound
is imposed on the old affine ring, with integrality of orders on its field. -/
theorem odd_greatest_new_order {A K E : Type*} [CommRing A] [Field K] [Field E]
    [Algebra A K] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ a : K, a ≠ 0 → ∃ d : ℤ, w (algebraMap K E a) = ↑(d : ℚ))
    (haffine : ∀ a : A, algebraMap A E a ≠ 0 → w (algebraMap A E a) ≤ 0)
    (f : A) (m n : ℕ) (φ : Ring f (m+1) (n+1) →ₐ[A] E) {t : ℚ} {d q : ℤ}
    (hf : w (algebraMap A E f) = ↑(d : ℚ))
    (hb : w (φ (B f (m+1) (n+1))) = ↑t) (htneg : t < 0) (hcneg : (d : ℚ) - t < 0)
    (hcop : Int.gcd ((m+n+2 : ℕ) : ℤ) q = 1)
    (ht : ((m+n+2 : ℕ) : ℚ) * t = q) :
    IsGreatest (w '' (Set.range φ \ Set.range (algebraMap A E))) (↑(max t (d - t)) : WithTop ℚ) := by
  classical
  let b := B f (m+1) (n+1)
  let c := C f (m+1) (n+1)
  have hbc : φ b * φ c = algebraMap A E f := by rw [← map_mul, mul_coordinates, φ.commutes]
  have hprod : w (φ b * φ c) = ↑(d : ℚ) := hbc ▸ hf
  have hcne : φ c ≠ 0 := by
    intro h
    simp [h, w.map_zero] at hprod
  obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr hcne)
  have hc : w (φ c) = ↑((d : ℚ) - t) := by
    rw [w.map_mul, hb, ← hy, ← WithTop.coe_add, WithTop.coe_inj] at hprod
    rw [← hy]
    congr 1
    linarith
  have htnew (z : ℤ) : (z : ℚ) ≠ t := by
    have h := separated_rational_classes (i := (0 : ℤ)) (j := 1) hcop ht
      (by decide) (by simp) z 0
    simpa using h
  have old_order {x : E} (hx : x ≠ 0) (hmem : x ∈ Set.range (algebraMap A E)) :
      ∃ z : ℤ, w x = ↑(z : ℚ) := by
    obtain ⟨a, rfl⟩ := hmem
    rw [IsScalarTower.algebraMap_apply A K E] at hx ⊢
    exact hold _ (fun he => hx (by rw [he, map_zero]))
  have hbnew : φ b ∉ Set.range (algebraMap A E) := by
    intro h
    obtain ⟨z, hz⟩ := old_order (w.ne_top_iff.mp (hb.symm ▸ WithTop.coe_ne_top)) h
    exact htnew z (WithTop.coe_inj.mp (hz.symm.trans hb))
  have hcnew : φ c ∉ Set.range (algebraMap A E) := by
    intro h
    obtain ⟨z, hz⟩ := old_order hcne h
    have he := WithTop.coe_inj.mp (hz.symm.trans hc)
    apply htnew (d-z)
    push_cast
    linarith
  refine ⟨?_, ?_⟩
  · rcases le_total t ((d : ℚ) - t) with h | h
    · exact ⟨φ c, ⟨⟨c, rfl⟩, hcnew⟩, by simpa only [max_eq_right h] using hc⟩
    · exact ⟨φ b, ⟨⟨b, rfl⟩, hbnew⟩, by simpa only [max_eq_left h] using hb⟩
  · rintro _ ⟨x, ⟨⟨v, rfl⟩, hnew⟩, rfl⟩
    have hspan := span_powers f b c m n (mul_coordinates ..) (add_powers ..) (adjoin_coordinates ..)
    have hv : v ∈ Submodule.span A (Set.range (powers b c m n)) := by rw [hspan]; trivial
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hv
    let u := powers (φ b) (φ c) m n
    let gE := fun i => algebraMap A E (g i)
    have hsum : ∑ i, gE i * u i = φ v := by
      rw [← hg, map_sum]
      apply Finset.sum_congr rfl
      rintro (i|j) _ <;> simp [Algebra.smul_def, gE, u, powers]
    let iz : Fin (m+2) ⊕ Fin n := .inl 0
    obtain ⟨i, hnonconst, hcoeff⟩ : ∃ i, i ≠ iz ∧ gE i ≠ 0 := by
      by_contra! hall
      apply hnew
      refine ⟨g iz, ?_⟩
      rw [← hsum, Finset.sum_eq_single iz]
      · simp [u, iz, gE, powers]
      · intro j _ hj
        simp [hall j hj]
      · simp
    have hequiv (j) : algebraMap A K (g j) • u j = gE j * u j := by
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply A K E]
    have heq := (odd_branch_basis w hold (φ b) (φ c) m n hprod hb hcop ht).2
      Finset.univ ⟨i, Finset.mem_univ i⟩ (fun j => algebraMap A K (g j))
    have hle := Finset.univ.inf'_le (fun j => w (algebraMap A K (g j) • u j)) (Finset.mem_univ i)
    change w (∑ j, algebraMap A K (g j) • u j) = _ at heq
    rw [← heq] at hle
    simp_rw [hequiv] at hle
    rw [hsum, w.map_mul] at hle
    have hbound : w (u i) ≤ ↑(max t ((d : ℚ) - t)) := by
      rcases i with i | j
      · have hpos : 0 < i.val := by
          by_contra! hi
          exact hnonconst (congrArg Sum.inl (Fin.ext (by simpa only [Fin.val_zero] using Nat.eq_zero_of_le_zero hi)))
        change w (φ b ^ i.val) ≤ _
        rw [w.map_pow, hb, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
        apply le_trans _ (le_max_left _ _)
        calc (i.val : ℚ) * t ≤ 1 * t := mul_le_mul_of_nonpos_right (by exact_mod_cast hpos) htneg.le
             _ = t := one_mul _
      · change w (φ c ^ (j.val + 1)) ≤ _
        rw [w.map_pow, hc, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
        apply le_trans _ (le_max_right _ _)
        calc ((j.val + 1 : ℕ) : ℚ) * ((d : ℚ) - t) ≤ 1 * ((d : ℚ) - t) :=
                mul_le_mul_of_nonpos_right (by exact_mod_cast (show 1 ≤ j.val+1 by omega)) hcneg.le
             _ = _ := one_mul _
    calc
      _ ≤ w (gE i) + w (u i) := hle
      _ ≤ 0 + w (u i) := add_le_add_left (haffine _ hcoeff) _
      _ ≤ _ := by rw [zero_add]; exact hbound
/-- For the prime exponents of the factor cover, an odd pole of order H forces the
greatest additive order of any new affine function to be -(L-2)H/(2L).
This applies to any image over any extension valuation at that pole. -/
theorem odd_prime_greatest_new_order {A K E : Type*} [CommRing A] [Field K] [Field E]
    [Algebra A K] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ a : K, a ≠ 0 → ∃ d : ℤ, w (algebraMap K E a) = ↑(d : ℚ))
    (haffine : ∀ a : A, algebraMap A E a ≠ 0 → w (algebraMap A E a) ≤ 0)
    (f : A) (L H : ℕ) (hp : L.Prime) (hL : 3 < L) (hH : H < L) (hodd : Odd H)
    (φ : Ring f (L-2) (L+2) →ₐ[A] E) (hf : w (algebraMap A E f) = ↑(-(H : ℚ))) :
    IsGreatest (w '' (Set.range φ \ Set.range (algebraMap A E)))
      (↑(-((L : ℚ)-2)*H/(2*L)) : WithTop ℚ) := by
  have hgcd := Int.isCoprime_iff_gcd_eq_one.mp (odd_cover_coprime hp (by omega) hodd hH)
  obtain ⟨l, rfl⟩ : ∃ l, L = l+3 := ⟨L-3, by omega⟩
  change Ring f (l+1) (l+5) →ₐ[A] E at φ
  have hHpos : 0 < H := hodd.pos
  let b := B f (l+1) (l+5)
  let c := C f (l+1) (l+5)
  have hbc : φ b * φ c = algebraMap A E f := by rw [← map_mul, mul_coordinates, φ.commutes]
  have hadd : φ b ^ (l+1) + φ c ^ (l+5) = 1 := by rw [← map_pow, ← map_pow, ← map_add, add_powers, map_one]
  obtain ⟨hb, _⟩ := factor_orders w (by omega) (by omega) hadd
    (by exact neg_neg_of_pos (by exact_mod_cast hHpos)) (hbc ▸ hf)
  let t : ℚ := ((l : ℚ) + 5) * (-H) / (2*(l+3))
  have htden : (0 : ℚ) < 2 * (l+3) := by positivity
  have htneg : t < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
    (by exact neg_neg_of_pos (by exact_mod_cast hHpos))) htden
  have hcneg : -(H : ℚ) - t < 0 := by
    dsimp [t]
    rw [sub_neg, lt_div_iff₀ htden]
    nlinarith only [show 0 < (H : ℚ) by exact_mod_cast hHpos, mul_nonneg (show 0 ≤ (l : ℚ) by positivity) (show 0 ≤ (H : ℚ) by positivity)]
  have hb' : w (φ b) = ↑t := by
    convert hb using 1
    push_cast
    dsimp [t]
    congr 2
    ring
  have ht : (((l + (l+4) + 2 : ℕ) : ℚ) * t) = -(((l+5 : ℕ)*H : ℕ) : ℤ) := by
    dsimp [t]
    push_cast
    field_simp
    ring
  have hv := odd_greatest_new_order w hold haffine f l (l+4) φ
    (d := -(H : ℤ)) (q := -(((l+5 : ℕ)*H : ℕ) : ℤ)) (by simpa using hf) hb' htneg
    (by simpa using hcneg) (by convert hgcd using 2; omega) ht
  convert hv using 2
  rw [max_eq_right]
  · push_cast
    dsimp [t]
    field_simp
    ring
  · push_cast
    dsimp [t]
    rw [le_sub_iff_add_le]
    rw [← add_div, div_le_iff₀ htden]
    nlinarith only [show 0 ≤ (H : ℚ) by positivity]

private def divideInteger (e : ℕ) : ℤ →+ ℚ where
  toFun z := (z : ℚ) / e
  map_zero' := by simp
  map_add' a b := by simp [add_div]

/-- The additive order on the upper field in the discrete units of the lower field. -/
def normalizedBranchOrder (A E : Type*) {B : Type*} [CommRing A] [CommRing B]
    [IsDedekindDomain B] [Algebra A B] [Field E] [Algebra B E] [IsFractionRing B E]
    (w : HeightOneSpectrum B) : AddValuation E (WithTop ℚ) :=
  (AffinePerfection.integerAdditiveOrder (w.valuation E)).map
    (divideInteger (w.asIdeal.ramificationIdx A)).withTopMap rfl
    (Monotone.withTop_map (by
      intro a b hab
      exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)))

theorem normalizedBranchOrder_apply {A E B : Type*} [CommRing A] [CommRing B]
    [IsDedekindDomain B] [Algebra A B] [Field E] [Algebra B E] [IsFractionRing B E]
    (w : HeightOneSpectrum B) {x : E} (hx : x ≠ 0) :
    normalizedBranchOrder A E w x =
      (↑(-((WithZero.log (w.valuation E x) : ℤ) : ℚ) / w.asIdeal.ramificationIdx A) : WithTop ℚ) := by
  classical
  have hv : AffinePerfection.integerAdditiveOrder (w.valuation E) x =
      (↑(-WithZero.log (w.valuation E x)) : WithTop ℤ) := by
    change (if x = 0 then (⊤ : WithTop ℤ) else _) = _
    rw [ite_eq_right hx]
  change WithTop.map (divideInteger (w.asIdeal.ramificationIdx A))
    (AffinePerfection.integerAdditiveOrder (w.valuation E) x) = _
  rw [hv]
  change (↑(((-WithZero.log (w.valuation E x) : ℤ) : ℚ) / w.asIdeal.ramificationIdx A) : WithTop ℚ) = _
  simp

/-- Every finite value lies in the upper discrete group scaled by the ramification index. -/
theorem normalizedBranchOrder_grid {A E B : Type*} [CommRing A] [CommRing B]
    [IsDedekindDomain B] [Algebra A B] [Module.Finite A B] [Field E]
    [Algebra B E] [IsFractionRing B E] (w : HeightOneSpectrum B) (x : E) (r : ℚ)
    (hx : normalizedBranchOrder A E w x = ↑r) :
    ∃ z : ℤ, r * w.asIdeal.ramificationIdx A = (z : ℚ) := by
  have hx0 := (normalizedBranchOrder A E w).ne_top_iff.mp (hx.symm ▸ WithTop.coe_ne_top)
  rw [normalizedBranchOrder_apply w hx0, WithTop.coe_inj] at hx
  refine ⟨-WithZero.log (w.valuation E x), ?_⟩
  have he := w.asIdeal.ramificationIdx_pos A
  rw [← hx, div_mul_cancel₀ _ (by exact_mod_cast he.ne')]
  simp

/-- On the lower fraction field the normalized upper order is the original
discrete order, expressed by the negative logarithm of its multiplicative valuation. -/
theorem normalizedBranchOrder_restrict {A B K E : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]
    [Field K] [Field E] [Algebra K E] [Algebra A K] [IsFractionRing A K]
    [Algebra A E] [IsScalarTower A K E] [Algebra B E] [IsFractionRing B E] [IsScalarTower A B E]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
    {x : K} (hx : x ≠ 0) :
    normalizedBranchOrder A E w (algebraMap K E x) =
        (↑((-WithZero.log (v.valuation K x) : ℤ) : ℚ) : WithTop ℚ) := by
  rw [normalizedBranchOrder_apply w ((map_ne_zero (algebraMap K E)).mpr hx),
    ← v.valuation_liesOver E w x, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot,
    Int.nsmul_eq_mul]
  congr 1
  push_cast
  field_simp [(w.asIdeal.ramificationIdx_pos A).ne']

/-- Attained least new size using the actual valuation at a prime of the
normalization, in units of the old discrete order. -/
theorem odd_new_order_at_prime {V W A K E : Type*}
    [CommRing V] [IsDedekindDomain V] [CommRing W] [IsDedekindDomain W]
    [Algebra V W] [Module.Finite V W] [Module.IsTorsionFree V W]
    [Field K] [Field E] [Algebra K E] [Algebra V K] [IsFractionRing V K]
    [Algebra V E] [IsScalarTower V K E] [Algebra W E] [IsFractionRing W E] [IsScalarTower V W E]
    [CommRing A] [Algebra A K] [Algebra A E] [IsScalarTower A K E]
    (v : HeightOneSpectrum V) (w : HeightOneSpectrum W) [w.asIdeal.LiesOver v.asIdeal]
    (haff : ∀ a : A, algebraMap A K a ≠ 0 → 0 ≤ WithZero.log (v.valuation K (algebraMap A K a)))
    (f : A) (L H : ℕ) (hp : L.Prime) (hL : 3 < L) (hH : H < L) (hodd : Odd H)
    (hf : WithZero.log (v.valuation K (algebraMap A K f)) = (H : ℤ))
    (φ : Ring f (L-2) (L+2) →ₐ[A] E) :
    IsGreatest (normalizedBranchOrder V E w '' (Set.range φ \ Set.range (algebraMap A E)))
      (↑(-((L : ℚ)-2)*H/(2*L)) : WithTop ℚ) := by
  have hf0 : algebraMap A K f ≠ 0 := by
    intro h
    simp [h] at hf
    have := hodd.pos
    omega
  refine odd_prime_greatest_new_order (K := K) (normalizedBranchOrder V E w) ?_ ?_ f L H hp hL hH hodd φ ?_
  · intro x hx
    exact ⟨_, normalizedBranchOrder_restrict v w hx⟩
  · intro x hx
    have hx0 : algebraMap A K x ≠ 0 := by
      intro hh
      apply hx
      rw [IsScalarTower.algebraMap_apply A K E, hh, map_zero]
    rw [IsScalarTower.algebraMap_apply A K E, normalizedBranchOrder_restrict v w hx0]
    apply WithTop.coe_le_coe.mpr
    exact_mod_cast neg_nonpos.mpr (haff x hx0)
  · rw [IsScalarTower.algebraMap_apply A K E, normalizedBranchOrder_restrict v w hf0, hf]
    norm_cast

end HereditaryAtomicity.CharTwoCounterexample.FactorCover

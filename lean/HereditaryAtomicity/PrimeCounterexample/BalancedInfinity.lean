import HereditaryAtomicity.PrimeCounterexample.BalancedCover
import HereditaryAtomicity.CharTwoCounterexample.FactorNormalization
import Mathlib.RingTheory.Unramified.Field

/-!
# Ramification of the balanced split at a pole of order prime to the characteristic

The image of any geometric evaluation of the finite étale cover is a finite
separable field. At a pole where the denominator of the coordinate order is
the degree, ramification shows that evaluation identifies the entire cover
with this field.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open HereditaryAtomicity.CharTwoCounterexample FactorCover IsDedekindDomain

/-- The actual coordinate algebra has a finite separable field quotient in a
fixed algebraically closed overfield. -/
theorem exists_separable_quotient (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP K p] (f : K) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hm' : ¬ p ∣ m) (hsum : p ∣ m + n) :
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧ Algebra.IsSeparable K E ∧
      ∃ φ : FactorCover.Ring f m n →ₐ[K] E, Function.Surjective φ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let R := FactorCover.Ring f (j+1) (k+1)
  let : Module.Finite K R := FactorCover.finite f _ _ hm hn
  let : Algebra.Etale K R := etale p f hm hn hm' hsum
  obtain ⟨b, c, hbc, hrel⟩ :=
    FactorCover.exists_geometric_coordinates (algebraMap K Ω f) j k
  let ψ : R →ₐ[K] Ω := FactorCover.lift f _ _ b c hbc hrel
  let : FiniteDimensional K ψ.range :=
    Module.Finite.of_surjective ψ.rangeRestrict.toLinearMap ψ.rangeRestrict_surjective
  let E := Algebra.IsAlgebraic.toIntermediateField ψ.range
  let φ : R →ₐ[K] E := ψ.rangeRestrict
  have hφ : Function.Surjective φ := ψ.rangeRestrict_surjective
  let : FiniteDimensional K E := Module.Finite.of_surjective φ.toLinearMap hφ
  let : Algebra.FormallyUnramified K E := Algebra.FormallyUnramified.of_surjective φ hφ
  exact ⟨E, inferInstance, Algebra.FormallyUnramified.isSeparable K E, φ, hφ⟩

/-- If the denominator of the first coordinate's pole size is the total rank,
then the presented algebra itself is a field. The unique prime of the
normalization over the pole is totally ramified and has residue degree one. -/
theorem exists_full_degree_branch {A K Ω : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (p : ℕ) [Fact p.Prime] [CharP K p] (v : HeightOneSpectrum A) {f : K} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hm' : ¬ p ∣ m) (hsum : p ∣ m + n)
    (hpole : 1 < v.valuation K f)
    (hcop : (m + n).Coprime (n * (WithZero.log (v.valuation K f)).natAbs)) :
    ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = m + n ∧
      Nonempty (FactorCover.Ring f m n ≃ₐ[K] E) ∧
      (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
       ∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal ∧
         w.asIdeal.ramificationIdx A = m + n ∧ w.asIdeal.inertiaDeg A = 1 ∧
         ∀ q ∈ v.asIdeal.primesOver (integralClosure A E), q = w.asIdeal) := by
  obtain ⟨E, hfin, hsep, φ, hsurj⟩ := exists_separable_quotient K Ω p f hm hn hm' hsum
  let : FiniteDimensional K E := hfin
  let : Algebra.IsSeparable K E := hsep
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite K (FactorCover.Ring f m n) := FactorCover.finite f m n hm hn
  have hdeg := (FactorCover.free_and_finrank f hm hn).2
  have hprod := congrArg φ (FactorCover.mul_coordinates f m n)
  rw [map_mul, AlgHom.commutes] at hprod
  have hrel := congrArg φ (FactorCover.add_powers f m n)
  rw [map_add, map_pow, map_pow, map_one] at hrel
  have hle := LinearMap.finrank_le_finrank_of_surjective (f := φ.toLinearMap) hsurj
  obtain ⟨hr, hw⟩ := FactorCover.full_degree_at_pole (K := K) (E := E) v hm hn
    hprod hrel hpole hcop (hle.trans hdeg.le)
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := φ.toLinearMap) (hdeg.trans hr.symm)).mpr hsurj
  exact ⟨E, hsep, hr, ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩, hw⟩

/-- The smaller exponent of the balanced cover of degree `p * L`. -/
def smallExponent (p L : ℕ) : ℕ :=
  if p = 2 then L - 2 else p * L / 2

/-- This exponent is the largest integer below half the degree coprime to
the degree. For primes above six it also exceeds a third of the degree. -/
theorem smallExponent_spec {p L : ℕ} (hp : p.Prime) (hL : L.Prime) (hlarge : 6 < L) :
    let n := smallExponent p L
    (p * L).Coprime n ∧ 2*n < p*L ∧ p*L < 3*n ∧
      ∀ j, 2*j < p*L → (p*L).Coprime j → j ≤ n := by
  have hoddL := hL.odd_of_ne_two (by omega)
  by_cases hp2 : p = 2
  · subst p
    simp only [smallExponent, ↓reduceIte, Nat.coprime_mul_iff_left, Nat.coprime_two_left]
    obtain ⟨t, ht⟩ := hoddL
    refine ⟨⟨⟨t-1, by omega⟩, hL.coprime_iff_not_dvd.mpr ?_⟩, by omega, by omega, ?_⟩
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    · rintro j hj ⟨⟨k, hk⟩, _⟩
      omega
  · simp only [smallExponent, hp2, ↓reduceIte]
    obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).mul hoddL
    have hbig : 6 < p * L := by
      have hle := Nat.le_mul_of_pos_left L hp.pos
      omega
    have hhalf : p * L / 2 = k := by omega
    rw [hhalf]
    refine ⟨?_, by omega, by omega, fun j hj _ => by omega⟩
    rw [show p * L = 1 + 2 * k by omega, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _

/-- Coprimality of the denominator with the numerator of the smaller
coordinate's order, including the old pole order. -/
theorem coprime_coordinate_order {p L H : ℕ} (hp : p.Prime) (hL : L.Prime)
    (hlarge : 6 < L) (hprim : ¬ p ∣ H) (hlt : H < L) :
    (p*L).Coprime (smallExponent p L * H) := by
  have hpos : 0 < H := Nat.pos_of_ne_zero (fun hz => hprim (hz ▸ dvd_zero _))
  have hcopH : (p*L).Coprime H := Nat.coprime_mul_iff_left.mpr
    ⟨hp.coprime_iff_not_dvd.mpr hprim, hL.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)⟩
  exact Nat.coprime_mul_iff_right.mpr ⟨(smallExponent_spec hp hL hlarge).1, hcopH⟩

/-- For the prescribed balanced exponents in every prime characteristic,
a pole order prime to the characteristic and below the auxiliary prime
forces full degree and total ramification. -/
theorem exists_branch_of_pole_order {A K Ω : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (v : HeightOneSpectrum A) {f : K}
    (hpole : 1 < v.valuation K f) (L : ℕ) (hL : L.Prime) (hlarge : 6 < L)
    (hprim : ¬ p ∣ (WithZero.log (v.valuation K f)).natAbs)
    (hlt : (WithZero.log (v.valuation K f)).natAbs < L) :
    let n := smallExponent p L
    ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = p * L ∧
      Nonempty (FactorCover.Ring f (p * L - n) n ≃ₐ[K] E) ∧
      (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
       ∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal ∧
         w.asIdeal.ramificationIdx A = p * L ∧ w.asIdeal.inertiaDeg A = 1 ∧
         ∀ q ∈ v.asIdeal.primesOver (integralClosure A E), q = w.asIdeal) := by
  let n := smallExponent p L
  obtain ⟨hcop, hhalf, hthird, _⟩ := smallExponent_spec hp.out hL hlarge
  change (p*L).Coprime n at hcop
  change 2*n < p*L at hhalf
  change p*L < 3*n at hthird
  have hsum : p*L-n+n = p*L := by omega
  have hcopn : p.Coprime n := (Nat.coprime_mul_iff_left.mp hcop).1
  have hnc : ¬p ∣ p*L-n := by
    intro hd
    apply hp.out.coprime_iff_not_dvd.mp hcopn
    apply (Nat.dvd_add_right hd).mp
    rw [hsum]
    exact dvd_mul_right p L
  have h := exists_full_degree_branch (Ω := Ω) p v (m := p*L-n) (n := n)
    (by omega) (by omega) hnc (by rw [hsum]; exact dvd_mul_right p L) hpole
    (by rw [hsum]; exact coprime_coordinate_order hp.out hL hlarge hprim hlt)
  simpa only [hsum] using h

/-- In old discrete valuation units, the first child attains the sharp
bound on the order of every element of the new affine ring outside the old
one. The distinct-class calculation applies whenever the first child's pole
order has full denominator, in particular when the input order is prime to
the characteristic and smaller than the auxiliary prime. -/
theorem greatest_new_order_of_coprime {A K E : Type*} [CommRing A] [Field K] [Field E]
    [Algebra A K] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ a : K, a ≠ 0 → ∃ d : ℤ, w (algebraMap K E a) = ↑(d : ℚ))
    (haff : ∀ a : A, algebraMap A E a ≠ 0 → w (algebraMap A E a) ≤ 0)
    (f : A) {m n H : ℕ} (hn : 0 < n) (hle : n ≤ m) (hH : 0 < H)
    (hcop : (m+n).Coprime (n*H)) (φ : FactorCover.Ring f m n →ₐ[A] E)
    (hf : w (algebraMap A E f) = ↑(-(H : ℚ))) :
    IsGreatest (w '' (Set.range φ \ Set.range (algebraMap A E)))
      (↑((n : ℚ) * (-H) / (m+n)) : WithTop ℚ) := by
  have hm := hn.trans_le hle
  let b := FactorCover.B f m n
  let c := FactorCover.C f m n
  have hbc : φ b * φ c = algebraMap A E f := by
    rw [← map_mul, FactorCover.mul_coordinates, φ.commutes]
  have hrel : φ b ^ m + φ c ^ n = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, FactorCover.add_powers, map_one]
  have hH' : 0 < (H : ℚ) := by exact_mod_cast hH
  obtain ⟨hb, _⟩ := FactorCover.factor_orders w hm hn hrel (neg_lt_zero.mpr hH') (hbc ▸ hf)
  let t : ℚ := n * (-H) / (m+n)
  have hden : (0 : ℚ) < m+n := by positivity
  have ht : ((m : ℚ)+n) * t = -((n : ℚ)*H) := by
    dsimp [t]
    field_simp
  have htneg : t < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by exact_mod_cast hn)
    (neg_lt_zero.mpr hH')) hden
  have hle' : -(H : ℚ) - t ≤ t := by
    rw [sub_le_iff_le_add]
    dsimp [t]
    rw [← add_div, le_div_iff₀ hden]
    have hmn : (n : ℚ) ≤ m := by exact_mod_cast hle
    nlinarith [mul_le_mul_of_nonneg_right hmn hH'.le]
  have hgcd : Int.gcd (↑(m+n) : ℤ) (-((n*H : ℕ) : ℤ)) = 1 := by
    simpa only [Int.gcd_neg, Int.gcd_natCast_natCast] using hcop
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hdeg : j+k+2 = (j+1)+(k+1) := by omega
  have hg := FactorCover.odd_greatest_new_order w hold haff f j k φ
    (t := t) (d := -(H : ℤ)) (q := -(((k+1)*H : ℕ) : ℤ)) (by simpa using hf) hb htneg
    (by rw [Int.cast_neg, Int.cast_natCast]; exact hle'.trans_lt htneg) (hdeg ▸ hgcd)
    (by rw [hdeg]; push_cast; simpa [t] using ht)
  rwa [Int.cast_neg, Int.cast_natCast, max_eq_left hle'] at hg

/-- The prescribed exponents give the attained sharp affine order for
every sufficiently large prime at a pole of order prime to p. -/
theorem balanced_greatest_new_order {A K E : Type*} [CommRing A] [Field K] [Field E]
    [Algebra A K] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ a : K, a ≠ 0 → ∃ d : ℤ, w (algebraMap K E a) = ↑(d : ℚ))
    (haff : ∀ a : A, algebraMap A E a ≠ 0 → w (algebraMap A E a) ≤ 0)
    (f : A) {p L H : ℕ} (hp : p.Prime) (hL : L.Prime) (hlarge : 6 < L)
    (hprim : ¬ p ∣ H) (hlt : H < L)
    (φ : FactorCover.Ring f (p*L-smallExponent p L) (smallExponent p L) →ₐ[A] E)
    (hf : w (algebraMap A E f) = ↑(-(H : ℚ))) :
    IsGreatest (w '' (Set.range φ \ Set.range (algebraMap A E)))
      (↑((smallExponent p L : ℚ) * (-H) / (p*L)) : WithTop ℚ) := by
  let n := smallExponent p L
  obtain ⟨_, hhalf, hthird, _⟩ := smallExponent_spec hp hL hlarge
  change 2*n < p*L at hhalf
  change p*L < 3*n at hthird
  have hsum : p*L-n+n = p*L := by omega
  have hH : 0 < H := Nat.pos_of_ne_zero (fun hz => hprim (hz ▸ dvd_zero _))
  have h := greatest_new_order_of_coprime (K := K) w hold haff f (m := p*L-n) (n := n)
    (by omega) (by omega) hH (by rw [hsum]; exact coprime_coordinate_order hp hL hlarge hprim hlt)
    φ hf
  rwa [← Nat.cast_add, hsum, Nat.cast_mul] at h

/-- Over a Dedekind affine input, a full-degree generic branch identifies the
actual presented affine ring with the normalization in its function field.
The isomorphism tracks the two functions through this identification. -/
theorem affine_normalization {A K E : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field E] [Algebra K E]
    [Algebra A E] [IsScalarTower A K E] (p : ℕ) [Fact p.Prime] [CharP A p]
    (f : A) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hm' : ¬ p ∣ m) (hsum : p ∣ m + n)
    (σ : FactorCover.Ring (algebraMap A K f) m n ≃ₐ[K] E) :
    IsDedekindDomain (FactorCover.Ring f m n) ∧
    ∃ e : FactorCover.Ring f m n ≃ₐ[A] integralClosure A E,
      (e (FactorCover.B f m n) : E) = σ (FactorCover.B (algebraMap A K f) m n) ∧
      (e (FactorCover.C f m n) : E) = σ (FactorCover.C (algebraMap A K f) m n) := by
  let τ := (FactorCover.baseChangeEquiv K f m n).trans σ
  let : Module.Free A (FactorCover.Ring f m n) := (FactorCover.free_and_finrank f hm hn).1
  let := (FactorCover.genericFiberMap τ).toAlgebra
  obtain ⟨hdom, hfrac⟩ := FactorCover.genericFiber_domain_fraction τ
  let := FactorCover.genericFiber_scalarTower (A := A) τ
  let := FactorCover.finite f m n hm hn
  let := etale p f hm hn hm' hsum
  have hDed := IsDedekindDomain.of_formallyUnramified A (FactorCover.Ring f m n)
  let := IsIntegralClosure.of_isIntegrallyClosed (FactorCover.Ring f m n) A E
  let e := IsIntegralClosure.equiv A (FactorCover.Ring f m n) E (integralClosure A E)
  have he (a : FactorCover.Ring f m n) : (e a : E) = algebraMap (FactorCover.Ring f m n) E a :=
    IsIntegralClosure.algebraMap_equiv A (FactorCover.Ring f m n) E (integralClosure A E) a
  refine ⟨hDed, e, (he _).trans ?_, (he _).trans ?_⟩
  · exact congrArg σ (FactorCover.baseChangeEquiv_B (A' := K) f m n)
  · exact congrArg σ (FactorCover.baseChangeEquiv_C (A' := K) f m n)

end HereditaryAtomicity.PrimeCounterexample.BalancedCover

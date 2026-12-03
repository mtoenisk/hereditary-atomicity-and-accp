import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRamification
import HereditaryAtomicity.PrimeCounterexample.MixedOrdinary
import HereditaryAtomicity.PrimeCounterexample.MixedRoundPreparation
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreParameters

/-! # Uniform exponents for the boundary of an ideal-endpoint step

The constant coefficient of the ratio eliminant is `H^q`, whereas the
shift of the other coefficients is `m = ℓ*q`. The positive old pole of `H`
lets us fix `q` using only the zero-cubic tail. The prime total degree is
chosen afterwards, so its lower bound may depend on the chosen exponent.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointExponents

open Polynomial IsDedekindDomain
open scoped Polynomial WithZero

variable {A k K : Type*} [CommRing A] [Field k] [Field K]

/-- Add the four free coefficients to the old fixed tail. -/
def correctedTail (F : K[X]) (φ : k →+* K) (c : Fin 4 → k) : K[X] :=
  F + (MixedOrdinary.cubic (c 0) (c 1) (c 2) (c 3)).map φ

/-- Applying the correction to the mapped zero-cubic tail gives the actual
tagged polynomial of the affine ideal-endpoint chart. -/
theorem correctedTail_tagged [Algebra k A] {ι : Type*} [Fintype ι] (α : A →+* K)
    (h : ι → A) (slot : ι → ℕ) (c : Fin 4 → k) :
    correctedTail ((MixedOrdinary.taggedTail h slot (0 : k) 0 0 0).map α)
      (α.comp (algebraMap k A)) c =
      (MixedOrdinary.taggedTail h slot (c 0) (c 1) (c 2) (c 3)).map α := by
  simp [correctedTail, MixedOrdinary.taggedTail, MixedOrdinary.cubic]

/-- Uniform boundary data needed for the actual monic eliminant, including
its degree, tame characteristic, and primitive slope. -/
structure MarkedExponents (v : Valuation K ℤᵐ⁰) (H W : K) (F : K[X]) (φ : k →+* K)
    (p ℓ q n : ℕ) : Prop where
  m_pos : 0 < ℓ*q
  six_lt : 6 < n
  H_ne : H ≠ 0
  prime_degree : (ℓ*q+n).Prime
  tame_degree : ¬p ∣ ℓ*q+n
  pole_lt : q*(v H).log.natAbs < ℓ*q+n
  primitive : (ℓ*q+n).Coprime (v (H^q)).log.natAbs
  degree (c : Fin 4 → k) : (correctedTail F φ c).natDegree < n
  side (c : Fin 4 → k) (j : ℕ) :
    v ((correctedTail F φ c-C W).coeff j)^(ℓ*q+n) ≤ v (H^q)^(n-j)

private theorem corrected_side (v : Valuation K ℤᵐ⁰) (φ : k →+* K) (hφ : ∀ x, v (φ x) ≤ 1)
    {H W : K} {F : K[X]} {q m n : ℕ} (hH : 1 ≤ v H)
    (hF : ∀ j, v ((F-C W).coeff j)^(m+n) ≤ v (H^q)^(n-j))
    (c : Fin 4 → k) (j : ℕ) :
    v ((correctedTail F φ c-C W).coeff j)^(m+n) ≤ v (H^q)^(n-j) := by
  let g := MixedOrdinary.cubic (c 0) (c 1) (c 2) (c 3)
  have hg : v ((g.map φ).coeff j)^(m+n) ≤ v (H^q)^(n-j) := by
    rw [Polynomial.coeff_map, map_pow]
    exact (pow_le_pow_left' (hφ _) _).trans (by simpa only [one_pow] using
      (one_le_pow₀ (n := n-j) (one_le_pow₀ (n := q) hH)))
  rw [show correctedTail F φ c-C W = (F-C W)+g.map φ by dsimp [correctedTail,g]; ring,
    Polynomial.coeff_add]
  rcases le_total (v ((F-C W).coeff j)) (v ((g.map φ).coeff j)) with h | h
  · exact (pow_le_pow_left' ((v.map_add _ _).trans (max_eq_right h).le) _).trans hg
  · exact (pow_le_pow_left' ((v.map_add _ _).trans (max_eq_left h).le) _).trans (hF j)

/-- Fix a tame multiple of the order of the old ideal and the prescribed
prime-to-characteristic period before choosing any
lower bound for the second exponent or either of the two loss budgets.
The resulting bounds and primitive Newton side hold for all cubics at once. -/
theorem exists_marked_exponents_multiple (J : Ideal A) {ℓ p : ℕ} {H : A} (hJ : J^ℓ = Ideal.span {H})
    (hp : p.Prime) (hℓ : ¬p ∣ ℓ) (t : ℕ) (ht : p.Coprime t)
    (α : A →+* K) (v : Valuation K ℤᵐ⁰)
    (hpole : 0 < (v (α H)).log) (F : K[X]) (W : K) (φ : k →+* K)
    (hφ : ∀ x, v (φ x) ≤ 1) (firstMin : ℕ) :
    ∃ q : ℕ, t ∣ q ∧ 0 < q ∧ firstMin < ℓ*q ∧ ¬p ∣ ℓ*q ∧ J^(ℓ*q) = Ideal.span {H^q} ∧
      ∀ secondMin R loss : ℕ, ∃ n : ℕ, secondMin < n ∧ (ℓ*q)*R < ℓ*q+n ∧
        loss*(ℓ*q) < ℓ*q+n ∧ MarkedExponents v (α H) W F φ p ℓ q n := by
  classical
  let G := F-C W
  let weight := fun j => (v (G.coeff j)).log.natAbs
  let B := G.support.sup weight
  let P := (v (α H)).log.natAbs
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero (fun h => hℓ (h ▸ dvd_zero _))
  have hpt : ¬p ∣ t := hp.coprime_iff_not_dvd.mp ht
  have htpos : 0 < t := Nat.pos_of_ne_zero (fun h => hpt (h ▸ dvd_zero _))
  obtain ⟨q₀,hq₀,hpq₀,-⟩ := exists_pristine_pole_order hp (firstMin + 2*B + 1) 0
  let q := t*q₀
  have hq : firstMin + 2*B + 1 ≤ q := hq₀.trans (Nat.le_mul_of_pos_left _ htpos)
  have hpq : ¬p ∣ q := fun h => (hp.dvd_mul.mp h).elim hpt hpq₀
  let m := ℓ*q
  have hqm : q ≤ m := Nat.le_mul_of_pos_left _ hℓpos
  have hqpos : 0 < q := by omega
  have hmp : 0 < m := by omega
  refine ⟨q,Nat.dvd_mul_right t q₀,hqpos,by omega,fun h => (hp.dvd_mul.mp h).elim hℓ hpq,?_,?_⟩
  · rw [pow_mul, hJ, Ideal.span_singleton_pow]
  intro secondMin R loss
  obtain ⟨M,hM,hpr⟩ := Nat.exists_infinite_primes
    (2*m + 2*G.natDegree + F.natDegree + secondMin + m*R + loss*m + q*P + p + 7)
  let n := M-m
  have hsum : m+n = M := by dsimp [n]; omega
  have hprime : (m+n).Prime := hsum ▸ hpr
  have hbound : q*P < m+n := by omega
  have hval : v (α H) ≠ 0 := by intro hz; simp [hz] at hpole
  have hH : α H ≠ 0 := fun hz => hval (by simp [hz])
  have hone : 1 ≤ v (α H) := (WithZero.log_le_log one_ne_zero hval).mp (by simpa using hpole.le)
  have hzero (j : ℕ) : v (G.coeff j)^(m+n) ≤ v ((α H)^q)^(n-j) := by
    by_cases hj : j ∈ G.support
    · have hj' := le_natDegree_of_mem_supp j hj
      have hw : weight j ≤ B := Finset.le_sup (f := weight) hj
      have hnat : (m+n)*weight j ≤ (n-j)*q := calc
        _ = weight j*(m+n) := Nat.mul_comm _ _
        _ ≤ weight j*(2*(n-j)) := Nat.mul_le_mul_left _ (by dsimp [n]; omega)
        _ = (n-j)*(2*weight j) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      apply (WithZero.log_le_log (pow_ne_zero _ ((map_ne_zero v).mpr (mem_support_iff.mp hj)))
        (pow_ne_zero _ ((map_ne_zero v).mpr (pow_ne_zero _ hH)))).mp
      rw [v.map_pow]
      simp only [WithZero.log_pow,Int.nsmul_eq_mul]
      have habs : (v (G.coeff j)).log ≤ (weight j : ℤ) := Int.le_natAbs
      have hp1 : 1 ≤ (v (α H)).log := hpole
      calc
        _ ≤ (↑(m+n) : ℤ) * (weight j : ℤ) := mul_le_mul_of_nonneg_left habs (by positivity)
        _ ≤ ↑(n-j) * (q : ℤ) := by exact_mod_cast hnat
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by simpa using mul_le_mul_of_nonneg_left hp1 (show 0 ≤ (q : ℤ) by positivity)) (by positivity)
    · rw [notMem_support_iff.mp hj, map_zero, zero_pow (show m+n ≠ 0 by omega)]
      exact zero_le
  refine ⟨n,?_,?_,?_,hmp,?_,hH,hprime,?_,hbound,?_,?_,?_⟩
  · dsimp [n]; omega
  · change m*R < m+n; omega
  · change loss*m < m+n; omega
  · dsimp [n]; omega
  · change ¬p ∣ m+n
    rw [Nat.dvd_prime hprime]
    exact fun h => h.elim hp.ne_one (by omega)
  · exact OrdinaryInfinity.coprime_constant_pole_of_prime v hprime hqpos (Int.natAbs_pos.mpr hpole.ne') hbound
  · intro c
    apply (natDegree_add_le ..).trans_lt
    apply max_lt
    · dsimp [n]; omega
    · apply natDegree_map_le.trans_lt
      have h : (MixedOrdinary.cubic (c 0) (c 1) (c 2) (c 3)).natDegree ≤ 3 := by
        unfold MixedOrdinary.cubic
        compute_degree
      dsimp [n]
      omega
  · exact corrected_side v φ hφ hone hzero

/-- The selector without a prescribed residue-field period. -/
theorem exists_marked_exponents (J : Ideal A) {ℓ p : ℕ} {H : A} (hJ : J^ℓ = Ideal.span {H})
    (hp : p.Prime) (hℓ : ¬p ∣ ℓ) (α : A →+* K) (v : Valuation K ℤᵐ⁰)
    (hpole : 0 < (v (α H)).log) (F : K[X]) (W : K) (φ : k →+* K)
    (hφ : ∀ x, v (φ x) ≤ 1) (firstMin : ℕ) :
    ∃ q : ℕ, 0 < q ∧ firstMin < ℓ*q ∧ ¬p ∣ ℓ*q ∧ J^(ℓ*q) = Ideal.span {H^q} ∧
      ∀ secondMin R loss : ℕ, ∃ n : ℕ, secondMin < n ∧ (ℓ*q)*R < ℓ*q+n ∧
        loss*(ℓ*q) < ℓ*q+n ∧ MarkedExponents v (α H) W F φ p ℓ q n := by
  obtain ⟨q,_,hq⟩ := exists_marked_exponents_multiple J hJ hp hℓ 1 (Nat.coprime_one_right p)
    α v hpole F W φ hφ firstMin
  exact ⟨q,hq⟩

/-- Choose one protected-round weight record with the Newton side and label
period attached. Both the chosen transverse exponent and all numerical
margins, including a lower bound depending on the power of H, survive. -/
theorem exists_marked_weights (J : Ideal A) {ℓ p : ℕ} {H : A} (hJ : J^ℓ = Ideal.span {H})
    (hp : p.Prime) (hℓ : ¬p ∣ ℓ) (t : ℕ) (ht : p.Coprime t)
    (α : A →+* K) (v : Valuation K ℤᵐ⁰) (hpole : 0 < (v (α H)).log)
    (F : K[X]) (W : K) (φ : k →+* K) (hφ : ∀ x, v (φ x) ≤ 1)
    (i gen tag pole res past extra N : ℕ) (hN : 0 < N) (hgen : 8*gen ≤ N)
    (firstBound protect : ℕ) (secondBound : ℕ → ℕ) :
    ∃ S : MixedRoundPreparation.Weights p i gen tag pole res past extra, S.N = N ∧
      ∃ q : ℕ, t ∣ q ∧ 0 < q ∧ S.m = ℓ*q ∧ firstBound < S.m ∧ secondBound q < S.n ∧
        S.m*protect < S.m+S.n ∧ J^S.m = Ideal.span {H^q} ∧
        MarkedExponents v (α H) W F φ p ℓ q S.n := by
  apply MixedRoundPreparation.exists_weights_with p i gen tag pole res past extra N hN hgen
    (fun m n => ∃ q : ℕ, t ∣ q ∧ 0 < q ∧ m = ℓ*q ∧ firstBound < m ∧ secondBound q < n ∧
      m*protect < m+n ∧ J^m = Ideal.span {H^q} ∧ MarkedExponents v (α H) W F φ p ℓ q n)
  intro firstMin
  obtain ⟨q,htq,hq,hm,htame,hpow,next⟩ := exists_marked_exponents_multiple J hJ hp hℓ t ht
    α v hpole F W φ hφ (max firstMin firstBound)
  refine ⟨ℓ*q,(le_max_left ..).trans_lt hm,?_⟩
  intro secondMin loss
  obtain ⟨n,hn,hprot,hloss,h⟩ := next (max secondMin (secondBound q)) protect loss
  exact ⟨n,(le_max_left ..).trans_lt hn,hloss,htame,h.prime_degree,
    fun he => h.tame_degree (he ▸ dvd_rfl),q,htq,hq,rfl,(le_max_right ..).trans_lt hm,
    (le_max_right ..).trans_lt hn,hprot,hpow,h⟩

/-- The chosen exponents give the exact-degree separable field and its unique
totally ramified boundary place for every corrected tail. -/
theorem MarkedExponents.eliminant_boundary {V : Type*} [CommRing V] [IsDedekindDomain V]
    [Algebra V K] [IsFractionRing V K] {p ℓ q n : ℕ} [CharP K p]
    {H W : K} {F : K[X]} {φ : k →+* K} {v : HeightOneSpectrum V}
    (h : MarkedExponents (v.valuation K) H W F φ p ℓ q n) (c : Fin 4 → k) :
    let E := AdjoinRoot (IdealEndpointGluing.eliminant H W (correctedTail F φ c) (ℓ*q) n q)
    Algebra.IsSeparable K E ∧ Module.finrank K E = ℓ*q+n ∧
      ∃ P : v.asIdeal.primesOver (integralClosure V E),
        P.1.ramificationIdx V = ℓ*q+n ∧ P.1.inertiaDeg V = 1 ∧
          ∀ P' : v.asIdeal.primesOver (integralClosure V E), P' = P :=
  IdealEndpointGluing.eliminant_boundary v h.m_pos (h.degree c) h.H_ne h.tame_degree
    h.primitive (fun j _ => h.side c j)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointExponents

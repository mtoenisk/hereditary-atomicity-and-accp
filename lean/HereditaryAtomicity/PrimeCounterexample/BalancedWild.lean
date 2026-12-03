import HereditaryAtomicity.PrimeCounterexample.BalancedInfinity
import HereditaryAtomicity.PrimeCounterexample.BalancedWildResidue

/-!
# The wild part of the degree at the boundary of a balanced split

The coordinate accounts for the auxiliary prime in the ramification index.
The corrected power of the coordinate accounts for the characteristic, either
in the ramification index or in the residue degree.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open HereditaryAtomicity.CharTwoCounterexample IsDedekindDomain

/-- Eliminate the second coordinate and apply Frobenius to the corrected
first coordinate. The signs also apply in characteristic two. -/
theorem corrected_pow {E : Type*} [CommRing E] (p : ℕ) [Fact p.Prime] [CharP E p]
    {m n L : ℕ} {b c f : E} (hsum : m+n = p*L) (hprod : b*c = f)
    (hrel : b^m + c^n = 1) (a : E) :
    (-(b^L) - a)^p = (f^n - a^p) - b^n := by
  have h := congrArg (fun x : E => x * b^n) hrel
  change (b^m + c^n)*b^n = 1*b^n at h
  rw [add_mul, ← pow_add, mul_comm (c^n), ← mul_pow, hprod, hsum, one_mul] at h
  have hneg : (-(b^L))^p = -((b^L)^p) := map_neg (frobenius E p) _
  rw [sub_pow_char, hneg, ← pow_mul, Nat.mul_comm L p]
  linear_combination -h

section AtPrime

variable {A K E B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B]
    [Field K] [Field E] [Algebra K E] [Algebra A K] [IsFractionRing A K]
    [Algebra A E] [IsScalarTower A K E] [Algebra B E] [IsFractionRing B E]
    [IsScalarTower A B E] (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
    [w.asIdeal.LiesOver v.asIdeal]

private theorem restrict_value (x : K) :
    w.valuation E (algebraMap K E x) = v.valuation K x ^ w.asIdeal.ramificationIdx A := by
  rw [← v.valuation_liesOver E w x,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]

variable [Module.Finite A B]

/-- The coordinate detects `L` in the ramification index even if the
characteristic divides the input pole order. -/
theorem auxiliary_dvd_index {p L m n : ℕ} {b c : E} {f : K}
    (hm : 0 < m) (hn : 0 < n) (hsum : m+n = p*L)
    (hprod : b*c = algebraMap K E f) (hrel : b^m + c^n = 1) (hf : 1 < v.valuation K f)
    (hcop : L.Coprime (n * (WithZero.log (v.valuation K f)).natAbs)) :
    L ∣ w.asIdeal.ramificationIdx A := by
  have hw : 1 < w.valuation E (b*c) := by
    rw [hprod, restrict_value v w]
    exact one_lt_pow₀ hf (w.asIdeal.ramificationIdx_pos A).ne'
  apply OrdinaryCover.dvd_ramificationIdx_of_coprime_pole_order (e := f^n) (t := b^p) v w
  · simpa only [map_pow, WithZero.log_pow, Int.nsmul_eq_mul, Int.natAbs_mul,
      Int.natAbs_natCast] using hcop
  · simpa only [map_pow, ← pow_mul, ← hsum, hprod] using!
      (FactorCover.pole_values (w.valuation E) hm hn hrel hw).2.2.1

/-- A comparison entirely in the old field detects dominance of the
Frobenius error over the new coordinate term at any prolongation. -/
theorem coordinate_pow_lt_old {b c : E} {f d : K} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hprod : b*c = algebraMap K E f)
    (hrel : b^m + c^n = 1) (hf : 1 < v.valuation K f)
    (hdom : v.valuation K f ^ (n*n) < v.valuation K d ^ (m+n)) :
    w.valuation E (b^n) < w.valuation E (algebraMap K E d) := by
  have hw : 1 < w.valuation E (b*c) := by
    rw [hprod, restrict_value v w]
    exact one_lt_pow₀ hf (w.asIdeal.ramificationIdx_pos A).ne'
  have hx := (FactorCover.pole_values (w.valuation E) hm hn hrel hw).2.2.1
  apply lt_of_not_ge
  intro h
  have hle := pow_le_pow_left₀ zero_le h (m+n)
  rw [map_pow, pow_right_comm, hx, hprod, restrict_value v w f, restrict_value v w d,
    ← pow_mul (v.valuation K f ^ _), pow_right_comm, pow_right_comm (v.valuation K d)] at hle
  exact (pow_lt_pow_left₀ hdom zero_le (w.asIdeal.ramificationIdx_pos A).ne').not_ge
    (by simpa only [pow_right_comm _ (w.asIdeal.ramificationIdx A)] using hle)

/-- An old Frobenius approximation whose error has order prime to the
characteristic makes that characteristic divide the ramification index. -/
theorem characteristic_dvd_index (p : ℕ) [Fact p.Prime] [CharP E p]
    {b c : E} {f a : K} {L m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hsum : m+n = p*L)
    (hprod : b*c = algebraMap K E f) (hrel : b^m + c^n = 1) (hf : 1 < v.valuation K f)
    (hdom : v.valuation K f ^ (n*n) < v.valuation K (f^n - a^p) ^ (m+n))
    (hcop : p.Coprime (WithZero.log (v.valuation K (f^n - a^p))).natAbs) :
    p ∣ w.asIdeal.ramificationIdx A := by
  have hlt := coordinate_pow_lt_old v w hm hn hprod hrel hf hdom
  apply OrdinaryCover.dvd_ramificationIdx_of_coprime_pole_order
    (t := -(b^L) - algebraMap K E a) v w hcop
  rw [← map_pow, corrected_pow p hsum hprod hrel, ← map_pow, ← map_pow, ← map_sub]
  exact (w.valuation E).map_sub_eq_of_lt_left hlt

/-- The normalized corrected coordinate reduces to an actual root of the
normalized old leading coefficient. -/
theorem balanced_corrected_coordinate_close (p : ℕ) [Fact p.Prime] [CharP E p]
    {b c : E} {f a s : K} {L m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hsum : m+n = p*L)
    (hprod : b*c = algebraMap K E f) (hrel : b^m + c^n = 1) (hf : 1 < v.valuation K f)
    (hdom : v.valuation K f ^ (n*n) < v.valuation K (f^n - a^p) ^ (m+n))
    (hu : v.valuation K (s^p * (f^n - a^p)) = 1) :
    w.valuation E ((algebraMap K E s * (-(b^L) - algebraMap K E a))^p -
      algebraMap K E (s^p * (f^n - a^p))) < 1 := by
  have hlt := coordinate_pow_lt_old v w hm hn hprod hrel hf hdom
  let F := algebraMap K E
  have hu' : w.valuation E (F (s^p) * F (f^n-a^p)) = 1 := by
    rw [← F.map_mul, restrict_value v w, hu, one_pow]
  have hpos : 0 < w.valuation E (F (s^p)) := by
    rw [map_mul] at hu'
    exact pos_of_mul_pos_left (hu' ▸ zero_lt_one) zero_le
  have heq : (F s * (-(b^L) - F a))^p - F (s^p * (f^n-a^p)) = -(F (s^p)*b^n) := by
    rw [mul_pow, corrected_pow p hsum hprod hrel, map_mul, map_sub, map_pow, map_pow, map_pow]
    ring
  change w.valuation E ((F s * (-(b^L) - F a))^p - F (s^p * (f^n - a^p))) < 1
  rw [heq, (w.valuation E).map_neg, map_mul]
  rw [map_mul] at hu'
  exact (mul_lt_mul_of_pos_left hlt hpos).trans_eq hu'

/-- A non-Frobenius leading residue accounts for the characteristic in the
actual residue degree of the branch. -/
theorem characteristic_dvd_residue_degree (p : ℕ) [Fact p.Prime] [CharP E p]
    {b c : E} {f a s : K} {L m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hsum : m+n = p*L)
    (hprod : b*c = algebraMap K E f) (hrel : b^m + c^n = 1) (hf : 1 < v.valuation K f)
    (hdom : v.valuation K f ^ (n*n) < v.valuation K (f^n - a^p) ^ (m+n))
    (hu : v.valuation K (s^p * (f^n - a^p)) = 1)
    (hres : ∀ x : v.asIdeal.ResidueField, x^p ≠ boundaryResidue v hu.le) :
    p ∣ w.asIdeal.inertiaDeg A :=
  dvd_inertiaDeg_of_valuation_close v w hu hres
    (balanced_corrected_coordinate_close v w p hm hn hsum hprod hrel hf hdom hu)

end AtPrime

/-- Independent lower bounds for ramification and residue degree that
exhaust the total rank give both equalities and uniqueness of the prime. -/
theorem unique_prime_of_local_degrees {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Flat A B]
    (v : Ideal A) [v.IsPrime] [Fintype (v.primesOver B)] (w : v.primesOver B)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (he : r ≤ w.1.ramificationIdx A) (hf : s ≤ w.1.inertiaDeg A)
    (hrank : Module.finrank A B ≤ r*s) :
    w.1.ramificationIdx A = r ∧ w.1.inertiaDeg A = s ∧ Module.finrank A B = r*s ∧
      ∀ q : v.primesOver B, q = w := by
  classical
  let wt (q : v.primesOver B) := q.1.ramificationIdx A * q.1.inertiaDeg A
  have hpos (q : v.primesOver B) : 0 < wt q :=
    Nat.mul_pos (q.1.ramificationIdx_pos A) (q.1.inertiaDeg_pos A)
  have hsum : ∑ q, wt q = Module.finrank A B := Ideal.sum_ramification_inertia_eq_finrank v B
  have htotal := Finset.add_sum_erase Finset.univ wt (Finset.mem_univ w)
  rw [hsum] at htotal
  have hlo : r*s ≤ wt w := Nat.mul_le_mul he hf
  have heq : wt w = r*s := by omega
  have hidx : w.1.ramificationIdx A = r := by
    by_contra! h
    have hlt := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne he (Ne.symm h)) hs
    exact (hlt.trans_le (Nat.mul_le_mul_left _ hf)).ne heq.symm
  have hres : w.1.inertiaDeg A = s := by
    dsimp [wt] at heq
    rw [hidx] at heq
    exact Nat.eq_of_mul_eq_mul_left hr heq
  refine ⟨hidx, hres, by omega, fun q => ?_⟩
  by_contra h
  have hq : q ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
  have := Finset.single_le_sum (f := wt) (fun i _ => Nat.zero_le (wt i)) hq
  have := hpos q
  omega

/-- A single old-field approximation of `f^n` with an obstruction in its
order or leading residue proves that the entire presented balanced algebra
is a field. The unique prime over the pole has local degrees `(pL,1)` or
`(L,p)`, respectively. -/
theorem exists_branch_of_wild_approximation {A K Ω : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (v : HeightOneSpectrum A) {f a : K}
    {m n L : ℕ} (hm : 0 < m) (hn : 0 < n) (hm' : ¬ p ∣ m) (hsum : m+n = p*L)
    (hL : 0 < L) (hLp : L.Coprime p) (hf : 1 < v.valuation K f)
    (hcop : L.Coprime (n * (WithZero.log (v.valuation K f)).natAbs))
    (hdom : v.valuation K f ^ (n*n) < v.valuation K (f^n - a^p) ^ (m+n))
    (hobstruction : p.Coprime (WithZero.log (v.valuation K (f^n - a^p))).natAbs ∨
      ∃ (s : K) (hu : v.valuation K (s^p * (f^n - a^p)) = 1),
        ∀ x : v.asIdeal.ResidueField, x^p ≠ boundaryResidue v hu.le) :
    ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = p*L ∧
      Nonempty (FactorCover.Ring f m n ≃ₐ[K] E) ∧
      (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
       ∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal ∧
         ((p.Coprime (WithZero.log (v.valuation K (f^n - a^p))).natAbs ∧
           w.asIdeal.ramificationIdx A = p*L ∧ w.asIdeal.inertiaDeg A = 1) ∨
          (¬ p.Coprime (WithZero.log (v.valuation K (f^n - a^p))).natAbs ∧
            w.asIdeal.ramificationIdx A = L ∧ w.asIdeal.inertiaDeg A = p)) ∧
         ∀ q ∈ v.asIdeal.primesOver (integralClosure A E), q = w.asIdeal) := by
  classical
  obtain ⟨E, hfin, hsep, φ, hsurj⟩ := exists_separable_quotient K Ω p f hm hn hm'
    (by rw [hsum]; exact dvd_mul_right p L)
  let : FiniteDimensional K E := hfin
  let : Algebra.IsSeparable K E := hsep
  let : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq' rfl
  let : FaithfulSMul A E := by
    apply (faithfulSMul_iff_algebraMap_injective ..).mpr
    rw [IsScalarTower.algebraMap_eq A K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective A K)
  let B := integralClosure A E
  let : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A E
  obtain ⟨hDed, hfinite, hflat, hFrac, hr⟩ := FactorCover.integralClosure_finiteFlat_degree A K E
  let : IsDedekindDomain B := hDed
  let : Module.Finite A B := hfinite
  let : Module.Flat A B := hflat
  let : IsFractionRing B E := hFrac
  obtain ⟨⟨w, hwo⟩, hset⟩ := FactorCover.exists_heightOne_liesOver A K E v
  let : w.asIdeal.LiesOver v.asIdeal := hwo
  let : Fintype (v.asIdeal.primesOver B) := hset.fintype
  let W : v.asIdeal.primesOver B := ⟨w.asIdeal, w.isPrime, hwo⟩
  let : Module.Finite K (FactorCover.Ring f m n) := FactorCover.finite f m n hm hn
  have hdeg := (FactorCover.free_and_finrank f hm hn).2
  have hle := LinearMap.finrank_le_finrank_of_surjective (f := φ.toLinearMap) hsurj
  have hcap : Module.finrank A B ≤ p*L := hr.le.trans (hle.trans (hdeg.trans hsum).le)
  have hprod := congrArg φ (FactorCover.mul_coordinates f m n)
  rw [map_mul, AlgHom.commutes] at hprod
  have hrel := congrArg φ (FactorCover.add_powers f m n)
  rw [map_add, map_pow, map_pow, map_one] at hrel
  have hLi := auxiliary_dvd_index v w hm hn hsum hprod hrel hf hcop
  have hlocal : Module.finrank A B = p*L ∧
      ((p.Coprime (WithZero.log (v.valuation K (f^n - a^p))).natAbs ∧
           w.asIdeal.ramificationIdx A = p*L ∧ w.asIdeal.inertiaDeg A = 1) ∨
       (¬ p.Coprime (WithZero.log (v.valuation K (f^n - a^p))).natAbs ∧
         w.asIdeal.ramificationIdx A = L ∧ w.asIdeal.inertiaDeg A = p)) ∧
        ∀ q : v.asIdeal.primesOver B, q = W := by
    by_cases ho : p.Coprime (WithZero.log (v.valuation K (f^n - a^p))).natAbs
    · have hpi := characteristic_dvd_index v w p hm hn hsum hprod hrel hf hdom ho
      have hfull := hLp.symm.mul_dvd_of_dvd_of_dvd hpi hLi
      obtain ⟨he, hres, hd, hunique⟩ := OrdinaryCover.totally_ramified_of_index_dvd_and_rank_le
        v.asIdeal W hfull hcap
      exact ⟨hd, Or.inl ⟨ho, he, hres⟩, hunique⟩
    · obtain ⟨s, hs, hresidue⟩ := hobstruction.resolve_left ho
      have hpr := characteristic_dvd_residue_degree v w p hm hn hsum hprod hrel hf hdom hs hresidue
      obtain ⟨he, hres, hd, hunique⟩ := unique_prime_of_local_degrees v.asIdeal W hL hp.out.pos
        (Nat.le_of_dvd (w.asIdeal.ramificationIdx_pos A) hLi)
        (Nat.le_of_dvd (w.asIdeal.inertiaDeg_pos A) hpr) (by simpa only [Nat.mul_comm L p] using hcap)
      exact ⟨hd.trans (Nat.mul_comm L p), Or.inr ⟨ho, he, hres⟩, hunique⟩
  have hfield := hr.symm.trans hlocal.1
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := φ.toLinearMap) ((hdeg.trans hsum).trans hfield.symm)).mpr hsurj
  exact ⟨E, hsep, hfield, ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩, w, hwo,
    hlocal.2.1, fun q hq => congrArg Subtype.val (hlocal.2.2 ⟨q, hq⟩)⟩

/-- A prime-to-characteristic error order forces total ramification, including
when the original input has order divisible by the characteristic. -/
theorem exists_branch_of_order_obstruction {A K Ω : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (p : ℕ) [Fact p.Prime] [CharP K p] (v : HeightOneSpectrum A) {f a : K}
    {m n L : ℕ} (hm : 0 < m) (hn : 0 < n) (hm' : ¬ p ∣ m) (hsum : m+n = p*L)
    (hL : 0 < L) (hLp : L.Coprime p) (hf : 1 < v.valuation K f)
    (hcop : L.Coprime (n * (WithZero.log (v.valuation K f)).natAbs))
    (hdom : v.valuation K f ^ (n*n) < v.valuation K (f^n - a^p) ^ (m+n))
    (ho : p.Coprime (WithZero.log (v.valuation K (f^n - a^p))).natAbs) :
    ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = p*L ∧
      Nonempty (FactorCover.Ring f m n ≃ₐ[K] E) ∧
      (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
       ∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal ∧
         w.asIdeal.ramificationIdx A = p*L ∧ w.asIdeal.inertiaDeg A = 1 ∧
         ∀ q ∈ v.asIdeal.primesOver (integralClosure A E), q = w.asIdeal) := by
  obtain ⟨E, hsep, hdeg, hequiv, w, hw, hc, huniq⟩ :=
    exists_branch_of_wild_approximation (Ω := Ω) p v hm hn hm' hsum hL hLp hf hcop hdom (Or.inl ho)
  obtain ⟨_, he, hres⟩ := hc.resolve_right (fun h => h.1 ho)
  exact ⟨E, hsep, hdeg, hequiv, w, hw, he, hres, huniq⟩

/-- An imperfect leading residue forces the other wild profile. The old pole
size accounts for `L` in ramification, and the residue supplies `p`. -/
theorem exists_branch_of_residue_obstruction {A K Ω : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (v : HeightOneSpectrum A) {f a s : K}
    {m n L : ℕ} (hm : 0 < m) (hn : 0 < n) (hm' : ¬ p ∣ m) (hsum : m+n = p*L)
    (hL : 0 < L) (hLp : L.Coprime p) (hf : 1 < v.valuation K f)
    (hcop : L.Coprime (n * (WithZero.log (v.valuation K f)).natAbs))
    (hdom : v.valuation K f ^ (n*n) < v.valuation K (f^n - a^p) ^ (m+n))
    (hu : v.valuation K (s^p * (f^n - a^p)) = 1)
    (hres : ∀ x : v.asIdeal.ResidueField, x^p ≠ boundaryResidue v hu.le) :
    ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = p*L ∧
      Nonempty (FactorCover.Ring f m n ≃ₐ[K] E) ∧
      (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
       ∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal ∧
         w.asIdeal.ramificationIdx A = L ∧ w.asIdeal.inertiaDeg A = p ∧
         ∀ q ∈ v.asIdeal.primesOver (integralClosure A E), q = w.asIdeal) := by
  obtain ⟨E, hsep, hdeg, heqv, w, hw, hc, huniq⟩ :=
    exists_branch_of_wild_approximation (Ω := Ω) p v hm hn hm' hsum hL hLp hf hcop hdom
      (Or.inr ⟨s, hu, hres⟩)
  have hval : v.valuation K s ^ p * v.valuation K (f^n-a^p) = 1 := by
    simpa only [map_mul, map_pow] using hu
  have hne : v.valuation K s ^ p * v.valuation K (f^n-a^p) ≠ 0 := hval ▸ one_ne_zero
  have hv := congrArg WithZero.log hval
  rw [WithZero.log_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    WithZero.log_pow, Int.nsmul_eq_mul, WithZero.log_one] at hv
  have hd : (p : ℤ) ∣ WithZero.log (v.valuation K (f^n-a^p)) :=
    ⟨-WithZero.log (v.valuation K s), by linarith⟩
  have hnot : ¬ p.Coprime (WithZero.log (v.valuation K (f^n-a^p))).natAbs := by
    intro h
    apply hp.out.coprime_iff_not_dvd.mp h
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  obtain ⟨_, he, hr⟩ := hc.resolve_left (fun h => hnot h.1)
  exact ⟨E, hsep, hdeg, heqv, w, hw, he, hr, huniq⟩

end HereditaryAtomicity.PrimeCounterexample.BalancedCover

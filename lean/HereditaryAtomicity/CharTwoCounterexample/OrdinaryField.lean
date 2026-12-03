import HereditaryAtomicity.CharTwoCounterexample.OrdinaryCover
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.Data.Int.WithZero
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The generic and affine ordinary extension

A monic polynomial with a Newton side of primitive slope gives a field over
the old function field. Monicity also descends the domain property to the
affine quotient and its extensions of constants.
-/

namespace HereditaryAtomicity.CharTwoCounterexample.OrdinaryCover

open Polynomial
open scoped Polynomial TensorProduct WithZero NNReal

/-- Equality in a product of positive lower bounds forces equality in both factors. -/
private theorem eq_left_of_mul_eq_of_le {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (haA : a ≤ A) (hbB : b ≤ B) (hmul : a * b = A * B) : a = A := by
  apply haA.eq_of_not_lt
  intro hlt
  have h : a * b < A * B :=
    (mul_lt_mul_of_pos_right hlt hb).trans_le (mul_le_mul_of_nonneg_left hbB (ha.trans haA))
  exact h.ne hmul

/-- One Newton side of primitive slope excludes every proper positive-degree monic factor.
The radius is allowed to lie outside the coefficient field's value group. -/
theorem irreducible_of_primitive_gauss_side
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hna : IsNonarchimedean v)
    {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M) (p : K[X])
    (hp : p.Monic) (hd : p.natDegree = M) (hzero : v (p.coeff 0) = c ^ M)
    (hside : ∀ i, v (p.coeff i) * c ^ i ≤ c ^ M)
    (hden : ∀ a : K, ∀ n : ℕ, v a = c ^ n → M ∣ n) : Irreducible p := by
  have norm_eq : p.gaussNorm v c = c ^ M := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := p.exists_eq_gaussNorm v c
      exact hi.trans_le (hside i)
    · simpa [hzero] using p.le_gaussNorm v hc.le 0
  apply hp.irreducible_iff_natDegree.mpr
  refine ⟨?_, ?_⟩
  · rintro rfl
    simp at hd
    omega
  · intro f g hf hg hfg
    have hd' : f.natDegree + g.natDegree = M := by
      rw [← hf.natDegree_mul hg, hfg, hd]
    have hm : c ^ f.natDegree * c ^ g.natDegree = f.gaussNorm v c * g.gaussNorm v c := by
      rw [← pow_add, hd', ← Polynomial.gaussNorm_mul hna hc, hfg, norm_eq]
    have lead (q : K[X]) (hq : q.Monic) : c ^ q.natDegree ≤ q.gaussNorm v c := by
      simpa only [coeff_natDegree, hq.leadingCoeff, map_one, one_mul] using
        q.le_gaussNorm v hc.le q.natDegree
    have hfN := eq_left_of_mul_eq_of_le (pow_nonneg hc.le _) (pow_pos hc _)
      (lead f hf) (lead g hg) hm
    have hcprod : v (f.coeff 0) * v (g.coeff 0) = f.gaussNorm v c * g.gaussNorm v c := by
      rw [← map_mul, ← mul_coeff_zero, hfg, hzero, ← hm, ← pow_add, hd']
    have hgpos : 0 < v (g.coeff 0) := by
      by_contra! hn
      have hz := le_antisymm hn (v.nonneg _)
      rw [hz, mul_zero, ← hm] at hcprod
      exact (mul_pos (pow_pos hc _) (pow_pos hc _)).ne hcprod
    have constTerm (q : K[X]) : v (q.coeff 0) ≤ q.gaussNorm v c := by
      simpa only [pow_zero, mul_one] using q.le_gaussNorm v hc.le 0
    have hcN := eq_left_of_mul_eq_of_le (v.nonneg _) hgpos
      (constTerm f) (constTerm g) hcprod
    have hdvd := hden _ _ (hcN.trans hfN.symm)
    rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
    · exact Or.inl h0
    · have := Nat.le_of_dvd hpos hdvd
      exact Or.inr (by omega)


/-- Scale a discrete absolute value by the Newton denominator so that both
the radius and all coefficient values are given by integer powers of two. -/
theorem exists_discrete_gauss_weights {K : Type*} [Field K]
    (v : Valuation K ℤᵐ⁰) {M : ℕ} (hM : M ≠ 0) {e : K} (he : v e ≠ 0)
    (hc : M.Coprime (WithZero.log (v e)).natAbs) :
    ∃ (w : AbsoluteValue K ℝ) (c : ℝ), IsNonarchimedean w ∧ 0 < c ∧
      w e = c ^ M ∧ (∀ (a : K) (n : ℕ), w a = c ^ n → M ∣ n) ∧
      ∀ (a : K) (i : ℕ), i ≤ M → v a ^ M ≤ v e ^ (M-i) →
        w a * c ^ i ≤ c ^ M := by
  let f := WithZeroMulInt.toNNReal (by norm_num : (2 : ℝ≥0) ≠ 0)
  have hmono : StrictMono f := WithZeroMulInt.toNNReal_strictMono (by norm_num)
  let W (x : K) : ℝ := f (v x ^ M)
  have hnonarch : IsNonarchimedean W := by
    intro a b
    change ((f (v (a+b)^M) : ℝ≥0) : ℝ) ≤ max (f (v a ^ M) : ℝ) (f (v b ^ M) : ℝ)
    have mono : Monotone (fun z : ℤᵐ⁰ => (f (z ^ M) : ℝ)) :=
      fun _ _ h => NNReal.coe_le_coe.mpr (hmono.monotone (pow_le_pow_left₀ zero_le h M))
    exact (mono (v.map_add a b)).trans_eq mono.map_max
  let w : AbsoluteValue K ℝ := {
    toFun := W
    map_mul' := by intro x y; simp [W, map_mul, mul_pow]
    nonneg' := fun x => NNReal.coe_nonneg _
    eq_zero' := by intro x; simp [W, hM]
    add_le' := by
      intro x y
      have hx : 0 ≤ W x := NNReal.coe_nonneg _
      have hy : 0 ≤ W y := NNReal.coe_nonneg _
      exact (hnonarch x y).trans (max_le (le_add_of_nonneg_right hy) (le_add_of_nonneg_left hx)) }
  let c : ℝ := f (v e)
  refine ⟨w, c, hnonarch, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < f (v e) from WithZeroMulInt.toNNReal_pos _ he)
  · change (f (v e ^ M) : ℝ) = (f (v e) : ℝ) ^ M
    simp
  · intro a n h
    have hn : f (v a ^ M) = f (v e ^ n) := by
      apply NNReal.coe_injective
      simpa only [map_pow, NNReal.coe_pow] using (show (f (v a ^ M) : ℝ) = (f (v e) : ℝ)^n from h)
    have hd := congrArg (fun x : ℤᵐ⁰ => (WithZero.log x).natAbs) (hmono.injective hn)
    simp only [WithZero.log_pow, Int.nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at hd
    exact hc.dvd_of_dvd_mul_right ⟨_, hd.symm⟩
  · intro a i hi ha
    have h := mul_le_mul_of_nonneg_right (hmono.monotone ha) (show 0 ≤ f (v e) ^ i from zero_le)
    rw [map_pow f (v e) (M-i), ← pow_add, Nat.sub_add_cancel hi] at h
    change (f (v a ^ M) : ℝ) * (f (v e) : ℝ) ^ i ≤ (f (v e) : ℝ)^M
    exact_mod_cast h

/-- A discrete valuation and a single Newton side with coprime endpoint orders
give irreducibility over the field, including in positive characteristic. -/
theorem irreducible_of_primitive_newton_side
    {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {M : ℕ} (p : K[X])
    (hp : p.Monic) (hd : p.natDegree = M) (hM : 0 < M)
    (h0 : p.coeff 0 ≠ 0) (hcop : M.Coprime (WithZero.log (v (p.coeff 0))).natAbs)
    (hside : ∀ i, 0 < i → i < M → v (p.coeff i) ^ M ≤ v (p.coeff 0) ^ (M - i)) :
    Irreducible p := by
  obtain ⟨w, c, hw, hc, hconst, hden, hle⟩ :=
    exists_discrete_gauss_weights v hM.ne' ((map_ne_zero v).mpr h0) hcop
  apply irreducible_of_primitive_gauss_side w hw hc hM p hp hd hconst _ hden
  intro i
  rcases lt_trichotomy i M with hlt | rfl | hgt
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp [hconst]
    · exact hle _ i hlt.le (hside i hpos hlt)
  · simp [← hd, hp.leadingCoeff]
  · rw [coeff_eq_zero_of_natDegree_lt (hd ▸ hgt), map_zero, zero_mul]
    positivity

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K]

/-- A monic polynomial that becomes prime under an embedding was already prime. -/
theorem prime_of_monic_map_prime (j : R →+* S) (hj : Function.Injective j)
    (p : R[X]) (hp : p.Monic) (hprime : Prime (p.map j)) : Prime p := by
  refine ⟨fun h => hprime.ne_zero (by simp [h]), fun h => hprime.not_isUnit (h.map (Polynomial.mapRingHom j)), ?_⟩
  intro f g hdiv
  have hdiv' := Polynomial.map_dvd j hdiv
  rw [Polynomial.map_mul] at hdiv'
  exact (hprime.dvd_or_dvd hdiv').imp (map_dvd_map j hj hp).mp (map_dvd_map j hj hp).mp

/-- Domain descent for an affine stage from its generic polynomial over a field. -/
theorem adjoinRoot_domain_of_monic_map_irreducible (j : R →+* K) (hj : Function.Injective j)
    (p : R[X]) (hp : p.Monic) (hirr : Irreducible (p.map j)) : IsDomain (AdjoinRoot p) :=
  AdjoinRoot.isDomain_of_prime (prime_of_monic_map_prime j hj p hp hirr.prime)

/-- The affine presentation after a constant extension is integral if the
corresponding monic polynomial over a field containing the old geometric stage
is irreducible. -/
theorem domain_tensor_adjoinRoot_of_monic_map_irreducible
    {k T : Type*} [CommRing k] [CommRing T] [Algebra k R] [Algebra k T]
    (j : T ⊗[k] R →+* K) (hj : Function.Injective j)
    (p : R[X]) (hp : p.Monic)
    (hirr : Irreducible ((p.map (Algebra.TensorProduct.includeRight.toRingHom :
      R →+* T ⊗[k] R)).map j)) : IsDomain (T ⊗[k] AdjoinRoot p) := by
  let b : R →+* T ⊗[k] R := Algebra.TensorProduct.includeRight.toRingHom
  let q := p.map b
  let := adjoinRoot_domain_of_monic_map_irreducible j hj q (hp.map b) hirr
  let e := AdjoinRoot.tensorAlgEquiv (R := k) (T := T) p q rfl
  exact MulEquiv.isDomain _ e.toRingEquiv.toMulEquiv

/-- Scalar extension sends the ordinary polynomial to the ordinary polynomial
with the images of exactly the same coefficient slots. -/
theorem map_phi (j : R →+* S) (slots : Finset ℕ) (h : ℕ → R) (β η α : R) (ℓ : ℕ) :
    (phi slots h β η α ℓ).map j =
      phi slots (fun i => j (h i)) (j β) (j η) (j α) ℓ := by
  simp [phi, evenPart, Polynomial.map_sum]

/-- An irreducible polynomial of odd degree defines a separable root in characteristic two. -/
theorem separable_of_irreducible_odd_natDegree [CharP K 2] {p : K[X]}
    (hp : Irreducible p) (hodd : Odd p.natDegree) : p.Separable := by
  apply (separable_iff_derivative_ne_zero hp).2
  rintro hzero
  obtain ⟨m, hm⟩ := hodd
  have hcoeff := congrArg (fun q : K[X] => q.coeff (2 * m)) hzero
  change p.derivative.coeff (2 * m) = 0 at hcoeff
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  rw [coeff_derivative, ← hm] at hcoeff
  have hcast : ((2 * m : ℕ) : K) + 1 = 1 := by simp [h2]
  rw [hcast, mul_one] at hcoeff
  exact (leadingCoeff_ne_zero.mpr hp.ne_zero) hcoeff

/-- The coprime pole order makes the actual defining polynomial irreducible over
the old function field. The coefficient condition is the single Newton side
in the discrete normalization. -/
theorem irreducible_cover_of_single_side (v : Valuation K ℤᵐ⁰)
    (slots : Finset ℕ) (h : ℕ → K) (β η α e : K) (ℓ H : ℕ)
    (h8 : 8 ≤ H) (hslots : ∀ i ∈ slots, slotDegree i ≤ H) (hM : H < 2 * ℓ + 1)
    (he : e ≠ 0) (hcop : (2 * ℓ + 1).Coprime (WithZero.log (v e)).natAbs)
    (hside : ∀ i, 0 < i → i < 2 * ℓ + 1 →
      v ((low slots h β η α 0).coeff i) ^ (2 * ℓ + 1) ≤ v e ^ (2 * ℓ + 1 - i)) :
    Irreducible (phi slots h β η α ℓ - C e) := by
  let P := phi slots h β η α ℓ - C e
  have hdeg := cover_isMonicOfDegree slots h β η α ℓ e H h8 hslots hM
  have hP0 : P.coeff 0 = -e := by simp [P, coeff_phi_zero]
  have hval : v (P.coeff 0) = v e := by rw [hP0, v.map_neg]
  apply irreducible_of_primitive_newton_side v P hdeg.monic hdeg.natDegree_eq
    (by omega) (by simpa [hP0] using he) (by rwa [hval])
  intro i hi hiM
  have hc : P.coeff i = (low slots h β η α 0).coeff i := by
    have hphi : phi slots h β η α ℓ = X ^ (2 * ℓ + 1) + low slots h β η α 0 := by
      simpa using cover_eq_X_pow_add_low slots h β η α ℓ 0
    simp [P, hphi, coeff_X_pow, coeff_C, hi.ne', hiM.ne]
  rw [hc, hval]
  exact hside i hi hiM

/-- A geometric constant extension of the affine quotient has no zero divisors:
the single-side test is imposed on a discrete place of the extended old function
field. In particular T can be an algebraic closure of the finite constant field. -/
theorem tensor_stage_domain_of_single_side
    {k T : Type*} [CommRing k] [CommRing T] [Algebra k R] [Algebra k T] [Nontrivial R]
    (j : T ⊗[k] R →+* K) (hj : Function.Injective j) (v : Valuation K ℤᵐ⁰)
    (slots : Finset ℕ) (h : ℕ → R) (β η α e : R) (ℓ H : ℕ)
    (h8 : 8 ≤ H) (hslots : ∀ i ∈ slots, slotDegree i ≤ H) (hM : H < 2 * ℓ + 1)
    (he : j (1 ⊗ₜ[k] e) ≠ 0)
    (hcop : (2 * ℓ + 1).Coprime (WithZero.log (v (j (1 ⊗ₜ[k] e)))).natAbs)
    (hside : ∀ i, 0 < i → i < 2 * ℓ + 1 →
      v ((low slots (fun a => j (1 ⊗ₜ[k] h a)) (j (1 ⊗ₜ[k] β))
        (j (1 ⊗ₜ[k] η)) (j (1 ⊗ₜ[k] α)) 0).coeff i) ^ (2 * ℓ + 1) ≤
      v (j (1 ⊗ₜ[k] e)) ^ (2 * ℓ + 1 - i)) :
    IsDomain (T ⊗[k] Stage slots h β η α ℓ e) := by
  let b : R →+* T ⊗[k] R := Algebra.TensorProduct.includeRight.toRingHom
  apply domain_tensor_adjoinRoot_of_monic_map_irreducible j hj _
    (cover_isMonicOfDegree slots h β η α ℓ e H h8 hslots hM).monic
  rw [Polynomial.map_map, Polynomial.map_sub, map_phi, Polynomial.map_C]
  exact irreducible_cover_of_single_side v slots _ _ _ _ _ ℓ H h8 hslots hM he hcop hside

open IsDedekindDomain

/-- Every finite separable field containing a root on the indicated single
Newton side has degree at least its reduced denominator. A prolongation is
constructed in the actual normalization of the old Dedekind ring. -/
theorem normalization_place_of_single_side
    {A K L ι : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (v : HeightOneSpectrum A) (s : Finset ι) (a : ι → K) (n : ι → ℕ)
    {e : K} {t : L} {M : ℕ} (he : 0 < v.valuation K e)
    (hcop : M.Coprime (WithZero.log (v.valuation K e)).natAbs)
    (hn : ∀ i ∈ s, n i < M)
    (ha : ∀ i ∈ s, v.valuation K (a i) ^ M < v.valuation K e ^ (M - n i))
    (ht : algebraMap K L e = t ^ M + ∑ i ∈ s, algebraMap K L (a i) * t ^ n i) :
    M ≤ Module.finrank K L ∧ (Module.finrank K L ≤ M →
      ∃ q : v.asIdeal.primesOver (integralClosure A L),
        q.1.ramificationIdx A = M ∧ q.1.inertiaDeg A = 1 ∧
        ∀ q' : v.asIdeal.primesOver (integralClosure A L), q' = q) := by
  classical
  let B := ↥(integralClosure A L)
  have : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have : Module.Finite A B := IsIntegralClosure.finite A K L B
  have : Module.IsTorsionFree A L := Module.IsTorsionFree.trans_faithfulSMul A K L
  have : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A L
  let : Fintype (v.asIdeal.primesOver B) := (Algebra.QuasiFinite.finite_primesOver v.asIdeal).fintype
  obtain ⟨q⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver B))
  let w : HeightOneSpectrum B := ⟨q.1, q.property.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q.1⟩
  have : w.asIdeal.LiesOver v.asIdeal := q.property.2
  have hdiv := dvd_ramificationIdx_of_single_side v w s a n he hcop hn ha ht
  have hweight : ∀ r : v.asIdeal.primesOver B,
      0 ≤ r.1.ramificationIdx A * r.1.inertiaDeg A := fun _ => Nat.zero_le _
  have hrank := IsFractionRing.finrank_eq A K B L
  refine ⟨?_, ?_⟩
  · calc
      M ≤ q.1.ramificationIdx A := Nat.le_of_dvd (q.1.ramificationIdx_pos A) hdiv
      _ ≤ q.1.ramificationIdx A * q.1.inertiaDeg A :=
        Nat.le_mul_of_pos_right _ (q.1.inertiaDeg_pos A)
      _ ≤ ∑ r : v.asIdeal.primesOver B, r.1.ramificationIdx A * r.1.inertiaDeg A :=
        Finset.single_le_sum (fun r _ => hweight r) (Finset.mem_univ q)
      _ = Module.finrank A B := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal B
      _ = Module.finrank K L := (IsFractionRing.finrank_eq A K B L).symm
  · intro hdeg
    have htotal := totally_ramified_of_index_dvd_and_rank_le v.asIdeal q hdiv
      (hrank.ge.trans hdeg)
    exact ⟨q, htotal.1, htotal.2.1, htotal.2.2.2⟩

/-- A monic separable irreducible polynomial presents a separable extension of its degree. -/
theorem adjoinRoot_separable_and_finrank {K : Type*} [Field K] (q : K[X])
    [Fact (Irreducible q)] (hm : q.Monic) (hs : q.Separable) :
    Algebra.IsSeparable K (AdjoinRoot q) ∧ Module.finrank K (AdjoinRoot q) = q.natDegree := by
  let B := AdjoinRoot.powerBasis hm.ne_zero
  have hgen : IsSeparable K B.gen := by
    change (minpoly K (AdjoinRoot.powerBasis hm.ne_zero).gen).Separable
    rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hm]
    exact hs
  constructor
  · refine ⟨fun x => mem_separableClosure_iff.mp ?_⟩
    have hle : Algebra.adjoin K {B.gen} ≤ (separableClosure K (AdjoinRoot q)).toSubalgebra :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_separableClosure_iff.mpr hgen))
    rw [B.adjoin_gen_eq_top] at hle
    exact hle (Algebra.mem_top)
  · exact finrank_quotient_span_eq_natDegree

/-- The actual generic ordinary field is separable of the prescribed degree, and
the normalization of the old chart of infinity has exactly one prime above
the distinguished old point. Its two local degrees are M and one. -/
theorem ordinary_field_at_infinity {A : Type*} [CommRing A] [IsDedekindDomain A]
    [Algebra A K] [IsFractionRing A K] [CharP K 2]
    (v : HeightOneSpectrum A) (slots : Finset ℕ) (h : ℕ → K)
    (β η α e : K) (ℓ H : ℕ) (h8 : 8 ≤ H) (hslots : ∀ i ∈ slots, slotDegree i ≤ H)
    (hM : H < 2 * ℓ + 1) (he : e ≠ 0)
    (hcop : (2 * ℓ + 1).Coprime (WithZero.log (v.valuation K e)).natAbs)
    (hside : ∀ i, 0 < i → i < 2 * ℓ + 1 →
      v.valuation K ((low slots h β η α 0).coeff i) ^ (2 * ℓ + 1) <
      v.valuation K e ^ (2 * ℓ + 1 - i)) :
    let L := Stage slots h β η α ℓ e
    Algebra.IsSeparable K L ∧ Module.finrank K L = 2 * ℓ + 1 ∧
      ∃ q : v.asIdeal.primesOver (integralClosure A L),
        q.1.ramificationIdx A = 2 * ℓ + 1 ∧ q.1.inertiaDeg A = 1 ∧
        ∀ q' : v.asIdeal.primesOver (integralClosure A L), q' = q := by
  let M := 2 * ℓ + 1
  let P := phi slots h β η α ℓ - C e
  let L := AdjoinRoot P
  let t : L := AdjoinRoot.root P
  let Q := low slots h β η α 0
  have hdeg := cover_isMonicOfDegree slots h β η α ℓ e H h8 hslots hM
  have hirr : Irreducible P := irreducible_cover_of_single_side (v.valuation K) slots h β η α e ℓ H
    h8 hslots hM he hcop (fun i h1 h2 => (hside i h1 h2).le)
  let : Fact (Irreducible P) := ⟨hirr⟩
  have hsep : P.Separable := separable_of_irreducible_odd_natDegree hirr
    (hdeg.natDegree_eq ▸ ⟨ℓ, rfl⟩)
  obtain ⟨hseparable, hrank⟩ := adjoinRoot_separable_and_finrank P hdeg.monic hsep
  have hdegL : Module.finrank K L = M := hrank.trans hdeg.natDegree_eq
  refine ⟨hseparable, hdegL, ?_⟩
  let : Algebra.IsSeparable K L := hseparable
  let : FiniteDimensional K L := hdeg.monic.finite_adjoinRoot
  have hz := AdjoinRoot.aeval_eq (f := P) P
  rw [AdjoinRoot.mk_self] at hz
  change aeval t (phi slots h β η α ℓ - C e) = 0 at hz
  rw [map_sub, aeval_C] at hz
  have ht : algebraMap K L e = t ^ M + ∑ i ∈ Q.support, algebraMap K L (Q.coeff i) * t ^ i := by
    rw [← sub_eq_zero.mp hz]
    have hphi : phi slots h β η α ℓ = X ^ M + Q := by
      simpa only [C_0, sub_zero] using cover_eq_X_pow_add_low slots h β η α ℓ 0
    rw [hphi, map_add, map_pow, aeval_X, aeval_def, eval₂_eq_sum]
    rfl
  have hQdeg : Q.natDegree < M := (natDegree_low_le slots h β η α 0 H h8 hslots).trans_lt hM
  have hQzero : Q.coeff 0 = 0 := by simp [Q, coeff_low, slotDegree]
  have hval0 : 0 < v.valuation K e := pos_iff_ne_zero.mpr ((_root_.map_ne_zero _).mpr he)
  apply (normalization_place_of_single_side v Q.support Q.coeff id hval0 hcop
    (fun i hi => (le_natDegree_of_mem_supp i hi).trans_lt hQdeg) _ ht).2 hdegL.le
  intro i hi
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun hi0 => (mem_support_iff.mp hi) (hi0 ▸ hQzero)
  exact hside i hi0 ((le_natDegree_of_mem_supp i hi).trans_lt hQdeg)

/-- For a finite list of coefficients strictly smaller than the endpoint at the
old place, the strict inequalities defining a single Newton side all hold at a
single arbitrarily large allowed ordinary degree. Values equal to zero are allowed. -/
theorem exists_prime_single_side_degree {ι : Type*} (s : Finset ι)
    (a : ι → ℤᵐ⁰) (n : ι → ℕ) {e : ℤᵐ⁰} (he : 1 < e)
    (ha : ∀ i ∈ s, a i < e) (N : ℕ) :
    ∃ ℓ > N, ℓ.Prime ∧ Odd ℓ ∧ (2 * ℓ + 1).Coprime e.log.natAbs ∧
      ∀ i ∈ s, n i < 2 * ℓ + 1 ∧ a i ^ (2 * ℓ + 1) < e ^ (2 * ℓ + 1 - n i) := by
  have he0 : e ≠ 0 := (zero_lt_one.trans he).ne'
  have hP : 0 < e.log := (WithZero.lt_log_iff_exp_lt he0).mpr (by simpa using he)
  let H := s.sup n
  have hnat : (0 : ℕ) < e.log.natAbs := Int.natAbs_pos.mpr hP.ne'
  obtain ⟨ℓ, hℓ, hp, ho, hcop⟩ := exists_prime_coprime_ordinary_degree e.log.natAbs
    (max N ((H + 1) * (e.log.natAbs + 1))) hnat
  have hsize := (le_max_right N _).trans_lt hℓ
  refine ⟨ℓ, (le_max_left ..).trans_lt hℓ, hp, ho, hcop, fun i hi => ?_⟩
  have hiH : n i ≤ H := Finset.le_sup hi
  have hH : H + 1 ≤ (H + 1) * (e.log.natAbs + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hn : n i < 2 * ℓ + 1 := by omega
  refine ⟨hn, ?_⟩
  rcases eq_or_ne (a i) 0 with h0 | hai
  · rw [h0, zero_pow (by omega : 2 * ℓ + 1 ≠ 0)]
    exact pow_pos (zero_lt_one.trans he) _
  have hc := (WithZero.log_lt_log hai he0).mpr (ha i hi)
  have hgap : (a i).log ≤ e.log - 1 := by omega
  have hprod : n i * e.log.natAbs < 2 * ℓ + 1 :=
    calc
      n i * e.log.natAbs ≤ (H + 1) * (e.log.natAbs + 1) :=
        Nat.mul_le_mul (hiH.trans (Nat.le_succ _)) (Nat.le_succ _)
      _ < ℓ := hsize
      _ ≤ 2 * ℓ + 1 := by omega
  have hprodZ : (n i : ℤ) * e.log < (↑(2 * ℓ + 1 : ℕ) : ℤ) := by
    have hcast : (↑e.log.natAbs : ℤ) = e.log := by rw [Int.natCast_natAbs, abs_of_nonneg hP.le]
    rw [← hcast]
    exact_mod_cast hprod
  apply (WithZero.log_lt_log (pow_ne_zero _ hai) (pow_ne_zero _ he0)).mp
  simp only [WithZero.log_pow, Int.nsmul_eq_mul, Nat.cast_sub hn.le]
  calc
    _ ≤ (↑(2 * ℓ + 1 : ℕ) : ℤ) * (e.log - 1) := mul_le_mul_of_nonneg_left hgap (by positivity)
    _ < _ := by nlinarith

/-- The chosen degree is independent of the values of all three new constants.
Only the old finite list, the upper bound on its exponents and the old endpoint
are used before those constants are chosen. -/
theorem exists_ordinary_degree_uniform (v : Valuation K ℤᵐ⁰)
    (slots : Finset ℕ) (h : ℕ → K) (e : K) (H N : ℕ) (h8 : 8 ≤ H)
    (hslots : ∀ j ∈ slots, slotDegree j ≤ H) (he : 1 < v e)
    (hold : ∀ j ∈ slots, v (h j) < v e) :
    ∃ ℓ > N, ℓ.Prime ∧ Odd ℓ ∧ H < 2 * ℓ + 1 ∧
      (2 * ℓ + 1).Coprime (WithZero.log (v e)).natAbs ∧
      ∀ β η α : K, v β ≤ 1 → v η ≤ 1 → v α ≤ 1 →
      ∀ i, 0 < i → i < 2 * ℓ + 1 →
        v ((low slots h β η α 0).coeff i) ^ (2 * ℓ + 1) < v e ^ (2 * ℓ + 1 - i) := by
  let U := max 1 (slots.sup fun j => v (h j))
  have hsup : slots.sup (fun j => v (h j)) < v e :=
    (Finset.sup_lt_iff (zero_lt_one.trans he)).mpr hold
  have hU : U < v e := max_lt he hsup
  have hU1 : 1 ≤ U := le_max_left _ _
  have hcoeff (β η α : K) (hβ : v β ≤ 1) (hη : v η ≤ 1) (hα : v α ≤ 1) (n : ℕ) :
      v ((low slots h β η α 0).coeff n) ≤ U := by
    have hterm (k : ℕ) (c : K) (hc : v c ≤ U) : v (if n = k then c else 0) ≤ U := by
      split <;> simp_all
    have hs := v.map_sum_le (s := slots) (f := fun j => if n = slotDegree j then h j else 0)
      (fun i hi => hterm _ _ ((Finset.le_sup (f := fun j => v (h j)) hi).trans (le_max_right ..)))
    have hone : v (1 : K) ≤ U := by simpa only [map_one] using hU1
    rw [coeff_low]
    simp only [ite_self, sub_zero]
    exact v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le (v.map_add_le (hterm 2 β (hβ.trans hU1)) (hterm 4 1 hone))
        (hterm 8 1 hone)) hs) (hterm 3 η (hη.trans hU1))) (hterm 1 α (hα.trans hU1))
  obtain ⟨ℓ, hℓ, hp, ho, hcop, hsmall⟩ := exists_prime_single_side_degree
    (Finset.range (H + 1)) (fun _ => U) id he (fun _ _ => hU) (max N H)
  refine ⟨ℓ, (le_max_left ..).trans_lt hℓ, hp, ho, by omega, hcop, ?_⟩
  intro β η α hβ hη hα i _ hi
  by_cases hiH : i ≤ H
  · have hi' : i ∈ Finset.range (H + 1) := Finset.mem_range.mpr (by omega)
    exact (pow_le_pow_left₀ zero_le (hcoeff β η α hβ hη hα i) _).trans_lt (hsmall i hi').2
  · rw [coeff_eq_zero_of_natDegree_lt
      ((natDegree_low_le slots h β η α 0 H h8 hslots).trans_lt (by omega : H < i)),
      map_zero, zero_pow (by omega : 2 * ℓ + 1 ≠ 0)]
    exact pow_pos (zero_lt_one.trans he) _

/-- Given an old place and strictly smaller old generators, arbitrarily large
prime choices yield an ordinary extension of the exact degree, with a single
totally ramified prolongation and trivial residue extension. The degree can be
selected before all three constants. Finite-field constants satisfy the three
valuation bounds by `FiniteField.valuation_algebraMap_le_one`. -/
theorem exists_ordinary_field_at_infinity {A : Type*} [CommRing A] [IsDedekindDomain A]
    [Algebra A K] [IsFractionRing A K] [CharP K 2]
    (v : HeightOneSpectrum A) (slots : Finset ℕ) (h : ℕ → K) (e : K)
    (H N : ℕ) (h8 : 8 ≤ H) (hslots : ∀ j ∈ slots, slotDegree j ≤ H)
    (he : 1 < v.valuation K e) (hold : ∀ j ∈ slots, v.valuation K (h j) < v.valuation K e) :
    ∃ ℓ > N, ℓ.Prime ∧ Odd ℓ ∧
      ∀ β η α : K, v.valuation K β ≤ 1 → v.valuation K η ≤ 1 → v.valuation K α ≤ 1 →
        let L := Stage slots h β η α ℓ e
        Irreducible (phi slots h β η α ℓ - C e) ∧ Algebra.IsSeparable K L ∧
        Module.finrank K L = 2 * ℓ + 1 ∧
        ∃ q : v.asIdeal.primesOver (integralClosure A L),
          q.1.ramificationIdx A = 2 * ℓ + 1 ∧ q.1.inertiaDeg A = 1 ∧
          ∀ q' : v.asIdeal.primesOver (integralClosure A L), q' = q := by
  obtain ⟨ℓ, hℓ, hp, ho, hM, hcop, hside⟩ :=
    exists_ordinary_degree_uniform (v.valuation K) slots h e H N h8 hslots he hold
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  refine ⟨ℓ, hℓ, hp, ho, ?_⟩
  intro β η α hβ hη hα
  have hbound := hside β η α hβ hη hα
  exact ⟨irreducible_cover_of_single_side (v.valuation K) slots h β η α e ℓ H h8 hslots hM he0 hcop
    (fun i h1 h2 => (hbound i h1 h2).le),
    ordinary_field_at_infinity v slots h β η α e ℓ H h8 hslots hM he0 hcop hbound⟩

/-- The old geometric affine domain embeds in a discretely valued field. If its
old endpoint dominates the finitely many old generators there, a single choice
of degree gives a domain after the given extension of constants, uniformly for
new coefficients of value at most one. -/
theorem exists_degree_tensor_stage_domain
    {k T : Type*} [CommRing k] [CommRing T] [Algebra k R] [Algebra k T] [Nontrivial R]
    (j : T ⊗[k] R →+* K) (hj : Function.Injective j) (v : Valuation K ℤᵐ⁰)
    (slots : Finset ℕ) (h : ℕ → R) (e : R) (H N : ℕ)
    (h8 : 8 ≤ H) (hslots : ∀ i ∈ slots, slotDegree i ≤ H)
    (he : 1 < v (j (1 ⊗ₜ[k] e))) (hold : ∀ i ∈ slots, v (j (1 ⊗ₜ[k] h i)) < v (j (1 ⊗ₜ[k] e))) :
    ∃ ℓ > N, ℓ.Prime ∧ Odd ℓ ∧ ∀ β η α : R,
      v (j (1 ⊗ₜ[k] β)) ≤ 1 → v (j (1 ⊗ₜ[k] η)) ≤ 1 → v (j (1 ⊗ₜ[k] α)) ≤ 1 →
      IsDomain (T ⊗[k] Stage slots h β η α ℓ e) := by
  obtain ⟨ℓ, hℓ, hp, ho, hM, hcop, hside⟩ := exists_ordinary_degree_uniform v slots
    (fun i => j (1 ⊗ₜ[k] h i)) (j (1 ⊗ₜ[k] e)) H N h8 hslots he hold
  have he0 : j (1 ⊗ₜ[k] e) ≠ 0 := by intro hz; simp [hz] at he
  refine ⟨ℓ, hℓ, hp, ho, ?_⟩
  intro β η α hβ hη hα
  apply tensor_stage_domain_of_single_side j hj v slots h β η α e ℓ H h8 hslots hM he0 hcop
  intro i hi hiM
  exact (hside _ _ _ hβ hη hα i hi hiM).le

end HereditaryAtomicity.CharTwoCounterexample.OrdinaryCover

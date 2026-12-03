import HereditaryAtomicity.CharTwoCounterexample.SmallDivisorDescent
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Ordinary-step descent from an étale divisor fibre

A polynomial of degree `J` can vanish on several nonzero sheets. Their
residue degrees sum to at most `J`. The resulting extra term in the norm
estimate is absorbed by taking the ordinary step sufficiently late for
the fixed dividend.
-/

open Polynomial
open scoped Polynomial BigOperators

namespace HereditaryAtomicity.PrimeCounterexample

/-- The residue degrees of distinct nonzero sheets where a locally primitive
polynomial vanishes are bounded by the degree of that reduced polynomial. -/
theorem sum_natDegree_le_of_distinct_monic_irreducible_dvd {k ι : Type*} [Field k]
    (s : Finset ι) (factor : ι → k[X]) {q : k[X]} (hq : q ≠ 0)
    (hmonic : ∀ i ∈ s, (factor i).Monic)
    (hirr : ∀ i ∈ s, Irreducible (factor i))
    (hinj : Set.InjOn factor s) (hdvd : ∀ i ∈ s, factor i ∣ q) :
    ∑ i ∈ s, (factor i).natDegree ≤ q.natDegree := by
  classical
  rw [← Polynomial.natDegree_prod_of_monic s factor hmonic]
  apply Polynomial.natDegree_le_of_dvd _ hq
  refine Finset.prod_dvd_of_coprime ?_ hdvd
  intro i hi j hj hij
  exact ((hirr i hi).isCoprime_or_dvd (factor j)).resolve_right fun h =>
    hij (hinj hi hj (Polynomial.eq_of_monic_of_associated (hmonic i hi) (hmonic j hj)
      ((hirr i hi).associated_of_dvd (hirr j hj) h)))

/-- Extra orders above a protected prime. The first sum is over the nonzero
sheets of positive excess and the second over all zero-ratio sheets. The
zero sheets can contribute only when the constant coefficient has positive
excess. All orders are measured after dividing by the local content. -/
theorem fibre_excess_le_of_etale_factors {k ι κ : Type*} [Field k]
    (nonzeroSheets : Finset ι) (zeroSheets : Finset κ)
    (factor : ι → k[X]) (zeroDegree : κ → ℕ)
    (excess : ι → ℕ) (zeroExcess : κ → ℕ) {reduction : k[X]} (hred : reduction ≠ 0)
    (hmonic : ∀ i ∈ nonzeroSheets, (factor i).Monic)
    (hirr : ∀ i ∈ nonzeroSheets, Irreducible (factor i))
    (hinj : Set.InjOn factor nonzeroSheets) (hdvd : ∀ i ∈ nonzeroSheets, factor i ∣ reduction)
    {J m R dividendOrder constExcess : ℕ} (hJ : reduction.natDegree ≤ J)
    (horder : ∀ i ∈ nonzeroSheets, excess i ≤ dividendOrder)
    (hzeroDegree : ∑ i ∈ zeroSheets, zeroDegree i ≤ m)
    (hzeroOrder : ∀ i ∈ zeroSheets, zeroExcess i ≤ R)
    (hzero : constExcess = 0 → ∀ i ∈ zeroSheets, zeroExcess i = 0) :
    (∑ i ∈ nonzeroSheets, (factor i).natDegree * excess i) +
      (∑ i ∈ zeroSheets, zeroDegree i * zeroExcess i) ≤ J * dividendOrder + m * R * constExcess := by
  have hnonzero : ∑ i ∈ nonzeroSheets, (factor i).natDegree * excess i ≤ J * dividendOrder := calc
    _ ≤ ∑ i ∈ nonzeroSheets, (factor i).natDegree * dividendOrder :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (horder i hi)
    _ = _ := (Finset.sum_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ ((sum_natDegree_le_of_distinct_monic_irreducible_dvd
      nonzeroSheets factor hred hmonic hirr hinj hdvd).trans hJ)
  apply Nat.add_le_add hnonzero
  by_cases hc : constExcess = 0
  · simp only [hc, mul_zero, Nat.le_zero]
    exact Finset.sum_eq_zero fun i hi => by rw [hzero hc i hi, mul_zero]
  · calc
      _ ≤ ∑ i ∈ zeroSheets, zeroDegree i * R :=
        Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hzeroOrder i hi)
      _ = _ := (Finset.sum_mul ..).symm
      _ ≤ m * R := Nat.mul_le_mul_right _ hzeroDegree
      _ ≤ m * R * constExcess := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hc)

/-- In the ordinary basis the negative ratio slots are positive powers of
the endpoint `x`. A size below that of `x` excludes each occupied slot by
the maximum rule. In the remaining ratio polynomial remove its full power
of `X` at zero; the residual has nonzero constant coefficient. -/
theorem exists_ratio_polynomial_of_small {A B : Type*} [CommRing A] [Nontrivial A]
    [CommRing B] [Algebra A B] {g x y : B} (hg : g ≠ 0)
    (p : A[X]) (slots : Finset ℕ) (coeff : ℕ → A) (oldSize : A → ℝ)
    {divisorSize endpointSize : ℝ} (hsize : 0 ≤ endpointSize) (hcut : divisorSize < endpointSize)
    (hold : ∀ b ≠ 0, 0 ≤ oldSize b)
    (hterms : ∀ j ∈ slots, coeff j ≠ 0 →
      oldSize (coeff j) + (j + 1 : ℕ) * endpointSize ≤ divisorSize)
    (hexpand : g = aeval y p + ∑ j ∈ slots, algebraMap A B (coeff j) * x ^ (j + 1)) :
    ∃ (a : ℕ) (q : A[X]), q.coeff 0 ≠ 0 ∧ a + q.natDegree = p.natDegree ∧
      g = y ^ a * aeval y q := by
  have hcoeff (j : ℕ) (hj : j ∈ slots) : coeff j = 0 := by
    by_contra hne
    have ht := hterms j hj hne
    push_cast at ht
    nlinarith only [ht, hcut, hold _ hne, mul_nonneg (Nat.cast_nonneg j) hsize]
  have hxs : ∑ j ∈ slots, algebraMap A B (coeff j) * x ^ (j + 1) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hcoeff j hj, map_zero, zero_mul]
  have hgp : g = aeval y p := by simpa only [hxs, add_zero] using hexpand
  have hp : p ≠ 0 := fun hz => hg (by simp [hgp, hz])
  obtain ⟨q, hpq, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero, sub_zero] at hpq hndvd
  have hc := mt X_dvd_iff.mpr hndvd
  have hq : q ≠ 0 := fun hz => hc (by simp [hz])
  refine ⟨p.rootMultiplicity 0, q, hc, ?_, ?_⟩
  · simpa only [natDegree_X_pow_mul _ hq, Nat.add_comm q.natDegree] using (congrArg natDegree hpq).symm
  · rw [hgp]
    conv_lhs => rw [hpq]
    simp

/-- Eliminate the top degree using the summed norm inequality and the pole of
the leading term. Sizes use the same normalization on both stages. -/
theorem top_degree_eq_zero_of_ordinary_norm_bounds {J m M R : ℕ}
    {dividendSize endpointSize residualSize constantSize content : ℝ}
    (hM : 2 * m * R ≤ M) (hgrowth : 2 * dividendSize < m * endpointSize)
    (hcontent : content ≤ residualSize) (hconstant : constantSize ≤ residualSize)
    (hnorm : M * (residualSize - content) ≤
      J * dividendSize + (m : ℝ) * R * (constantSize - content))
    (hlead : (J : ℝ) * (m * endpointSize) ≤ M * (residualSize - content)) :
    J = 0 := by
  by_contra hJ
  have hJpos : (0 : ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero hJ
  have hMr : (2 : ℝ) * m * R ≤ M := by exact_mod_cast hM
  have hratio := mul_le_mul_of_nonneg_right hMr (sub_nonneg.mpr hcontent)
  have hconst := mul_le_mul_of_nonneg_left (sub_le_sub_right hconstant content)
    (show 0 ≤ (m : ℝ) * R by positivity)
  have hstrict := mul_lt_mul_of_pos_left hgrowth hJpos
  linarith only [hstrict, hlead, hnorm, hratio, hconst]

/-- The contribution from a finite set of height-one primes to an affine
divisor size, allowing the normalized real weights of the mixed tower. -/
def divisorSizeOn {ι : Type*} (places : Finset ι) (weight order : ι → ℝ) : ℝ :=
  ∑ P ∈ places, weight P * order P

/-- Sum the local estimates with a common nonnegative weight system. -/
theorem weighted_ordinary_norm_bound {ι : Type*} (places : Finset ι)
    (weight normOrder content dividendOrder constantOrder : ι → ℝ)
    (M J m R : ℕ) (hw : ∀ P ∈ places, 0 ≤ weight P)
    (hlocal : ∀ P ∈ places, normOrder P - M * content P ≤
      J * dividendOrder P + (m : ℝ) * R * (constantOrder P - content P)) :
    divisorSizeOn places weight normOrder - M * divisorSizeOn places weight content ≤
      J * divisorSizeOn places weight dividendOrder +
        (m : ℝ) * R * (divisorSizeOn places weight constantOrder - divisorSizeOn places weight content) := by
  simp only [divisorSizeOn, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro P hP
  have h := mul_le_mul_of_nonneg_left (hlocal P hP) (hw P hP)
  linarith only [h]

/-- For the polynomial left after stripping the lowest ratio power, the
weighted local divisor estimates and the leading-term pole force all
nonconstant coefficients to vanish. A finite set of places can give only a
lower bound for the pole sizes of the dividend and constant coefficient. -/
theorem eq_C_of_ordinary_local_norm_bounds {A ι : Type*} [CommRing A] (q : A[X])
    (places : Finset ι) (weight normOrder content dividendOrder constantOrder : ι → ℝ)
    {M m R : ℕ} {residualSize dividendSize endpointSize : ℝ}
    (hw : ∀ P ∈ places, 0 ≤ weight P)
    (hlocal : ∀ P ∈ places, normOrder P - M * content P ≤
      q.natDegree * dividendOrder P + (m : ℝ) * R * (constantOrder P - content P))
    (hnorm : divisorSizeOn places weight normOrder = M * residualSize)
    (hdividend : divisorSizeOn places weight dividendOrder ≤ dividendSize)
    (hcontent : ∀ P ∈ places, content P ≤ constantOrder P)
    (hconstant : divisorSizeOn places weight constantOrder ≤ residualSize)
    (hlead : (q.natDegree : ℝ) * (m * endpointSize) ≤
      M * (residualSize - divisorSizeOn places weight content))
    (hM : 2 * m * R ≤ M) (hgrowth : 2 * dividendSize < m * endpointSize) :
    q = C (q.coeff 0) := by
  apply eq_C_of_natDegree_eq_zero
  apply top_degree_eq_zero_of_ordinary_norm_bounds hM hgrowth _ hconstant _ hlead
  · exact (Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hcontent P hP) (hw P hP)).trans
      hconstant
  · have h := weighted_ordinary_norm_bound places weight normOrder content dividendOrder constantOrder
      M q.natDegree m R hw hlocal
    rw [hnorm, ← mul_sub] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hdividend (Nat.cast_nonneg _)) le_rfl)

/-- Return the actual factorization of a small divisor and reflect divisibility
of its constant coefficient into the old normal ring. The ordinary basis
supplies the displayed polynomial presentation and the two pole estimates.
A map to any Dedekind domain with a zero of the ratio bounds its exponent;
in higher dimension use the height-one local DVR for this target. -/
theorem ordinary_divisor_descends {A B V : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra A B]
    [FaithfulSMul A B] [Algebra.IsIntegral A B] [CommRing V] [IsDedekindDomain V]
    {f : A} {g y : B} {a m M R : ℕ} (q : A[X]) (hg : g ∣ algebraMap A B f)
    (hexpand : g = y ^ a * aeval y q)
    {content constantSize residualSize dividendSize endpointSize : ℝ}
    (hM : 2 * m * R ≤ M) (hgrowth : 2 * dividendSize < m * endpointSize)
    (hcontent : content ≤ residualSize) (hconstant : constantSize ≤ residualSize)
    (hnorm : M * (residualSize - content) ≤
      q.natDegree * dividendSize + (m : ℝ) * R * (constantSize - content))
    (hlead : (q.natDegree : ℝ) * (m * endpointSize) ≤ M * (residualSize - content))
    (toLocal : B →+* V) (Q : IsDedekindDomain.HeightOneSpectrum V)
    (hf : toLocal (algebraMap A B f) ≠ 0) (hy : toLocal y ≠ 0)
    (hzero : toLocal y ∈ Q.asIdeal)
    (hmult : -WithZero.log (Q.intValuation (toLocal (algebraMap A B f))) ≤ (R : ℤ)) :
    g = y ^ a * algebraMap A B (q.coeff 0) ∧ q.coeff 0 ∣ f ∧ a ≤ R := by
  have hq := eq_C_of_natDegree_eq_zero
    (top_degree_eq_zero_of_ordinary_norm_bounds hM hgrowth hcontent hconstant hnorm hlead)
  have hvalue : aeval y q = algebraMap A B (q.coeff 0) := calc
    _ = aeval y (C (q.coeff 0)) := congrArg (aeval y) hq
    _ = _ := aeval_C ..
  rw [hvalue] at hexpand
  rw [hexpand] at hg
  refine ⟨hexpand, CharTwoCounterexample.SmallDivisorDescent.dvd_of_dvd_in_integral_extension
      (B := B) (dvd_of_mul_left_dvd hg), ?_⟩
  have hdiv : (toLocal y) ^ a ∣ toLocal (algebraMap A B f) := by
    simpa only [map_pow] using map_dvd toLocal (dvd_of_mul_right_dvd hg)
  exact_mod_cast (CharTwoCounterexample.coordinate_exponent_le_order Q hf hy hzero hdiv).trans hmult

end HereditaryAtomicity.PrimeCounterexample

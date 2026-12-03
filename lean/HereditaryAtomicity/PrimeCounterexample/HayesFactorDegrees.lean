import HereditaryAtomicity.PrimeCounterexample.HayesPrimePowerSum
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # Counting prime-power divisors by degree -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

variable {k : Type*} [Field k]

/-- For a monic prime, the factor count bounds precisely the exponents
whose prime power divides a nonzero polynomial. -/
theorem pow_dvd_iff_le_normalizedFactorCount {P f : k[X]} (hP : Irreducible P)
    (hm : P.Monic) (hf : f ≠ 0) (e : ℕ) :
    P ^ e ∣ f ↔ e ≤ (normalizedFactors f).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP hf,
    hm.normalize_eq_self]
  exact ENat.natCast_le_natCast

/-- Each monic irreducible factor contributes its degree once for every
positive power dividing the polynomial. -/
theorem monic_natDegree_sum_factorPowers {f : k[X]} (hf : f.Monic) :
    f.natDegree = ∑ P ∈ (normalizedFactors f).toFinset,
      ∑ _e ∈ Icc 1 ((normalizedFactors f).count P), P.natDegree := by
  classical
  let s := normalizedFactors f
  have hprod : ∏ P ∈ s.toFinset, P ^ s.count P = f :=
    (prod_multiset_count s).symm.trans ((prod_normalizedFactors_eq hf.ne_zero).trans
      hf.normalize_eq_self)
  calc
    f.natDegree = (∏ P ∈ s.toFinset, P ^ s.count P).natDegree := congrArg natDegree hprod.symm
    _ = ∑ P ∈ s.toFinset, (P ^ s.count P).natDegree :=
      natDegree_prod _ _ fun P hP => pow_ne_zero _ (irreducible_of_normalized_factor _
        (Multiset.mem_toFinset.mp hP)).ne_zero
    _ = _ := by
      apply sum_congr rfl
      intro P hP
      have hfac := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp (Multiset.mem_toFinset.mp hP)
      simp [s, hfac.2.1.natDegree_pow, Nat.card_Icc]

/-- Indices for a prime power of degree between one and `n`. The natural
number in the first component is one less than its degree. -/
private abbrev PrimePowerDegreeIndex (k : Type*) [Field k] (n : ℕ) :=
  (j : (↑(range n) : Set ℕ)) × (d : (↑(j.val + 1).divisors : Set ℕ)) ×
    MonicUnitPrime k d.val

private def factorPowerPair {n : ℕ} (i : PrimePowerDegreeIndex k n) : Σ _ : k[X], ℕ :=
  ⟨i.2.2.val.val, (i.1.val + 1) / i.2.1.val⟩

private theorem factorPowerPair_injective (n : ℕ) :
    Function.Injective (factorPowerPair (k := k) (n := n)) := by
  rintro ⟨⟨j, hj⟩, ⟨d, hd⟩, ⟨⟨P, hP⟩, hPi⟩⟩ ⟨⟨l, hl⟩, ⟨c, hc⟩, ⟨⟨Q, hQ⟩, hQi⟩⟩ he
  have heP : P = Q := congrArg Sigma.fst he
  subst Q
  have hed : d = c := hP.2.1.symm.trans hQ.2.1
  subst c
  have hee : (j + 1) / d = (l + 1) / d := congrArg (fun t : Σ _ : k[X], ℕ => t.2) he
  have hdj : d ∣ j + 1 := (Nat.mem_divisors.mp hd).1
  have hdl : d ∣ l + 1 := (Nat.mem_divisors.mp hc).1
  have hnum : (j + 1) / d * d = (l + 1) / d * d := congrArg (· * d) hee
  rw [Nat.div_mul_cancel hdj, Nat.div_mul_cancel hdl] at hnum
  have hjl : j = l := by omega
  subst l
  rfl

variable [Fintype k] {n : ℕ}

/-- The weighted sum over all prime powers dividing `f`, grouped by total
degree and by the degree of the prime, is `n`. -/
theorem monicUnit_degree_sum_primePowers (f : MonicUnitPolynomials k n) :
    let (d : ℕ) : Fintype (MonicUnitPrime k d) := Fintype.ofFinite _
    n = ∑ j ∈ range n, ∑ d ∈ (j + 1).divisors, ∑ P : MonicUnitPrime k d,
      if P.val.val ^ ((j + 1) / d) ∣ f.val then d else 0 := by
  classical
  let (d : ℕ) : Fintype (MonicUnitPrime k d) := Fintype.ofFinite _
  let factors := normalizedFactors f.val
  let powers : Finset (Σ _ : k[X], ℕ) := factors.toFinset.sigma fun P => Icc 1 (factors.count P)
  let divides (i : PrimePowerDegreeIndex k n) : Prop :=
    (factorPowerPair i).1 ^ (factorPowerPair i).2 ∣ f.val
  have hgroup : ∑ i ∈ (univ.filter divides), i.2.1.val = ∑ t ∈ powers, t.1.natDegree := by
    apply sum_bij (fun i _ => factorPowerPair i)
    · rintro ⟨⟨j, hj⟩, ⟨d, hd⟩, P⟩ hi
      have hdiv : P.val.val ^ ((j + 1) / d) ∣ f.val := (mem_filter.mp hi).2
      have hdeg : P.val.val.natDegree = d := P.val.property.2.1
      have hpd : 0 < d := lt_of_lt_of_eq P.property.natDegree_pos hdeg
      have he : 0 < (j + 1) / d :=
        Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (Nat.mem_divisors.mp hd).1) hpd
      have hP := (dvd_pow_self P.val.val he.ne').trans hdiv
      exact mem_sigma.mpr ⟨Multiset.mem_toFinset.mpr
        ((Polynomial.mem_normalizedFactors_iff f.property.1.ne_zero).mpr
          ⟨P.property, P.val.property.1, hP⟩), mem_Icc.mpr
        ⟨he, (pow_dvd_iff_le_normalizedFactorCount P.property P.val.property.1
          f.property.1.ne_zero _).mp hdiv⟩⟩
    · exact fun _ _ _ _ h => factorPowerPair_injective n h
    · rintro ⟨P, e⟩ h
      obtain ⟨hmem, hbound⟩ := mem_sigma.mp h
      obtain ⟨he, he'⟩ := mem_Icc.mp hbound
      obtain ⟨hI, hm, hP⟩ := (Polynomial.mem_normalizedFactors_iff f.property.1.ne_zero).mp
        (Multiset.mem_toFinset.mp hmem)
      have hdiv : P ^ e ∣ f.val := (pow_dvd_iff_le_normalizedFactorCount hI hm
        f.property.1.ne_zero e).mpr he'
      have hc : P.coeff 0 ≠ 0 := by
        obtain ⟨g, hg⟩ := hP
        intro hzero
        exact f.property.2.2 (by rw [hg, mul_coeff_zero, hzero, zero_mul])
      have hPpos : 0 < P.natDegree := hI.natDegree_pos
      have hpos : 0 < e * P.natDegree := Nat.mul_pos he hPpos
      have hle : e * P.natDegree ≤ n := by
        calc
          e * P.natDegree = (P ^ e).natDegree := (hm.natDegree_pow e).symm
          _ ≤ f.val.natDegree := (hm.pow e).natDegree_le_of_dvd f.property.1.ne_zero hdiv
          _ = n := f.property.2.1
      let j := e * P.natDegree - 1
      have hj : j + 1 = e * P.natDegree := by dsimp [j]; omega
      have hd : P.natDegree ∈ (j + 1).divisors := by
        rw [hj]
        exact Nat.mem_divisors.mpr ⟨⟨e, Nat.mul_comm _ _⟩, hpos.ne'⟩
      let i : PrimePowerDegreeIndex k n :=
        ⟨⟨j, mem_range.mpr (by omega)⟩, ⟨P.natDegree, hd⟩, ⟨⟨P, hm, rfl, hc⟩, hI⟩⟩
      have hexp : (j + 1) / P.natDegree = e := by
        rw [hj, Nat.mul_comm e P.natDegree, Nat.mul_div_cancel_left _ hPpos]
      have hi : factorPowerPair i = ⟨P, e⟩ :=
        congrArg (fun t : ℕ => (⟨P, t⟩ : Σ _ : k[X], ℕ)) hexp
      refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, hi⟩
      simpa [divides, hi] using hdiv
    · intro i _
      exact i.2.2.val.property.2.1.symm
  calc
    n = f.val.natDegree := f.property.2.1.symm
    _ = ∑ t ∈ powers, t.1.natDegree := (monic_natDegree_sum_factorPowers f.property.1).trans
      (sum_sigma' _ _ _)
    _ = ∑ i : PrimePowerDegreeIndex k n, if divides i then i.2.1.val else 0 := by
      rw [← hgroup, sum_filter]
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp_rw [Fintype.sum_sigma]
      rw [← (range n).sum_attach, Finset.attach_eq_univ]
      apply sum_congr rfl
      intro j _
      rw [← (j.val + 1).divisors.sum_attach, Finset.attach_eq_univ]
      simp only [divides, factorPowerPair]
      apply sum_congr (Finset.ext fun _ => by simp)
      intro d _
      apply sum_congr (Finset.ext fun _ => by simp)
      intro P _
      split_ifs with h
      · exact ite_eq_left h
      · exact ite_eq_right h

theorem monicUnit_degree_sum_primePowers_complex (f : MonicUnitPolynomials k n) :
    let (d : ℕ) : Fintype (MonicUnitPrime k d) := Fintype.ofFinite _
    (n : ℂ) = ∑ j ∈ range n, ∑ d ∈ (j + 1).divisors, ∑ P : MonicUnitPrime k d,
      if P.val.val ^ ((j + 1) / d) ∣ f.val then (d : ℂ) else 0 := by
  classical
  let (d : ℕ) : Fintype (MonicUnitPrime k d) := Fintype.ofFinite _
  have h := congrArg (Nat.cast : ℕ → ℂ) (monicUnit_degree_sum_primePowers f)
  simpa only [Nat.cast_sum, apply_ite, Nat.cast_zero] using h

end HereditaryAtomicity.PrimeCounterexample

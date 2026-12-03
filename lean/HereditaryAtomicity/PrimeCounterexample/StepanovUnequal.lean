/-
Adapted from AxiomMath/Stacks, StacksFrontier/NumberTheory/BombieriStepanov/UpperBound.lean
at revision 012108f61d7f92a6ffc35ec3f263b6da5d438125. Apache License 2.0.
The license terms are included in ../ThirdParty/RiemannRoch/LICENSE.
This version allows an arbitrary second factor in the Frobenius exponent.
-/
import HereditaryAtomicity.PrimeCounterexample.StepanovUpperBound

/-! # Stepanov's estimate for nonsquare field sizes

If the Frobenius exponent is `p^e * s` and `p^e ≤ s`, the two factors
control different parts of the auxiliary function. For a finite field of
size `p^N` one may use the smaller and larger halves of the exponent N.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.BombieriStepanov
open Finset
variable {k K Pl : Type*} [Field k] [Field K] [Algebra k K]

theorem mul_sum_deg_le_unequal [Fintype k] (p e s : ℕ) [Fact p.Prime] [CharP K p]
    {v : Pl → AddValuation K (WithTop ℤ)} {deg : Pl → ℕ} (hD : HasDegreeFormula v deg)
    {P₀ P₁ : Pl} (hP₀ : deg P₀ = 1) (hP₁ : deg P₁ = 1) (hres : IsResidueRational (k := k) (v P₀))
    (g : ℕ) (hRR : ∀ o, Fintype.card k ^ (o + 1 - g) ≤ Nat.card (poleSpace v P₀ o))
    (σ : K → K) (n : ℕ) (hσ : ∀ y ∈ poleSpace v P₀ n, σ y ∈ poleSpace v P₁ n)
    (m : ℕ) (hm : m < s) (hmn : p ^ e * m + n + 1 < (m + 1 - g) * (n + 1 - g))
    (S : Finset Pl) (hS₀ : P₀ ∉ S)
    (hS : ∀ P ∈ S, ∀ y ∈ poleSpace v P₀ n,
      ((1 : ℤ) : WithTop ℤ) ≤ v P (σ y - y ^ (p ^ e * s))) :
    p ^ e * ∑ P ∈ S, deg P ≤ p ^ e * m + p ^ e * s * n := by
  classical
  set r := p ^ e with hr
  have hr0 : r ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  have hq1 : 1 < Fintype.card k := Fintype.one_lt_card
  -- the finite spaces `L(m P₀)` and `L(n P₀)`
  have hLm := finite_and_natCard_poleSpace_le hD hP₀ hres m
  have hLn := finite_and_natCard_poleSpace_le hD hP₀ hres n
  -- the orders occurring in `L(n P₀)`, with representatives
  set J : Finset ℤ := (Finset.Icc (-(n : ℤ)) 0).filter
    (fun z => ∃ y ∈ poleSpace v P₀ n, y ≠ 0 ∧ ordZ (v P₀) y = z) with hJ
  have hJcard : n + 1 - g ≤ J.card := by
    have hc := (finite_and_natCard_le_of_ordZ_mem hres (poleSpace v P₀ n)
      (zero_mem_poleSpace P₀ n) (fun f hf g hg c => sub_mem_poleSpace hf hg c) J
      fun f hf hf0 => Finset.mem_filter.2
        ⟨ordZ_mem_Icc_of_mem_poleSpace hD hP₀ hf hf0, f, hf, hf0, rfl⟩).2
    exact (Nat.pow_le_pow_iff_right hq1).1 ((hRR n).trans hc)
  have hrep : ∀ z : J, ∃ y ∈ poleSpace v P₀ n, y ≠ 0 ∧ ordZ (v P₀) y = z := fun z =>
    (Finset.mem_filter.1 z.2).2
  choose gz hgzL hgz0 hgzord using hrep
  -- the counting
  have : Finite (poleSpace v P₀ m) := hLm.1.to_subtype
  set D' : Pl → ℕ := Pi.single P₀ (r * m) + Pi.single P₁ n with hD'
  have hT := finite_and_natCard_divisorSpace_le hD hP₀ hres D' {P₀, P₁}
    (fun P hP => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hP
      simp [hD', hP.1, hP.2]) (by simp)
  have : Finite (divisorSpace v D') := hT.1.to_subtype
  have hTsum : ∑ P ∈ ({P₀, P₁} : Finset Pl), deg P * D' P ≤ r * m + n := by
    by_cases h01 : P₀ = P₁
    · subst h01
      simp [hD', hP₀]
    · rw [Finset.sum_pair h01]
      simp [hD', h01, Ne.symm h01, hP₀, hP₁]
  let Ψ : (J → poleSpace v P₀ m) → divisorSpace v D' := fun f =>
    ⟨∑ z, (f z : K) ^ r * σ (gz z), by
      intro P
      refine AddValuation.map_le_sum _ fun z _ => ?_
      rw [AddValuation.map_mul, AddValuation.map_pow]
      have hf := (f z).2
      have hσz := hσ _ (hgzL z)
      have h1 : (((-((Pi.single P₀ (r * m) : Pl → ℕ) P : ℤ)) : ℤ) : WithTop ℤ) ≤ r • v P (f z) := by
        by_cases hP : P = P₀
        · subst hP
          have := nsmul_le_nsmul_right hf.1 r
          rw [← WithTop.coe_nsmul] at this
          refine le_trans (le_of_eq ?_) this
          simp
        · simpa [Pi.single_apply, hP] using nsmul_nonneg (hf.2 P hP) r
      have h2 : (((-((Pi.single P₁ n : Pl → ℕ) P : ℤ)) : ℤ) : WithTop ℤ) ≤ v P (σ (gz z)) := by
        by_cases hP : P = P₁
        · subst hP
          simpa using hσz.1
        · simpa [Pi.single_apply, hP] using hσz.2 P hP
      have := add_le_add h1 h2
      refine le_trans (le_of_eq ?_) this
      rw [← WithTop.coe_add]
      congr 1
      simp only [hD', Pi.add_apply, Nat.cast_add]
      ring⟩
  have hnotinj : ¬ Function.Injective Ψ := by
    intro hinj
    have hle := Nat.card_le_card_of_injective Ψ hinj
    rw [Nat.card_fun] at hle
    have hlow : Fintype.card k ^ ((m + 1 - g) * (n + 1 - g)) ≤
        Nat.card (poleSpace v P₀ m) ^ Nat.card J := by
      rw [Nat.card_eq_fintype_card (α := J), Fintype.card_coe]
      calc Fintype.card k ^ ((m + 1 - g) * (n + 1 - g))
          ≤ Fintype.card k ^ ((m + 1 - g) * J.card) :=
            Nat.pow_le_pow_right Fintype.card_pos (Nat.mul_le_mul_left _ hJcard)
        _ = (Fintype.card k ^ (m + 1 - g)) ^ J.card := by rw [pow_mul]
        _ ≤ Nat.card (poleSpace v P₀ m) ^ J.card := Nat.pow_le_pow_left (hRR m) _
    have hup : Nat.card (divisorSpace v D') ≤ Fintype.card k ^ (r * m + n + 1) :=
      hT.2.trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))
    have := (Nat.pow_lt_pow_iff_right hq1).2 hmn
    omega
  obtain ⟨f, f', hff', hΨ⟩ : ∃ f f', f ≠ f' ∧ Ψ f = Ψ f' := by
    by_contra h
    push Not at h
    exact hnotinj fun a b hab => by_contra fun hne => h a b hne hab
  -- the difference
  set φ : J → K := fun z => (f z : K) - f' z with hφ
  have hφL : ∀ z, φ z ∈ poleSpace v P₀ m := fun z => sub_mem_poleSpace' (f z).2 (f' z).2
  have hφne : ∃ z, φ z ≠ 0 := by
    by_contra h
    push Not at h
    exact hff' (funext fun z => Subtype.ext (sub_eq_zero.1 (h z)))
  have hrel : ∑ z, φ z ^ r * σ (gz z) = 0 := by
    have := congrArg Subtype.val hΨ
    simp only [Ψ] at this
    rw [hφ]
    simp only [hr, sub_pow_char_pow, sub_mul, Finset.sum_sub_distrib]
    rw [← hr, this, sub_self]
  -- the auxiliary function
  set G := ∑ z, φ z * gz z ^ s with hG
  set Φ := ∑ z, φ z ^ r * gz z ^ (r * s) with hΦ
  have hΦG : Φ = G ^ r := by
    rw [hΦ, hG, hr, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_pow, ← pow_mul, Nat.mul_comm s r]
  have hG0 : G ≠ 0 := by
    refine sum_ne_zero_of_val_injOn (v P₀) _ _ ?_ ?_
    · obtain ⟨z, hz⟩ := hφne
      exact ⟨z, Finset.mem_univ _, mul_ne_zero hz (pow_ne_zero _ (hgz0 z))⟩
    · intro z _ z' _ hz hz' heq
      have hφz : φ z ≠ 0 := left_ne_zero_of_mul hz
      have hφz' : φ z' ≠ 0 := left_ne_zero_of_mul hz'
      have hord := congrArg (fun x => x) heq
      rw [← coe_ordZ hz, ← coe_ordZ hz'] at hord
      have hord' := WithTop.coe_injective hord
      rw [ordZ_mul hφz (pow_ne_zero _ (hgz0 z)), ordZ_mul hφz' (pow_ne_zero _ (hgz0 z')),
        ordZ_pow (hgz0 z), ordZ_pow (hgz0 z'), hgzord, hgzord] at hord'
      have ha := Finset.mem_Icc.1 (ordZ_mem_Icc_of_mem_poleSpace hD hP₀ (hφL z) hφz)
      have ha' := Finset.mem_Icc.1 (ordZ_mem_Icc_of_mem_poleSpace hD hP₀ (hφL z') hφz')
      have hdiff : (s : ℤ) * ((z : ℤ) - z') = ordZ (v P₀) (φ z') - ordZ (v P₀) (φ z) := by
        linarith
      have hzero : (z : ℤ) - z' = 0 := by
        have hlt : |(s : ℤ) * ((z : ℤ) - z')| < s := by
          rw [hdiff, abs_lt]
          have : (m : ℤ) < s := by exact_mod_cast hm
          constructor <;> linarith
        have hr' : (0 : ℤ) < s := by exact_mod_cast Nat.zero_lt_of_lt hm
        rcases lt_trichotomy ((z : ℤ) - z') 0 with h | h | h
        · rw [abs_lt] at hlt
          nlinarith
        · exact h
        · rw [abs_lt] at hlt
          nlinarith
      exact Subtype.ext (by linarith)
  have hΦ0 : Φ ≠ 0 := by rw [hΦG]; exact pow_ne_zero _ hG0
  -- the pole and the zeros of `Φ`
  have hΦL : Φ ∈ poleSpace v P₀ (r * m + r * s * n) := by
    refine sum_mem_poleSpace _ fun z _ => ?_
    exact mul_mem_poleSpace (pow_mem_poleSpace (hφL z) r) (pow_mem_poleSpace (hgzL z) (r * s))
  have hzero : ∀ P ∈ S, ((r : ℤ) : WithTop ℤ) ≤ v P Φ := by
    intro P hP
    have hPP₀ : P ≠ P₀ := fun h => hS₀ (h ▸ hP)
    have hpos : ((1 : ℤ) : WithTop ℤ) ≤ v P Φ := by
      have heq : Φ = ∑ z, φ z ^ r * (gz z ^ (r * s) - σ (gz z)) := by
        rw [hΦ, ← sub_zero (∑ z, φ z ^ r * gz z ^ (r * s)), ← hrel, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ => (mul_sub ..).symm
      rw [heq]
      refine AddValuation.map_le_sum _ fun z _ => ?_
      rw [AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_sub_swap (v P) (gz z ^ (r * s)) (σ (gz z))]
      exact (zero_add _).symm.le.trans
        (add_le_add (nsmul_nonneg ((hφL z).2 P hPP₀) r) (hS P hP _ (hgzL z)))
    rw [hΦG, AddValuation.map_pow] at hpos ⊢
    exact natCast_le_nsmul_of_one_le_nsmul hr0 hpos
  have hsum := sum_ordZ_le_zero hD hΦ0 (insert P₀ S) fun P hP =>
    (le_ordZ_iff hΦ0 0).2 (hΦL.2 P fun h => hP (h ▸ Finset.mem_insert_self _ _))
  rw [Finset.sum_insert hS₀, hP₀] at hsum
  push_cast at hsum
  have hP₀ord : -((r * m + r * s * n : ℕ) : ℤ) ≤ ordZ (v P₀) Φ := (le_ordZ_iff hΦ0 _).2 hΦL.1
  have hSord : (r : ℤ) * ∑ P ∈ S, (deg P : ℤ) ≤ ∑ P ∈ S, (deg P : ℤ) * ordZ (v P) Φ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := (le_ordZ_iff hΦ0 _).2 (hzero P hP)
    have hdeg : (0 : ℤ) ≤ deg P := Nat.cast_nonneg _
    nlinarith
  have : ((r * ∑ P ∈ S, deg P : ℕ) : ℤ) ≤ ((r * m + r * s * n : ℕ) : ℤ) := by
    push_cast at hP₀ord hSord ⊢
    linarith
  exact_mod_cast this

theorem sum_deg_add_one_le_unequal [Fintype k] (p e s : ℕ) (hrs : p^e ≤ s) [Fact p.Prime] [CharP K p]
    {v : Pl → AddValuation K (WithTop ℤ)} {deg : Pl → ℕ} (hD : HasDegreeFormula v deg)
    {P₀ P₁ : Pl} (hP₀ : deg P₀ = 1) (hP₁ : deg P₁ = 1) (hres : IsResidueRational (k := k) (v P₀))
    (g : ℕ) (hRR : ∀ o, Fintype.card k ^ (o + 1 - g) ≤ Nat.card (poleSpace v P₀ o))
    (hr : g ^ 2 + 3 * g + 1 < p ^ e) (σ : K → K)
    (hσ : ∀ n, ∀ y ∈ poleSpace v P₀ n, σ y ∈ poleSpace v P₁ n)
    (S : Finset Pl) (hS₀ : P₀ ∉ S)
    (hS : ∀ P ∈ S, ∀ n, ∀ y ∈ poleSpace v P₀ n,
      ((1 : ℤ) : WithTop ℤ) ≤ v P (σ y - y ^ (p ^ e * s))) :
    ∑ P ∈ S, deg P + 1 ≤ p ^ e * s + 2 * g * s + p^e := by
  set r := p ^ e with hrdef
  obtain ⟨t, ht⟩ : ∃ t, r = g + t := ⟨r - g, by omega⟩
  have ht' : g ^ 2 + 2 * g + 1 < t := by nlinarith
  have hm : r - 1 < r := by omega
  have hmn : r * (r - 1) + (r + 2 * g) + 1 < (r - 1 + 1 - g) * (r + 2 * g + 1 - g) := by
    rw [show r - 1 + 1 - g = t by omega, show r + 2 * g + 1 - g = t + 2 * g + 1 by omega, ht]
    have h1 : (g + t) * (g + t - 1) + (g + t) = (g + t) * (g + t) := by
      rcases Nat.eq_zero_or_pos (g + t) with h | h
      · rw [h]
      · rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h)]
    nlinarith
  have h := mul_sum_deg_le_unequal p e s hD hP₀ hP₁ hres g hRR σ (r + 2 * g) (hσ _) (r - 1) (hm.trans_le hrs) hmn S hS₀
    fun P hP y hy => hS P hP _ y hy
  have hr0 : 0 < r := by omega
  have h' : ∑ P ∈ S, deg P ≤ (r - 1) + s * (r + 2 * g) := by
    refine Nat.le_of_mul_le_mul_left ?_ hr0
    calc r * ∑ P ∈ S, deg P ≤ r * (r - 1) + r * s * (r + 2 * g) := h
      _ = r * ((r - 1) + s * (r + 2 * g)) := by ring
  have : (r - 1) + 1 = r := Nat.sub_add_cancel hr0
  nlinarith


end HereditaryAtomicity.PrimeCounterexample.BombieriStepanov

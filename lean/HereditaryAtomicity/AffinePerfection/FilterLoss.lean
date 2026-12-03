import HereditaryAtomicity.AffinePerfection.DerivationLoss
import HereditaryAtomicity.AffinePerfection.TwistedDerivation
import HereditaryAtomicity.AffinePerfection.EulerFilter
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Uniform losses across Frobenius filters

At one mark all the ordinary derivations share a denominator. Its roots
supply per-level loss factors whose products telescope in the value group.
-/

noncomputable section

namespace HereditaryAtomicity.AffinePerfection

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- A single nonzero ordinary denominator clears the logarithmic derivatives
of every member of a finite family at a fixed DVR. -/
theorem exists_family_logDerivative_denominator {k F : Type*} [Field k] [Field F]
    [Algebra k F] (V : ValuationSubring F) [Algebra k V] [IsScalarTower k V F]
    [IsDiscreteValuationRing V] [Module.Finite V (KaehlerDifferential k V)]
    {ι : Type*} [Fintype ι] (δ : ι → Derivation k F F) :
    ∃ a : V, a ≠ 0 ∧ ∀ i x, (a : F) * (δ i x / x) ∈ V := by
  classical
  choose b hb hδ using fun i => exists_logDerivative_denominator V (δ i)
  refine ⟨∏ i, b i, Finset.prod_ne_zero_iff.mpr (fun i _ => hb i), fun i x => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
  rw [hc]
  change ((b i : F) * (c : F)) * (δ i x / x) ∈ V
  rw [mul_comm (b i : F), mul_assoc]
  exact V.toSubring.mul_mem c.property (hδ i x)

/-- Moving from V to an actual valuation of an overfield preserves the
logarithmic derivative bound, with the same denominator. -/
theorem valuation_le_of_logDerivative_denominator
    {F E : Type*} [Field F] [Field E] (j : F →+* E) (v : Valuation E Γ)
    (V : ValuationSubring F) (hV : v.valuationSubring.comap j = V)
    {a : V} (ha : a ≠ 0) {f : F → F} (hf : f 0 = 0)
    (h : ∀ x, (a : F) * (f x / x) ∈ V) (x : F) :
    v (j (f x)) ≤ (v (j (a : F)))⁻¹ * v (j x) := by
  by_cases hx : x = 0
  · simp [hx, hf]
  have ha' : 0 < v (j (a : F)) := by
    apply zero_lt_iff.mpr
    exact (map_ne_zero v).mpr ((map_ne_zero j).mpr (fun e => ha (Subtype.ext e)))
  have hx' : 0 < v (j x) := zero_lt_iff.mpr ((map_ne_zero v).mpr ((map_ne_zero j).mpr hx))
  have hm : (a : F) * (f x / x) ∈ v.valuationSubring.comap j := hV.symm ▸ h x
  change v (j ((a : F) * (f x / x))) ≤ 1 at hm
  rw [map_mul, map_div₀, map_mul, map_div₀, ← mul_div_assoc, div_le_one₀ hx'] at hm
  exact (le_inv_mul_iff₀ ha').mpr hm

/-- Raising the product of losses for r coordinates to the ambient scale
cancels every intermediate root. This holds over any interval of levels. -/
theorem frobeniusLoss_prod_Ico_le (p r : ℕ) (hp : 0 < p) (C : ℕ → Γ)
    (hC : ∀ j, 1 ≤ C j) (hnext : ∀ j, C (j + 1) ^ p = C j)
    {l d : ℕ} (hld : l ≤ d) :
    (∏ j ∈ Finset.Ico l d, C (j + 1) ^ ((p - 1) * r)) ≤ C 0 ^ r := by
  have ht (j : ℕ) : C (j + 1) ^ ((p-1)*r) * C (j+1) ^ r = C j ^ r := by
    rw [← pow_add, show (p - 1) * r + r = p * r by
      rw [← Nat.succ_mul]; congr 1; omega, pow_mul, hnext]
  have hall : (∏ j ∈ Finset.Ico l d, C (j+1) ^ ((p-1)*r)) * C d ^ r = C l ^ r := by
    induction d, hld using Nat.le_induction with
    | base => simp
    | succ d hd ih =>
      rw [Finset.prod_Ico_succ_top hd, mul_assoc, ht, ih]
  have hanti : Antitone C := antitone_nat_of_succ_le fun j =>
    (le_self_pow₀ (hC _) hp.ne').trans_eq (hnext j)
  calc
    _ ≤ (∏ j ∈ Finset.Ico l d, C (j+1) ^ ((p-1)*r)) * C d ^ r :=
      le_mul_of_one_le_right' (one_le_pow₀ (hC d))
    _ = C l ^ r := hall
    _ ≤ C 0 ^ r := pow_le_pow_left₀ zero_le (hanti (Nat.zero_le l)) _

variable {Ω : Type*} [Field Ω] (p : ℕ) [ExpChar Ω p] [PerfectRing Ω p]

/-- The level-j cost is the valuation of a literal root of the chosen
ordinary scalar, so division of orders need not be built into Γ. -/
def frobeniusRootCost (v : Valuation Ω Γ) (a : Ω) (d : ℕ) : Γ :=
  v ((iterateFrobeniusEquiv Ω p d).symm a)

theorem frobeniusRootCost_pow (v : Valuation Ω Γ) (a : Ω) (d : ℕ) :
    frobeniusRootCost p v a d ^ p ^ d = v a := by
  rw [frobeniusRootCost, ← map_pow]
  exact congrArg v ((iterateFrobeniusEquiv Ω p d).apply_symm_apply a)

theorem one_le_frobeniusRootCost (v : Valuation Ω Γ) {a : Ω} (ha : 1 ≤ v a) (d : ℕ) :
    1 ≤ frobeniusRootCost p v a d := by
  apply le_of_pow_le_pow_left₀ (expChar_pow_pos Ω p d).ne' zero_le
  rwa [one_pow, frobeniusRootCost_pow]

theorem frobeniusRootCost_succ (v : Valuation Ω Γ) (a : Ω) (d : ℕ) :
    frobeniusRootCost p v a (d+1) ^ p = frobeniusRootCost p v a d := by
  apply (pow_left_inj₀ (n := p ^ d) zero_le zero_le (expChar_pow_pos Ω p d).ne').mp
  rw [← pow_mul, ← pow_succ', frobeniusRootCost_pow, frobeniusRootCost_pow]

/-- Quantitative single-step Euler filter on the actual adjacent root levels. -/
theorem frobeniusEulerFilter_le {k : Type*} [Field k] (F : Subfield Ω) [Algebra k F] [CharP Ω p]
    (v : Valuation Ω Γ) (δ : Derivation k F F) (a : Ω) (ha : 1 ≤ v a)
    (hδ : ∀ y : F, v (δ y : Ω) ≤ v a * v (y : Ω)) (d : ℕ)
    (x : frobeniusLevel F p (d+1)) :
    let := frobeniusLevelAlgebra F p (Nat.le_succ d)
    v ((eulerDigitFilter (frobeniusTwist F p δ d) p x : frobeniusLevel F p (d+1)) : Ω) ≤
      frobeniusRootCost p v a (d+1) ^ (p-1) * v (x : Ω) := by
  let := frobeniusLevelAlgebra F p (Nat.le_succ d)
  let C := frobeniusRootCost p v a (d+1)
  apply eulerDigitFilter_valuation_le _ _ (v.comap (frobeniusLevel F p (d+1)).subtype) C
    (one_le_frobeniusRootCost p v ha _)
  exact valuation_frobeniusTwist_le F p v δ d _ (by simpa [C, frobeniusRootCost_pow] using hδ)

/-- For any finite family of Euler derivations at a divisorial mark, one
ordinary scalar controls arbitrary root levels. The product bound applies to
r projections per level, uniformly in the number and range of levels. -/
theorem exists_frobeniusEulerFilter_budget {k : Type*} [Field k] (F : Subfield Ω)
    [Algebra k F] [CharP Ω p] (v : Valuation Ω Γ) (V : ValuationSubring F)
    (hV : v.valuationSubring.comap F.subtype = V) [Algebra k V] [IsScalarTower k V F]
    [IsDiscreteValuationRing V] [Module.Finite V (KaehlerDifferential k V)]
    {ι : Type*} [Fintype ι] (δ : ι → Derivation k F F) :
    ∃ b : Ω, 1 ≤ v b ∧
      (∀ (i : ι) (d : ℕ) (x : frobeniusLevel F p (d+1)),
        let := frobeniusLevelAlgebra F p (Nat.le_succ d)
        v ((eulerDigitFilter (frobeniusTwist F p (δ i) d) p x : frobeniusLevel F p (d+1)) : Ω) ≤
          frobeniusRootCost p v b (d+1) ^ (p-1) * v (x : Ω)) ∧
      ∀ r l d : ℕ, l ≤ d →
        (∏ j ∈ Finset.Ico l d, frobeniusRootCost p v b (j+1) ^ ((p-1)*r)) ≤ (v b)^r := by
  obtain ⟨a, ha, hδ⟩ := exists_family_logDerivative_denominator V δ
  let b : Ω := (F.subtype (a : F))⁻¹
  have hva : 0 < v (F.subtype (a : F)) := zero_lt_iff.mpr <|
    (map_ne_zero v).mpr ((map_ne_zero F.subtype).mpr (fun e => ha (Subtype.ext e)))
  have hb : 1 ≤ v b := by
    rw [show v b = (v (F.subtype (a : F)))⁻¹ by simp [b], one_le_inv₀ hva]
    change (a : F) ∈ v.valuationSubring.comap F.subtype
    rw [hV]
    exact a.property
  refine ⟨b, hb, fun i d x => frobeniusEulerFilter_le p F v (δ i) b hb ?_ d x, ?_⟩
  · intro y
    simpa [b] using valuation_le_of_logDerivative_denominator F.subtype v V hV ha
      (map_zero (δ i)) (hδ i) y
  · intro r l d hld
    have h0 : frobeniusRootCost p v b 0 = v b := by
      simpa using frobeniusRootCost_pow p v b 0
    simpa [h0] using frobeniusLoss_prod_Ico_le p r (expChar_pos Ω p) (frobeniusRootCost p v b)
      (one_le_frobeniusRootCost p v hb) (frobeniusRootCost_succ p v b) hld

end HereditaryAtomicity.AffinePerfection

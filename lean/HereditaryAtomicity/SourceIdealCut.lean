import HereditaryAtomicity.SparseCutLocality
import HereditaryAtomicity.EmbeddedLocalSubring

/-!
# Sparse cuts with an actual source ideal

The ideal is not assumed to be a valuation ideal. High coefficient monomials
and the prescribed divisions lie in the actual source ideal. Localizing the
polynomial-plus-ideal subring at ambient units preserves its value obstruction
and yields a literal local nonatomic subring with the same fraction field.
-/

open scoped NNReal BigOperators
noncomputable section
namespace HereditaryAtomicity

variable {K : Type*} [Field K]

def sourceIdealPolynomialRing (B : Subring K) (A : Subring B)
    (a : ℕ → B) (I : Ideal B) : Subring B :=
  subringPlusIdeal (MvPolynomial.eval₂Hom A.subtype a).range I

def sourceIdealCut (B : Subring K) (A : Subring B)
    (a : ℕ → B) (I : Ideal B) : Subring B :=
  embeddedLocalSubring (sourceIdealPolynomialRing B A a I)

theorem sourceIdealPolynomialRing_mem (B : Subring K) (A : Subring B)
    (a : ℕ → B) (I : Ideal B) (x : B) :
    x ∈ sourceIdealPolynomialRing B A a I ↔
      ∃ p : MvPolynomial ℕ A, ∃ z ∈ I, x = p.eval₂ A.subtype a + z := by
  constructor
  · rintro ⟨y, ⟨p, rfl⟩, z, hz, rfl⟩
    exact ⟨p, z, hz, rfl⟩
  · rintro ⟨p, z, hz, rfl⟩
    exact ⟨p.eval₂ A.subtype a, ⟨p, rfl⟩, z, hz, rfl⟩

theorem sourceIdealCut_ideal_subset (B : Subring K) (A : Subring B)
    (a : ℕ → B) (I : Ideal B) : (I : Set B) ⊆ sourceIdealCut B A a I :=
  fun _ hx => le_embeddedLocalSubring _ (ideal_subset_subringPlusIdeal _ _ hx)

theorem sourceIdealCut_variable_mem (B : Subring K) (A : Subring B)
    (a : ℕ → B) (I : Ideal B) (n : ℕ) : a n ∈ sourceIdealCut B A a I := by
  apply le_embeddedLocalSubring
  apply (sourceIdealPolynomialRing_mem B A a I _).mpr
  exact ⟨MvPolynomial.X n, 0, I.zero_mem, by simp⟩

section Values
variable (v : Valuation K ℝ≥0) (B : Subring K)
    (hB : ∀ x : B, x ≠ 0 → 0 ≤ realValuationOrder v x)
    (A : Subring B) (a : ℕ → B) (ha : ∀ n, a n ≠ 0)
    (I : Ideal B) (c : ℝ)
    (hcoeff : ∀ z : A, z ≠ 0 → ∃ r : ℕ, realValuationOrder v ((z : B) : K) = r)
    (hhigh : ∀ z : A, ∀ d : ℕ →₀ ℕ,
      c < realValuationOrder v (((z : B) * ∏ n ∈ d.support, a n ^ d n : B) : K) →
      (z : B) * ∏ n ∈ d.support, a n ^ d n ∈ I)
    (htie : ∀ (r s : ℕ) (d e : ℕ →₀ ℕ),
      (r : ℝ) + sparseWeight (fun n => realValuationOrder v (a n)) d ≤ c →
      (s : ℝ) + sparseWeight (fun n => realValuationOrder v (a n)) e ≤ c →
      (r : ℝ) + sparseWeight (fun n => realValuationOrder v (a n)) d =
        (s : ℝ) + sparseWeight (fun n => realValuationOrder v (a n)) e → d = e)

include ha hcoeff hhigh htie in
theorem sourcePolynomial_ideal_or_leading (p : MvPolynomial ℕ A) :
    p.eval₂ A.subtype a ∈ I ∨
      ∃ d ∈ p.support, realValuationOrder v ((sparseTerm A a p d : B) : K) ≤ c ∧
        ((p.eval₂ A.subtype a : B) : K) ≠ 0 ∧
        realValuationOrder v ((p.eval₂ A.subtype a : B) : K) =
          realValuationOrder v ((sparseTerm A a p d : B) : K) := by
  classical
  by_cases hlow : ∃ d ∈ p.support,
      realValuationOrder v ((sparseTerm A a p d : B) : K) ≤ c
  · obtain ⟨d, hd, hdle⟩ := hlow
    obtain ⟨e, he, hleast⟩ := p.support.exists_min_image
      (fun e => realValuationOrder v ((sparseTerm A a p e : B) : K)) ⟨d, hd⟩
    have hele : realValuationOrder v ((sparseTerm A a p e : B) : K) ≤ c :=
      (hleast d hd).trans hdle
    have hstrict : ∀ f ∈ p.support, f ≠ e →
        realValuationOrder v ((sparseTerm A a p e : B) : K) <
          realValuationOrder v ((sparseTerm A a p f : B) : K) := by
      intro f hf hfe
      apply lt_of_le_of_ne (hleast f hf)
      intro hsame
      obtain ⟨r, hr⟩ := hcoeff (p.coeff e) (MvPolynomial.mem_support_iff.mp he)
      obtain ⟨s, hs⟩ := hcoeff (p.coeff f) (MvPolynomial.mem_support_iff.mp hf)
      have hform_e := sparseTerm_order (fun _ : Unit => v) B A a ha p he ()
      have hform_f := sparseTerm_order (fun _ : Unit => v) B A a ha p hf ()
      rw [hr] at hform_e
      rw [hs] at hform_f
      exact hfe (htie r s e f (hform_e ▸ hele)
        (hform_f ▸ hsame ▸ hele) (hform_e.symm.trans (hsame.trans hform_f))).symm
    have hsum := realValuationOrder_sum_eq_of_unique_min v p.support
      (fun d => ((sparseTerm A a p d : B) : K))
      (fun d hd => Subtype.coe_ne_coe.mpr (sparseTerm_ne_zero B A a ha p hd)) he hstrict
    right
    refine ⟨e, he, hele, ?_, ?_⟩
    · simpa only [MvPolynomial.eval₂_eq, sparseTerm, Subring.subtype_apply,
        AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
        SubmonoidClass.coe_finsetProd, Subring.coe_pow] using hsum.1
    · simpa only [MvPolynomial.eval₂_eq, sparseTerm, Subring.subtype_apply,
        AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
        SubmonoidClass.coe_finsetProd, Subring.coe_pow] using hsum.2
  · left
    rw [MvPolynomial.eval₂_eq]
    apply Submodule.sum_mem
    intro d hd
    exact hhigh (p.coeff d) d (lt_of_not_ge (fun h => hlow ⟨d, hd, h⟩))

include ha hcoeff hhigh htie in
theorem sourceIdealPolynomialRing_order_mem
    (hIhigh : ∀ y : B, y ∈ I → y ≠ 0 → c < realValuationOrder v y)
    (M : AddSubmonoid ℝ) (h1 : (1 : ℝ) ∈ M)
    (hγ : ∀ n, realValuationOrder v (a n) ∈ M)
    {x : B} (hx : x ∈ sourceIdealPolynomialRing B A a I) (hxI : x ∉ I) :
    realValuationOrder v x ∈ M := by
  obtain ⟨p, z, hz, rfl⟩ := (sourceIdealPolynomialRing_mem B A a I x).mp hx
  rcases sourcePolynomial_ideal_or_leading v B A a ha I c hcoeff hhigh htie p with hp | hp
  · exact (hxI (I.add_mem hp hz)).elim
  obtain ⟨d, hd, hdle, hp0, hpval⟩ := hp
  have hpmem : realValuationOrder v ((p.eval₂ A.subtype a : B) : K) ∈ M := by
    rw [hpval]
    apply sparseTerm_order_in_monoid (fun _ : Unit => v) B A a ha ()
      (fun z hz => ?_) M h1 hγ p hd
    obtain ⟨r, hr⟩ := hcoeff z hz
    exact ⟨r, fun _ => hr⟩
  by_cases hz0 : z = 0
  · simpa [hz0] using hpmem
  have hlt : realValuationOrder v ((p.eval₂ A.subtype a : B) : K) <
      realValuationOrder v (z : K) := (hpval ▸ hdle).trans_lt (hIhigh z hz hz0)
  have hval := (realValuationOrder_add_eq_min v hp0
    (Subtype.coe_ne_coe.mpr hz0) (ne_of_lt hlt)).2
  rw [min_eq_left hlt.le] at hval
  change realValuationOrder v (((p.eval₂ A.subtype a : B) : K) + (z : K)) ∈ M
  exact hval ▸ hpmem

include hB ha hcoeff hhigh htie in
theorem sourceIdealCut_order_mem
    (hIhigh : ∀ y : B, y ∈ I → y ≠ 0 → c < realValuationOrder v y)
    (M : AddSubmonoid ℝ) (h1 : (1 : ℝ) ∈ M)
    (hγ : ∀ n, realValuationOrder v (a n) ∈ M)
    (x : sourceIdealCut B A a I) (hxI : (x : B) ∉ I) :
    realValuationOrder v ((x : B) : K) ∈ M := by
  obtain ⟨p, q, hq, hpq⟩ := x.property
  have hpI : (p : B) ∉ I := by
    intro hpI
    apply hxI
    apply (I.unit_mul_mem_iff_mem hq).mp
    rw [mul_comm, hpq]
    exact hpI
  have hpval := sourceIdealPolynomialRing_order_mem v B A a ha I c
    hcoeff hhigh htie hIhigh M h1 hγ p.property hpI
  have hx0 : (x : B) ≠ 0 := fun hz => hxI (hz ▸ I.zero_mem)
  have hval := realValuationOrder_mul v (Subtype.coe_ne_coe.mpr hx0)
    (Subtype.coe_ne_coe.mpr hq.ne_zero)
  have hqval := realValuationOrder_eq_zero_of_isUnit v B hB hq
  rw [← Subring.coe_mul, hpq, hqval, add_zero] at hval
  exact hval ▸ hpval

include hB in
theorem sourceIdealCut_ideal_not_irreducible (hc : 0 ≤ c)
    (hpos : ∀ n, 0 < realValuationOrder v (a n))
    (hIhigh : ∀ y : B, y ∈ I → y ≠ 0 → c < realValuationOrder v y)
    (hsplit : ∀ y : B, y ∈ I → ∃ n, ∃ q ∈ I, y = a n * q)
    (y : sourceIdealCut B A a I) (hy : (y : B) ∈ I) : ¬ Irreducible y := by
  intro hirr
  obtain ⟨n, q, hq, hyq⟩ := hsplit y hy
  let z : sourceIdealCut B A a I := ⟨a n, sourceIdealCut_variable_mem B A a I n⟩
  let w : sourceIdealCut B A a I := ⟨q, sourceIdealCut_ideal_subset B A a I hq⟩
  have hyzw : y = z * w := Subtype.ext hyq
  have hq0 : q ≠ 0 := by
    intro hq0
    apply hirr.ne_zero
    apply Subtype.ext
    change (y : B) = 0
    simpa only [hq0, mul_zero] using hyq
  rcases hirr.isUnit_or_isUnit hyzw with hz | hw
  · exact not_isUnit_of_realValuationOrder_pos v B hB (hpos n)
      (hz.map (sourceIdealCut B A a I).subtype)
  · exact not_isUnit_of_realValuationOrder_pos v B hB (hc.trans_lt (hIhigh q hq hq0))
      (hw.map (sourceIdealCut B A a I).subtype)

include hB ha hcoeff hhigh htie in
/-- Actual source-ideal divisions and sparse low terms exclude a factorization
after localization at ambient units. -/
theorem not_isAtomicDomain_sourceIdealCut (hc : 0 ≤ c)
    (hpos : ∀ n, 0 < realValuationOrder v (a n))
    (hIhigh : ∀ y : B, y ∈ I → y ≠ 0 → c < realValuationOrder v y)
    (hsplit : ∀ y : B, y ∈ I → ∃ n, ∃ q ∈ I, y = a n * q)
    (M : AddSubmonoid ℝ) (h1 : (1 : ℝ) ∈ M)
    (hγ : ∀ n, realValuationOrder v (a n) ∈ M)
    (x : B) (hx0 : x ≠ 0) (hxI : x ∈ I) (hxM : realValuationOrder v x ∉ M) :
    ¬ Factorization.IsAtomicDomain (sourceIdealCut B A a I) := by
  let S := sourceIdealCut B A a I
  let o : S → ℝ := fun y => realValuationOrder v ((y : B) : K)
  let xS : S := ⟨x, sourceIdealCut_ideal_subset B A a I hxI⟩
  apply not_isAtomicDomain_of_atomOrders o M (by simp [o]) _ _ _ xS
    (by intro h; exact hx0 (congrArg Subtype.val h)) hxM
  · intro y z hy hz
    exact realValuationOrder_mul v
      (Subtype.coe_ne_coe.mpr (Subtype.coe_ne_coe.mpr hy))
      (Subtype.coe_ne_coe.mpr (Subtype.coe_ne_coe.mpr hz))
  · intro y hy
    exact realValuationOrder_eq_zero_of_isUnit v B hB (hy.map S.subtype)
  · intro y hy
    apply sourceIdealCut_order_mem v B hB A a ha I c hcoeff hhigh htie hIhigh M h1 hγ y
    intro hyI
    exact sourceIdealCut_ideal_not_irreducible v B hB A a I c hc hpos hIhigh hsplit y hyI hy

include hB ha hcoeff hhigh htie in
/-- A local nonatomic literal subring retaining the actual nonzero source ideal
and the specified fraction field. -/
theorem exists_local_nonatomic_source_ideal_cut [IsLocalRing B] [IsFractionRing B K]
    (hc : 0 ≤ c) (hpos : ∀ n, 0 < realValuationOrder v (a n))
    (hIhigh : ∀ y : B, y ∈ I → y ≠ 0 → c < realValuationOrder v y)
    (hsplit : ∀ y : B, y ∈ I → ∃ n, ∃ q ∈ I, y = a n * q)
    (M : AddSubmonoid ℝ) (h1 : (1 : ℝ) ∈ M)
    (hγ : ∀ n, realValuationOrder v (a n) ∈ M)
    (x : B) (hx0 : x ≠ 0) (hxI : x ∈ I) (hxM : realValuationOrder v x ∉ M) :
    ∃ S : Subring B, IsLocalRing S ∧ ¬ Factorization.IsAtomicDomain S ∧
      (I : Set B) ⊆ S ∧ I ≠ ⊥ ∧ IsFractionRing S K := by
  have hI : I ≠ ⊥ := by
    intro h
    exact hx0 (Ideal.mem_bot.mp (h ▸ hxI))
  refine ⟨sourceIdealCut B A a I,
    (show IsLocalRing (embeddedLocalSubring (sourceIdealPolynomialRing B A a I)) from
      inferInstance),
    not_isAtomicDomain_sourceIdealCut v B hB A a ha I c hcoeff hhigh htie hc hpos
      hIhigh hsplit M h1 hγ x hx0 hxI hxM,
    sourceIdealCut_ideal_subset B A a I, hI, ?_⟩
  exact isFractionRing_of_subring_common_nonzeroIdeal B _ I hI
    (sourceIdealCut_ideal_subset B A a I)

end Values
end HereditaryAtomicity

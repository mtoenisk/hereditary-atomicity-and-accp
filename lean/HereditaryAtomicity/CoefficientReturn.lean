import HereditaryAtomicity.IntegralDegree
import HereditaryAtomicity.ValuationPolynomial
import HereditaryAtomicity.SparseProductCut
import HereditaryAtomicity.ArithmeticCoefficients
import HereditaryAtomicity.SparseCutConductor

/-!
# Returning small normalization values to source coefficients

Only nonzero nonunit coefficients are selected. A single finite set of at most
the equation degree works simultaneously at all branches.
-/

open scoped NNReal
noncomputable section
namespace HereditaryAtomicity
open Polynomial

/-- A monic equation at a positive-valued nonzero root has a nonzero source
coefficient whose order lies between the root order and degree times that order. -/
theorem exists_coefficient_order_bounds
    {R K : Type*} [CommRing R] [Nontrivial R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) (v : Valuation K ℝ≥0)
    (hv : ∀ r : R, v (f r) ≤ 1)
    (p : Polynomial R) (hp : p.Monic) (g : K) (hg : g ≠ 0)
    (hgp : 0 < realValuationOrder v g) (hroot : p.eval₂ f g = 0) :
    ∃ i : ℕ, i < p.natDegree ∧ p.coeff i ≠ 0 ∧ ¬ IsUnit (p.coeff i) ∧
      realValuationOrder v g ≤ realValuationOrder v (f (p.coeff i)) ∧
      realValuationOrder v (f (p.coeff i)) ≤ p.natDegree * realValuationOrder v g := by
  obtain ⟨i, hi, j, hj, hij, heq, hmax⟩ :=
    polynomial_exists_maximal_valuation_tie f hf v p hp.ne_zero g hg hroot
  have hci : p.coeff i ≠ 0 := mem_support_iff.mp hi
  have hcj : p.coeff j ≠ 0 := mem_support_iff.mp hj
  have hfi : f (p.coeff i) ≠ 0 := (map_ne_zero_iff _ hf).mpr hci
  have hfj : f (p.coeff j) ≠ 0 := (map_ne_zero_iff _ hf).mpr hcj
  have hjd : j ≤ p.natDegree := le_natDegree_of_ne_zero hcj
  have hiord : realValuationOrder v (f (p.coeff i) * g^i) =
      realValuationOrder v (f (p.coeff i)) + i * realValuationOrder v g := by
    rw [realValuationOrder_mul v hfi (pow_ne_zero _ hg), realValuationOrder_pow]
  have hjord : realValuationOrder v (f (p.coeff j) * g^j) =
      realValuationOrder v (f (p.coeff j)) + j * realValuationOrder v g := by
    rw [realValuationOrder_mul v hfj (pow_ne_zero _ hg), realValuationOrder_pow]
  have heqord : realValuationOrder v (f (p.coeff i)) + i * realValuationOrder v g =
      realValuationOrder v (f (p.coeff j)) + j * realValuationOrder v g := by
    rw [← hiord, ← hjord]
    exact congrArg (fun t : ℝ≥0 => -Real.log (t : ℝ)) heq
  have hjnonneg : 0 ≤ realValuationOrder v (f (p.coeff j)) :=
    (realValuationOrder_nonneg_iff v hfj).mpr (hv _)
  have hijR : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
  have hlo : realValuationOrder v g ≤ realValuationOrder v (f (p.coeff i)) := by
    nlinarith
  have htop := hmax p.natDegree (natDegree_mem_support_of_nonzero hp.ne_zero)
  have htop' : v (g^p.natDegree) ≤ v (f (p.coeff i) * g^i) := by
    simpa only [hp.coeff_natDegree, map_one, one_mul] using htop
  have hupper := (realValuationOrder_le_iff v (mul_ne_zero hfi (pow_ne_zero _ hg))
    (pow_ne_zero _ hg)).mpr htop'
  rw [hiord, realValuationOrder_pow] at hupper
  have hhi : realValuationOrder v (f (p.coeff i)) ≤ p.natDegree * realValuationOrder v g := by
    have hn : 0 ≤ (i : ℝ) * realValuationOrder v g := mul_nonneg (Nat.cast_nonneg _) hgp.le
    linarith
  refine ⟨i, hij.trans_le hjd, hci, ?_, hlo, hhi⟩
  intro hu
  have huval := coefficient_unit_value f v hv hu
  have hzero : realValuationOrder v (f (p.coeff i)) = 0 := by
    simp only [realValuationOrder, huval, NNReal.coe_one, Real.log_one, neg_zero]
  linarith

/-- Simultaneous selection of finitely many coefficients. -/
theorem coefficient_return_finset
    {R K ι : Type*} [CommRing R] [Nontrivial R] [Field K] [Nonempty ι]
    (f : R →+* K) (hf : Function.Injective f) (v : ι → Valuation K ℝ≥0)
    (hv : ∀ i r, v i (f r) ≤ 1)
    (p : Polynomial R) (hp : p.Monic) (g : K) (hg : g ≠ 0)
    (hgp : ∀ i, 0 < realValuationOrder (v i) g) (hroot : p.eval₂ f g = 0) :
    ∃ T : Finset R, T.Nonempty ∧ T.card ≤ p.natDegree ∧
      (∀ c ∈ T, c ≠ 0 ∧ ¬ IsUnit c) ∧
      ∀ i, ∃ c ∈ T,
        realValuationOrder (v i) g ≤ realValuationOrder (v i) (f c) ∧
        realValuationOrder (v i) (f c) ≤ p.natDegree * realValuationOrder (v i) g := by
  classical
  let I := (Finset.range p.natDegree).filter (fun j => p.coeff j ≠ 0 ∧ ¬ IsUnit (p.coeff j))
  let T := I.image p.coeff
  have hchoose (i : ι) : ∃ c ∈ T,
      realValuationOrder (v i) g ≤ realValuationOrder (v i) (f c) ∧
      realValuationOrder (v i) (f c) ≤ p.natDegree * realValuationOrder (v i) g := by
    obtain ⟨j, hj, hc, hu, hlo, hhi⟩ := exists_coefficient_order_bounds
      f hf (v i) (hv i) p hp g hg (hgp i) hroot
    exact ⟨p.coeff j, Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hc, hu⟩, rfl⟩, hlo, hhi⟩
  refine ⟨T, ?_, ?_, ?_, hchoose⟩
  · obtain ⟨c, hc, _⟩ := hchoose (Classical.choice ‹Nonempty ι›)
    exact ⟨c, hc⟩
  · exact (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp hj).2

/-- Coefficient return at the actual normalized maximal branches of a Prüfer
overring. Applying this with the literal normalization gives coefficient return for the normalization. -/
theorem coefficient_return_normalized_pruefer
    (R : Type*) [CommRing R] [IsDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (B : Subring K) [IsFractionRing B K] [Algebra R B] [IsScalarTower R B K]
    [Ring.KrullDimLE 1 B] (hB : IsPrueferDomain B) (hfield : ¬ IsField B)
    (t : B) (ht0 : t ≠ 0) (htJ : t ∈ Ideal.jacobson (⊥ : Ideal B))
    {d : ℕ} (hdeg : IntegralDegreeLE R B d)
    (g : B) (hg0 : g ≠ 0) (hgJ : g ∈ Ideal.jacobson (⊥ : Ideal B)) :
    ∃ T : Finset R, T.Nonempty ∧ T.card ≤ d ∧
      (∀ c ∈ T, c ≠ 0 ∧ ¬ IsUnit c) ∧
      ∀ P : MaximalSpectrum B, ∃ c ∈ T,
        realValuationOrder (normalizedPrueferValuation B hB hfield t ht0 htJ P) g ≤
          realValuationOrder (normalizedPrueferValuation B hB hfield t ht0 htJ P)
            (algebraMap R K c) ∧
        realValuationOrder (normalizedPrueferValuation B hB hfield t ht0 htJ P)
            (algebraMap R K c) ≤
          d * realValuationOrder (normalizedPrueferValuation B hB hfield t ht0 htJ P) g := by
  let v := normalizedPrueferValuation B hB hfield t ht0 htJ
  obtain ⟨p, hp, hpd, hpg⟩ := hdeg g
  have hv : ∀ P r, v P (algebraMap R K r) ≤ 1 := by
    intro P r
    apply (normalizeRealValuation_le_one_iff _ _ _ _).mpr
    apply (mem_pruefer_iff_realValuations_le_one B hB hfield _).mp
    rw [IsScalarTower.algebraMap_apply R B K]
    exact (algebraMap R B r).property
  have hg : ∀ P, 0 < realValuationOrder (v P) g := by
    intro P
    exact (realValuationOrder_normalize_pos_iff _ _ _ _).mpr
      (pruefer_jacobson_real_order_pos B hB hfield hg0 hgJ P)
  have hroot : p.eval₂ (algebraMap R K) (g : K) = 0 := by
    change aeval (g : K) p = 0
    have he : (IsScalarTower.toAlgHom R B K) g = (g : K) := rfl
    simpa only [← aeval_algHom_apply, map_zero, he] using
      congrArg (IsScalarTower.toAlgHom R B K) hpg
  obtain ⟨T, hT, hcard, hcoeff, hreturn⟩ := coefficient_return_finset
    (algebraMap R K) (IsFractionRing.injective R K) v hv p hp g
      (Subtype.coe_ne_coe.mpr hg0) hg hroot
  refine ⟨T, hT, hcard.trans hpd, hcoeff, ?_⟩
  intro P
  obtain ⟨c, hc, hlo, hhi⟩ := hreturn P
  exact ⟨c, hc, hlo, hhi.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hpd) (hg P).le)⟩

end HereditaryAtomicity

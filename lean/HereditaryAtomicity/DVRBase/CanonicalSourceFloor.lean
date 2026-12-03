import HereditaryAtomicity.DVRBase.CanonicalSourceGrowth
import HereditaryAtomicity.DVRBase.BlockFloor

/-!
# Canonically completed block selection with prescribed source floors

The exponent floor is a function of the original ratio index. Every chosen
block retains that floor at its first original ratio, and satisfies the
canonical growth contract and every admissible-tail certificate.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped NNReal

variable {K : Type*} [Field K]

/-- The completed floor recursion retains the actual prescribed source chain
and uses no caller-supplied completion data. The floor is evaluated at the
selected original index, before the degree of that block is chosen. -/
theorem UniformizerChainData.exists_completed_source_certificate_with_floor
    (O R : Subring K) [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    (hOR : O ≤ R) (π : O) (hπ : Irreducible π) {t : ℕ → R}
    (C : UniformizerChainData (Subring.inclusion hOR π) t)
    (w : Valuation K ℝ≥0) (hO : ∀ a : O, w (a : K) ≤ 1)
    (hnorm : realValuationOrder w (π : K) = 1)
    (ht : ∀ n, 0 < realValuationOrder w (t n : K))
    (hc : ∀ n, 1 ≤ realValuationOrder w (C.endpoint n : K))
    (floor : ℕ → ℕ) :
    ∃ (D : SourceBlockData R) (a l : ℕ → ℕ),
      D.uniformizer = Subring.inclusion hOR π ∧ D.exponent = C.exponent ∧
      D.valuation = w ∧ StrictMono a ∧ a 0 = 0 ∧
      (∀ n, a (n + 1) = a n + l n + 1) ∧
      (∀ n, D.endpoint n = C.endpoint (a n)) ∧
      (∀ n, D.ratio n = sourceBlock t (a n) (l n)) ∧
      (∀ n, floor (a n) ≤ D.returnExponent n) ∧
      D.CanonicalGrowth O ∧
      ∀ Λ : Set ℕ, D.AdmissibleTail Λ →
        D.NoOutsideJunkFactorization O Λ ∧
        ¬ Factorization.IsAtomicDomain (D.sourceSubring O Λ) ∧
        D.sourceSubring O Λ ≤ R ∧ O ≤ D.sourceSubring O Λ ∧
        ∀ x : D.sourceSubring O Λ, w (x : K) ≤ 1 := by
  let : Algebra (FractionRing O) K := (coefficientFractionEmbedding O).toAlgebra
  have halg (x : K) : IsAlgebraic (FractionRing O) x := by
    let : IsScalarTower O (FractionRing O) K :=
      IsScalarTower.of_algebraMap_eq fun z =>
        (coefficientFractionEmbedding_algebraMap O z).symm
    exact (Algebra.IsAlgebraic.isAlgebraic (R := O) x).extendScalars
      (IsFractionRing.injective O (FractionRing O))
  let I : BlockInput R (FractionRing O) K (Subring.inclusion hOR π) t := {
    chain := C
    embedding := R.subtype
    embedding_injective := Subtype.val_injective
    valuation := w
    coefficient_orders := fun z hz => coefficientFraction_order_integral O w hO hπ hnorm hz
    source_algebraic := fun r => halg (r : K)
    endpoint_order_ge_one := hc
    uniformizer_order := hnorm
    ratio_positive := ht }
  let v := coefficientFractionValuation O w
  have hπf0 : algebraMap O (FractionRing O) π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).mpr hπ.ne_zero
  have hπford : realValuationOrder v (algebraMap O (FractionRing O) π) = 1 := by
    simpa only [v, coefficientFractionValuation, realValuationOrder,
      Valuation.comap_apply, coefficientFractionEmbedding_algebraMap] using hnorm
  have hπfv : v (algebraMap O (FractionRing O) π) < 1 :=
    (realValuationOrder_pos_iff v hπf0).mp (by rw [hπford]; norm_num)
  let := valuationNormCompletion_nontriviallyNormedField v hπf0 hπfv
  let := valuationCompletionNormedAlgebra v w (fun _ => rfl)
  let J := I.completed v (fun _ => rfl)
  have hJw (r : R) : J.valuation (J.embedding r) = w (r : K) :=
    completionValuation_algebraMap w (r : K)
  let F : ℕ → BlockState (ValuationNormCompletion v) (ValuationNormCompletion w) → ℕ :=
    fun _ s => floor s.index
  let D := J.floorToSourceBlockData BlockState.basisLoss F w hJw
  have hG : D.CanonicalGrowth O := by
    refine ⟨J.floorSelectedBasisConstant F, J.one_le_floorSelectedBasisConstant F, ?_, ?_⟩
    · exact J.floorSelectedBasisConstant_spec F
    · exact J.floor_actual_product_degree_growth F w hJw
  refine ⟨D, J.floorIndex BlockState.basisLoss F, J.floorLength BlockState.basisLoss F,
    rfl, rfl, rfl, J.floorIndex_strictMono _ _, J.floorIndex_zero _ _,
    J.floorIndex_succ _ _, (fun _ => rfl), (fun _ => rfl), ?_, hG, ?_⟩
  · exact J.floorReturnExponent_ge BlockState.basisLoss F
  · intro Λ hΛ
    exact D.source_certificate_and_containment_of_canonicalGrowth O π hπ rfl hOR hO hG Λ hΛ

end HereditaryAtomicity.DVRBase

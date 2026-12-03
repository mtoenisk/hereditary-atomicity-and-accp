import HereditaryAtomicity.DVRBase.IntersectionReturn
import HereditaryAtomicity.DVRBase.SourceSupportSelection
import HereditaryAtomicity.DVRBase.CanonicalSourceFloor
import HereditaryAtomicity.DVRBase.LocalCertificate
import HereditaryAtomicity.DVRBase.UniformFamilyReturn

/-!
# Initial-segment source chains

The source chain has ratios supported on a specified family of maximal ideals.
Whenever an endpoint lies at a place, all earlier ratios lie there. The actual
floor-controlled block construction and fresh quotient return give a nonatomic
literal intersection with the original domain.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped BigOperators NNReal
variable {K : Type*} [Field K]

/-- The normalized IS assembly, with uniform original-ratio returns exposed
as an intermediate input. The final family-return theorem supplies these
uniform integers from algebraicity of the coefficient DVR. -/
theorem initial_segment_exists_source_certificate_of_uniform_returns
    (D O : Subring K) [IsFractionRing D K] [IsDiscreteValuationRing O]
    [Algebra.IsAlgebraic O K] (places : Set (MaximalSpectrum D))
    (hOA : ∀ Q ∈ places, O ≤ sourceMaximalStalk D Q)
    (M : MaximalSpectrum D) (hM : M ∈ places)
    (π : O) (hπ : Irreducible π) (κ : ℕ) (hκ : 0 < κ)
    (c t : ℕ → D) (hc0 : ∀ n, c n ≠ 0)
    (htop : (c 0 : K) = (π : K) ^ κ)
    (hstep : ∀ n, c n = c (n + 1) * t n)
    (hsupport : ∀ n (Q : MaximalSpectrum D), t n ∈ Q.asIdeal → Q ∈ places)
    (hinitial : ∀ Q ∈ places, ∀ n, c n ∈ Q.asIdeal → ∀ i < n, t i ∈ Q.asIdeal)
    (hcM : ∀ n, c n ∈ M.asIdeal)
    (floor : ℕ → ℕ) (hfloorpos : ∀ n, 0 < floor n)
    (hreturn : ∀ Q ∈ places, ∀ n, t n ∈ Q.asIdeal →
      (t n : K) ^ floor n / (π : K) ^ κ ∈ sourceMaximalStalk D Q)
    (w : Valuation K ℝ≥0) (hO : ∀ a : O, w (a : K) ≤ 1)
    (hnorm : realValuationOrder w (π : K) = 1)
    (htpos : ∀ n, 0 < realValuationOrder w (t n : K))
    (hcval : ∀ n, 1 ≤ realValuationOrder w (c n : K)) :
    ∃ (B : SourceBlockData (sourceMaximalStalk D M)) (a l : ℕ → ℕ),
      B.uniformizer = Subring.inclusion (hOA M hM) π ∧ B.exponent = κ ∧
      B.valuation = w ∧ StrictMono a ∧ a 0 = 0 ∧
      (∀ n, a (n + 1) = a n + l n + 1) ∧
      (∀ n, (B.endpoint n : K) = (c (a n) : K)) ∧
      (∀ n, (B.ratio n : K) = ((sourceBlock t (a n) (l n) : D) : K)) ∧
      ∀ Λ : Set ℕ, B.AdmissibleTail Λ →
        B.NoOutsideJunkFactorization O Λ ∧
        (∀ Q ∈ places, B.sourceSubring O Λ ≤ sourceMaximalStalk D Q) ∧
        (∀ x : B.sourceSubring O Λ, w (x : K) ≤ 1) ∧
        ¬ Factorization.IsAtomicDomain ↥(B.sourceSubring O Λ ⊓ D) := by
  let R := sourceMaximalStalk D M
  let πR : R := Subring.inclusion (hOA M hM) π
  let tR : ℕ → R := fun n => sourceMaximalMap D M (t n)
  have htM (n : ℕ) : t n ∈ M.asIdeal := hinitial M hM (n + 1) (hcM _) n (by omega)
  have hπK : (π : K) ≠ 0 := Subtype.coe_ne_coe.mpr hπ.ne_zero
  let C : UniformizerChainData πR tR := {
    exponent := κ
    exponent_pos := hκ
    endpoint := fun n => sourceMaximalMap D M (c n)
    endpoint_ne_zero := fun n => (map_ne_zero_iff _
      (Subring.inclusion_injective (le_sourceMaximalStalk D M))).mpr (hc0 n)
    top := Subtype.ext htop
    step := fun n => by simpa only [map_mul] using congrArg (sourceMaximalMap D M) (hstep n)
    ratio_power := fun n => ⟨floor n, hfloorpos n,
      ⟨⟨(t n : K) ^ floor n / (π : K) ^ κ, hreturn M hM n (htM n)⟩,
        Subtype.ext (by
          change (t n : K) ^ floor n =
            (π : K) ^ κ * ((t n : K) ^ floor n / (π : K) ^ κ)
          field_simp)⟩⟩ }
  obtain ⟨B, a, l, hBπ, hBexp, hBw, ha, ha0, hasucc, hBc, hBt, hBfloor, _, hcert⟩ :=
    UniformizerChainData.exists_completed_source_certificate_with_floor O R (hOA M hM)
      π hπ C w hO hnorm htpos hcval floor
  have hbexp : B.exponent = κ := hBexp
  have hbπ : (B.uniformizer : K) = (π : K) := congrArg R.subtype hBπ
  have hbendpoint (n : ℕ) : (B.endpoint n : K) = (c (a n) : K) :=
    congrArg R.subtype (hBc n)
  have hbratio (n : ℕ) : (B.ratio n : K) = ((sourceBlock t (a n) (l n) : D) : K) := by
    rw [hBt n]
    simp only [sourceBlock, SubmonoidClass.coe_finsetProd, coe_sourceMaximalMap, tR]
  have hretB : ∀ Q ∈ places, ∀ n, c (a n) ∈ Q.asIdeal → ∀ i < n,
      (B.ratio i : K) ^ B.returnExponent i / (B.uniformizer : K) ^ B.exponent ∈
        sourceMaximalStalk D Q := by
    apply B.selected_prefix_power_return D places c t a l floor ha hbendpoint hbratio hBfloor
      hinitial
    intro Q hQ i hi
    rw [hbπ, hbexp]
    exact hreturn Q hQ i hi
  have hunit := SourceBlockData.selected_ratio_unit_elsewhere D places t a l hsupport
  refine ⟨B, a, l, hBπ, hbexp, hBw, ha, ha0, hasucc, hbendpoint, hbratio, ?_⟩
  intro Λ hΛ
  obtain ⟨hno, _, _, _, hbound⟩ := hcert Λ hΛ
  have hOB : ∀ x : O, B.valuation (x : K) ≤ 1 := by simpa only [hBw] using hO
  have hS : ∀ Q ∈ places, B.sourceSubring O Λ ≤ sourceMaximalStalk D Q := by
    intro Q hQ
    apply (B.sourceSubring_le_sourceRing O Λ).trans
    have hz (n : ℕ) : (B.endpoint n : K) ∈ sourceMaximalStalk D Q := by
      rw [hbendpoint]
      exact le_sourceMaximalStalk D Q (c (a n)).property
    have hy (n : ℕ) : (B.ratio n : K) ∈ sourceMaximalStalk D Q := by
      rw [hbratio]
      exact le_sourceMaximalStalk D Q (sourceBlock t (a n) (l n)).property
    apply B.sourceRing_le_of_initial_segment O _ (hOA Q hQ) (hbπ ▸ π.property) hz hy
    intro n hu i hi
    apply hretB Q hQ n _ i hi
    by_contra he
    apply hu
    have hh := (isUnit_sourceMaximalMap_iff D Q (c (a n))).mpr he
    convert hh using 1
    exact Subtype.ext (hbendpoint n)
  refine ⟨hno, hS, hbound, ?_⟩
  apply B.not_isAtomicDomain_intersection_of_no_factorization D places O hOB Λ hΛ.cofinal hS
    (fun n => sourceBlock t (a n) (l n)) (fun n => (hbratio n).symm) hunit _ hno
  rw [hbendpoint]
  exact (c (a 1)).property


/-- The initial-segment construction over an arbitrary embedded coefficient DVR. The uniform return
exponents, floor-controlled blocks, completion, kernel certificate and source
intersection return are all constructed from the stated chain and supports. -/
theorem initial_segment_exists_source_certificate
    (D O : Subring K) [IsFractionRing D K] [IsDiscreteValuationRing O]
    [Algebra.IsAlgebraic O K] (places : Set (MaximalSpectrum D))
    (hOA : ∀ Q ∈ places, O ≤ sourceMaximalStalk D Q)
    (M : MaximalSpectrum D) (hM : M ∈ places)
    (π : O) (hπ : Irreducible π) (κ : ℕ) (hκ : 0 < κ)
    (c t : ℕ → D) (hc0 : ∀ n, c n ≠ 0)
    (htop : (c 0 : K) = (π : K) ^ κ)
    (hstep : ∀ n, c n = c (n + 1) * t n)
    (hsupport : ∀ n (Q : MaximalSpectrum D), t n ∈ Q.asIdeal → Q ∈ places)
    (hinitial : ∀ Q ∈ places, ∀ n, c n ∈ Q.asIdeal → ∀ i < n, t i ∈ Q.asIdeal)
    (hcM : ∀ n, c n ∈ M.asIdeal)
    (w : Valuation K ℝ≥0) (hO : ∀ a : O, w (a : K) ≤ 1)
    (hnorm : realValuationOrder w (π : K) = 1)
    (htpos : ∀ n, 0 < realValuationOrder w (t n : K))
    (hcval : ∀ n, 1 ≤ realValuationOrder w (c n : K)) :
    ∃ (B : SourceBlockData (sourceMaximalStalk D M)) (a l : ℕ → ℕ),
      B.uniformizer = Subring.inclusion (hOA M hM) π ∧ B.exponent = κ ∧
      B.valuation = w ∧ StrictMono a ∧ a 0 = 0 ∧
      (∀ n, a (n + 1) = a n + l n + 1) ∧
      (∀ n, (B.endpoint n : K) = (c (a n) : K)) ∧
      (∀ n, (B.ratio n : K) = ((sourceBlock t (a n) (l n) : D) : K)) ∧
      ∀ Λ : Set ℕ, B.AdmissibleTail Λ →
        B.NoOutsideJunkFactorization O Λ ∧
        (∀ Q ∈ places, B.sourceSubring O Λ ≤ sourceMaximalStalk D Q) ∧
        (∀ x : B.sourceSubring O Λ, w (x : K) ≤ 1) ∧
        ¬ Factorization.IsAtomicDomain ↥(B.sourceSubring O Λ ⊓ D) := by
  choose floor hfloorpos hreturn using fun n =>
    exists_pos_pow_div_mem_at_nonunit_stalks D O places hOA π hπ κ (t n)
  exact initial_segment_exists_source_certificate_of_uniform_returns D O places hOA M hM
    π hπ κ hκ c t hc0 htop hstep hsupport hinitial hcM floor hfloorpos
    (fun Q hQ n hn => hreturn n Q hQ hn) w hO hnorm htpos hcval

/-- IS contradicts hereditary atomicity of the original source, with no
hereditary atomicity assumption or conclusion about a localization. -/
theorem initial_segment_not_hereditarilyAtomic
    (D O : Subring K) [IsFractionRing D K] [IsDiscreteValuationRing O]
    [Algebra.IsAlgebraic O K] (places : Set (MaximalSpectrum D))
    (hOA : ∀ Q ∈ places, O ≤ sourceMaximalStalk D Q)
    (M : MaximalSpectrum D) (hM : M ∈ places)
    (π : O) (hπ : Irreducible π) (κ : ℕ) (hκ : 0 < κ)
    (c t : ℕ → D) (hc0 : ∀ n, c n ≠ 0)
    (htop : (c 0 : K) = (π : K) ^ κ)
    (hstep : ∀ n, c n = c (n + 1) * t n)
    (hsupport : ∀ n (Q : MaximalSpectrum D), t n ∈ Q.asIdeal → Q ∈ places)
    (hinitial : ∀ Q ∈ places, ∀ n, c n ∈ Q.asIdeal → ∀ i < n, t i ∈ Q.asIdeal)
    (hcM : ∀ n, c n ∈ M.asIdeal)
    (w : Valuation K ℝ≥0) (hO : ∀ a : O, w (a : K) ≤ 1)
    (hnorm : realValuationOrder w (π : K) = 1)
    (htpos : ∀ n, 0 < realValuationOrder w (t n : K))
    (hcval : ∀ n, 1 ≤ realValuationOrder w (c n : K)) :
    ¬ Factorization.IsHereditarilyAtomic D := by
  obtain ⟨B, a, l, _, _, _, _, _, _, _, _, hcert⟩ :=
    initial_segment_exists_source_certificate D O places hOA M hM π hπ κ hκ c t hc0
      htop hstep hsupport hinitial hcM w hO hnorm htpos hcval
  obtain ⟨N, _, hN⟩ := B.exists_admissibleTail
  have hnot := (hcert (Set.Ici N) hN).2.2.2
  intro hD
  exact hnot (hD.of_injective (Subring.inclusion inf_le_right)
    (Subring.inclusion_injective inf_le_right)).isAtomicDomain


/-- IS at the prescribed dominating valuation ring. Its endpoint-floor
hypothesis is the intrinsic statement `cₙ/π ∈ V`, equivalent to the normalized
inequality in the note. Normalization and positivity of every original ratio
are derived, rather than supplied as extra hypotheses. -/
theorem initial_segment_not_hereditarilyAtomic_at_valuationSubring
    (D O : Subring K) [IsFractionRing D K] [IsDiscreteValuationRing O]
    [Algebra.IsAlgebraic O K] (places : Set (MaximalSpectrum D))
    (hOA : ∀ Q ∈ places, O ≤ sourceMaximalStalk D Q)
    (M : MaximalSpectrum D) (hM : M ∈ places)
    (π : O) (hπ : Irreducible π) (hπD : (π : K) ∈ D) (κ : ℕ) (hκ : 0 < κ)
    (c t : ℕ → D) (hc0 : ∀ n, c n ≠ 0)
    (htop : (c 0 : K) = (π : K) ^ κ)
    (hstep : ∀ n, c n = c (n + 1) * t n)
    (hsupport : ∀ n (Q : MaximalSpectrum D), t n ∈ Q.asIdeal → Q ∈ places)
    (hinitial : ∀ Q ∈ places, ∀ n, c n ∈ Q.asIdeal → ∀ i < n, t i ∈ Q.asIdeal)
    (hcM : ∀ n, c n ∈ M.asIdeal)
    (V : ValuationSubring K) (hMV : sourceMaximalStalk D M ≤ V.toSubring)
    (hcenter : ∀ d : D, d ∈ M.asIdeal → (d : K) ∈ V.nonunits)
    (hcV : ∀ n, (c n : K) / (π : K) ∈ V) :
    ¬ Factorization.IsHereditarilyAtomic D := by
  let πD : D := ⟨π, hπD⟩
  have hπM : πD ∈ M.asIdeal := by
    apply (inferInstance : M.asIdeal.IsPrime).mem_of_pow_mem κ
    have heq : πD ^ κ = c 0 := Subtype.ext htop.symm
    rw [heq]
    exact hcM 0
  obtain ⟨w, hnorm, hval, hpos⟩ :=
    exists_normalized_realValuation_of_valuationSubring O V ((hOA M hM).trans hMV)
      π hπ (hcenter πD hπM)
  have hO : ∀ a : O, w (a : K) ≤ 1 :=
    fun a => (hval a).mpr (hMV (hOA M hM a.property))
  have ht0 (n : ℕ) : t n ≠ 0 := by
    intro he
    exact hc0 n (by rw [hstep n, he, mul_zero])
  have htpos (n : ℕ) : 0 < realValuationOrder w (t n : K) :=
    (hpos (t n) (Subtype.coe_ne_coe.mpr (ht0 n))).mpr
      (hcenter (t n) (hinitial M hM (n + 1) (hcM _) n (by omega)))
  have hcval (n : ℕ) : 1 ≤ realValuationOrder w (c n : K) := by
    have hn0 : (c n : K) ≠ 0 := Subtype.coe_ne_coe.mpr (hc0 n)
    have hπ0 : (π : K) ≠ 0 := Subtype.coe_ne_coe.mpr hπ.ne_zero
    have hnn := (realValuationOrder_nonneg_iff w (div_ne_zero hn0 hπ0)).mpr
      ((hval _).mpr (hcV n))
    rw [realValuationOrder_div w hn0 hπ0, hnorm] at hnn
    linarith
  exact initial_segment_not_hereditarilyAtomic D O places hOA M hM π hπ κ hκ c t hc0
    htop hstep hsupport hinitial hcM w hO hnorm htpos hcval

end HereditaryAtomicity.DVRBase

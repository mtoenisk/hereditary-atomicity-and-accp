import HereditaryAtomicity.DVRBase.CoefficientRestrictionBezout
import HereditaryAtomicity.DVRBase.DatumEnlargement
import HereditaryAtomicity.DVRBase.FrobeniusCoefficientBase
import HereditaryAtomicity.DVRBase.FiniteConductorReturn
import HereditaryAtomicity.DVRBase.CoefficientOrderCharacterization
import HereditaryAtomicity.DVRBase.CoefficientClientsConductor
import HereditaryAtomicity.DVRBase.CommonSupportLocalization

/-! Actual datum correction and the complete common-support UCALL theorem.
Finite datum enlargement, RES/IC, Frobenius return, finite conductor scaling
and ATC are constructed from the original source-chain hypotheses. -/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped NNReal
variable {K : Type*} [Field K]

/-- The actual normalization subring has the unchanged ambient fraction field. -/
instance normalizationSubring_isFractionRing (A : Subring K) [IsFractionRing A K] :
    IsFractionRing (integralClosure A K).toSubring K :=
  isFractionRing_of_subring_le A (integralClosure A K).toSubring
    (fun a ha => (integralClosure A K).algebraMap_mem (⟨a, ha⟩ : A))

/-- The literal integral correction data produced by RES and IC at the
unchanged chosen normalization branch. -/
structure IntegralCoefficientCorrection (A O : Subring K) (x : K)
    (w : Valuation K ℝ≥0) where
  uniformizer : O
  irreducible : Irreducible uniformizer
  uniformizer_integral : IsIntegral A (uniformizer : K)
  uniformizer_jacobson : (⟨(uniformizer : K), uniformizer_integral⟩ : integralClosure A K) ∈
    (⊥ : Ideal (integralClosure A K)).jacobson
  unit : Oˣ
  unit_integral : IsIntegral A (unit : K)
  exponent : ℕ
  exponent_pos : 0 < exponent
  normalized : realValuationOrder w (uniformizer : K) = 1
  top_order : realValuationOrder w x = exponent
  anchor : (unit : K) * x = (uniformizer : K) ^ exponent

/-- IC at a genuine discrete restriction, with both the corrected uniformizer
and its integral correction quotient returned as actual elements of that DVR. -/
theorem exists_integralCoefficientCorrection
    (A O : Subring K) [IsFractionRing A K] [Ring.KrullDimLE 1 A]
    [IsDiscreteValuationRing O]
    (hB : IsPrueferDomain (integralClosure A K))
    (P : MaximalSpectrum (integralClosure A K))
    (L : Subfield K)
    (hOeq : O = (prueferMaximalValuation (integralClosure A K).toSubring hB P).toSubring ⊓ L.toSubring)
    (r : O) (hr : Irreducible r) (x : A) (hx0 : x ≠ 0)
    (hxJ : x ∈ (⊥ : Ideal A).jacobson) (hxL : (x : K) ∈ L)
    (w : Valuation K ℝ≥0) (hnorm : realValuationOrder w (r : K) = 1)
    (hring : ∀ z : K, w z ≤ 1 ↔ z ∈ prueferMaximalValuation (integralClosure A K).toSubring hB P)
    (hcenter : ∀ z : K, z ≠ 0 → (0 < realValuationOrder w z ↔
      z ∈ (prueferMaximalValuation (integralClosure A K).toSubring hB P).nonunits)) :
    Nonempty (IntegralCoefficientCorrection A O (x : K) w) := by
  let B := (integralClosure A K).toSubring
  let V := prueferMaximalValuation B hB P
  let : Ring.KrullDimLE 1 B := krullDimLE_one_of_integral A (integralClosure A K)
  have hAV : A ≤ V.toSubring := fun a ha =>
    LocalSubring.le_ofPrime B P.asIdeal ((integralClosure A K).algebraMap_mem (⟨a, ha⟩ : A))
  have hOV : O ≤ V.toSubring := by rw [hOeq]; exact inf_le_left
  have hOL : O ≤ L.toSubring := by rw [hOeq]; exact inf_le_right
  have hOw : ∀ a : O, w (a : K) ≤ 1 := fun a => (hring a).mpr (hOV a.property)
  let xB : B := algebraMap A (integralClosure A K) x
  have hxBJ : xB ∈ (⊥ : Ideal B).jacobson :=
    map_jacobson_le_of_integral (algebraMap A (integralClosure A K))
      Algebra.IsIntegral.isIntegral (Ideal.mem_map_of_mem _ hxJ)
  have hxV : (x : K) ∈ V.nonunits := V.mem_nonunits_iff.mpr
    ((prueferMaximalValuation_lt_one_iff B hB P xB).mpr
      ((sInf_le ⟨bot_le, P.isMaximal⟩ : (⊥ : Ideal B).jacobson ≤ P.asIdeal) hxBJ))
  have hxK : (x : K) ≠ 0 := Subtype.coe_ne_coe.mpr hx0
  have hfield : ¬ IsField B := by
    intro hf
    have hbot : (⊥ : Ideal B).jacobson = ⊥ :=
      le_antisymm (sInf_le ⟨le_rfl, Ring.isField_iff_maximal_bot.mp hf⟩) bot_le
    have hz : xB = 0 := by simpa only [hbot, Ideal.mem_bot] using hxBJ
    exact hxK (congrArg (fun b : B => (b : K)) hz)
  let xO : O := ⟨x, by rw [hOeq]; exact ⟨hAV x.property, hxL⟩⟩
  obtain ⟨m, _, _, _, hmval, _⟩ := exists_normalized_dvr_coefficient_power O r hr w hOw hnorm
    xO (fun h => hxK (congrArg (fun a : O => (a : K)) h))
  change realValuationOrder w (x : K) = (m : ℝ) at hmval
  have hm : 0 < m := by
    have hp := (hcenter x hxK).mpr hxV
    change realValuationOrder w (x : K) = (m : ℝ) at hmval
    rw [hmval] at hp
    exact_mod_cast hp
  let rL : L := ⟨r, hOL r.property⟩
  let xL : L := ⟨x, hxL⟩
  have hwV : w.valuationSubring = V := by ext z; exact hring z
  obtain ⟨π, hπB, hπ0, hπJ, hπord, huB⟩ :=
    exists_coefficient_anchor_pruefer_of_jacobson B hB hfield L.subtype P w hwV
      rL xL (fun h => hr.ne_zero (Subtype.ext (congrArg (fun z : L => (z : K)) h)))
      (fun h => hxK (congrArg (fun z : L => (z : K)) h)) xB.property hxBJ m hm hnorm hmval
  change realValuationOrder w (π : K) = 1 at hπord
  have hπO : (π : K) ∈ O := by
    rw [hOeq]
    exact ⟨LocalSubring.le_ofPrime B P.asIdeal hπB, π.property⟩
  let πO : O := ⟨π, hπO⟩
  have hπirr : Irreducible πO := coefficient_irreducible_of_order_one O w hOw r hr hnorm πO hπord
  let uL : L := π ^ m / xL
  let uO : O := ⟨uL, by rw [hOeq]; exact ⟨LocalSubring.le_ofPrime B P.asIdeal huB, uL.property⟩⟩
  have hπK : (π : K) ≠ 0 := Subtype.coe_ne_coe.mpr hπ0
  have huK : (uO : K) ≠ 0 := div_ne_zero (pow_ne_zero m hπK) hxK
  have huord : realValuationOrder w (uO : K) = 0 := by
    change realValuationOrder w ((π : K) ^ m / (x : K)) = 0
    rw [realValuationOrder_div w (pow_ne_zero m hπK) hxK,
      realValuationOrder_pow, hπord, hmval]
    simp
  obtain ⟨u, hu⟩ := coefficient_isUnit_of_order_zero O w hOw r hr hnorm uO
    (fun hz => huK (congrArg (fun z : O => (z : K)) hz)) huord
  have hucoe : (u : K) = (π : K) ^ m / (x : K) := congrArg (fun z : O => (z : K)) hu
  refine ⟨⟨πO, hπirr, hπB, hπJ, u, ?_, m, hm, hπord, hmval, ?_⟩⟩
  · rw [hucoe]
    exact huB
  · rw [hucoe]
    exact div_mul_cancel₀ _ hxK

/-- Finite datum enlargement followed by genuine RES and IC. The original
chosen normalization branch is retained; the original top is adjoined before
its integer order and the correction are constructed. -/
theorem exists_enlarged_integralCoefficientCorrection
    (A O₀ : Subring K) [IsFractionRing A K] [Ring.KrullDimLE 1 A]
    [IsDiscreteValuationRing O₀] [Algebra.IsAlgebraic O₀ K]
    (hB : IsPrueferDomain (integralClosure A K))
    (P : MaximalSpectrum (integralClosure A K))
    (hOV : O₀ ≤ (prueferMaximalValuation (integralClosure A K).toSubring hB P).toSubring)
    (r₀ : O₀) (hr₀ : Irreducible r₀)
    (hrV : (r₀ : K) ∈ (prueferMaximalValuation (integralClosure A K).toSubring hB P).nonunits)
    (x : A) (hx0 : x ≠ 0) (hxJ : x ∈ (⊥ : Ideal A).jacobson) :
    ∃ (O : Subring K) (w : Valuation K ℝ≥0),
      IsDiscreteValuationRing O ∧ Algebra.IsAlgebraic O K ∧
      (∀ a : O, w (a : K) ≤ 1) ∧
      (∀ z : K, w z ≤ 1 ↔ z ∈ prueferMaximalValuation (integralClosure A K).toSubring hB P) ∧
      (∀ z : K, z ≠ 0 → (0 < realValuationOrder w z ↔
        z ∈ (prueferMaximalValuation (integralClosure A K).toSubring hB P).nonunits)) ∧
      Nonempty (IntegralCoefficientCorrection A O (x : K) w) := by
  let : Algebra (FractionRing O₀) K := datumFractionAlgebra O₀
  let V := prueferMaximalValuation (integralClosure A K).toSubring hB P
  obtain ⟨hDVR, halg, _, _, hxL, r, hr, _, w, hnorm, hring, hcenter⟩ :=
    exists_normalized_enlarged_datum O₀ V hOV r₀ hr₀ hrV (x : K)
  let O := datumRing O₀ V (x : K)
  let : IsDiscreteValuationRing O := hDVR
  refine ⟨O, w, hDVR, halg, (fun a => (hring a).mpr a.property.1), hring, hcenter, ?_⟩
  exact exists_integralCoefficientCorrection A O hB P (datumField O₀ (x : K)).toSubfield
    rfl r hr x hx0 hxJ hxL w hnorm hring hcenter

/-- The corrected datum after an actual Frobenius return to the source.
Its order identity preserves all original chain orders after powering. -/
structure ReturnedCoefficientPreparation (A : Subring K) (p : ℕ) (x : K)
    (w : Valuation K ℝ≥0) where
  frobeniusExponent : ℕ
  coefficient : Subring K
  coefficient_dvr : IsDiscreteValuationRing coefficient
  coefficient_algebraic : Algebra.IsAlgebraic coefficient K
  uniformizerSource : A
  uniformizer : coefficient
  uniformizer_eq : (uniformizerSource : K) = (uniformizer : K)
  irreducible : Irreducible uniformizer
  jacobson : uniformizerSource ∈ (⊥ : Ideal A).jacobson
  unit : coefficientˣ
  unit_integral : IsIntegral A (unit : K)
  exponent : ℕ
  exponent_pos : 0 < exponent
  anchor : (unit : K) * x ^ (p ^ frobeniusExponent) = (uniformizer : K) ^ exponent
  valuation : Valuation K ℝ≥0
  normalized : realValuationOrder valuation (uniformizer : K) = 1
  bounded_source : ∀ a : A, valuation (a : K) ≤ 1
  bounded_coefficient : ∀ a : coefficient, valuation (a : K) ≤ 1
  order_power : ∀ z : K, realValuationOrder valuation (z ^ (p ^ frobeniusExponent)) =
    realValuationOrder w z

/-- The actual Jacobson-return exponent and Frobenius image coefficient ring
are constructed from the integral IC correction. -/
theorem IntegralCoefficientCorrection.exists_returnedPreparation
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {A O : Subring K} [IsFractionRing A K] [Ring.KrullDimLE 1 A]
    [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    {x : K} {w : Valuation K ℝ≥0} (C : IntegralCoefficientCorrection A O x w)
    (hA : ∀ a : A, w (a : K) ≤ 1) (hO : ∀ a : O, w (a : K) ≤ 1) :
    Nonempty (ReturnedCoefficientPreparation A p x w) := by
  let πN : integralClosure A K := ⟨C.uniformizer, C.uniformizer_integral⟩
  obtain ⟨e, πA, hπA, hπJ⟩ := normalization_jacobson_exists_primePower_mem A πN
    C.uniformizer_jacobson p (Fact.out : p.Prime).one_lt
  let Oq := frobeniusCoefficientRing O p e
  let : Algebra.IsAlgebraic Oq K := frobeniusCoefficientRing_isAlgebraic O p e
  let πq := frobeniusCoefficientUniformizer O p e C.uniformizer
  let uq := frobeniusCoefficientUnit O p e C.unit
  let wq := frobeniusCoefficientValuation p e w
  refine ⟨{
    frobeniusExponent := e
    coefficient := Oq
    coefficient_dvr := inferInstance
    coefficient_algebraic := inferInstance
    uniformizerSource := πA
    uniformizer := πq
    uniformizer_eq := hπA
    irreducible := frobeniusCoefficientUniformizer_irreducible O p e C.uniformizer C.irreducible
    jacobson := hπJ
    unit := uq
    unit_integral := ?_
    exponent := C.exponent
    exponent_pos := C.exponent_pos
    anchor := ?_
    valuation := wq
    normalized := frobeniusCoefficientValuation_normalized O p e w C.uniformizer C.normalized
    bounded_source := fun a => (frobeniusCoefficientValuation_le_one_iff p e w a).mpr (hA a)
    bounded_coefficient := frobeniusCoefficientValuation_bounded O p e w hO
    order_power := frobeniusCoefficientValuation_order_pow p e w
  }⟩
  · exact C.unit_integral.pow (p ^ e)
  · change (C.unit : K) ^ (p ^ e) * x ^ (p ^ e) =
      ((C.uniformizer : K) ^ (p ^ e)) ^ C.exponent
    rw [← mul_pow, C.anchor, ← pow_mul, ← pow_mul, Nat.mul_comm C.exponent (p ^ e)]

/-- The returned datum is fed into the actual powered chain and common-support
conductor client. Original source Jacobson and ratio positivity are preserved. -/
theorem ReturnedCoefficientPreparation.not_hereditarilyAtomic_of_common_support
    {p : ℕ} [Fact p.Prime] [CharP K p]
    {A G : Subring K} [IsFractionRing A K] [Ring.KrullDimLE 1 A] [IsFractionRing G K]
    (hGA : G ≤ A) (x t : ℕ → G) (hx : ∀ n, x n ≠ 0)
    (hxJ : Subring.inclusion hGA (x 0) ∈ (⊥ : Ideal A).jacobson)
    (htJ : ∀ n, Subring.inclusion hGA (t n) ∈ (⊥ : Ideal A).jacobson)
    (hstep : ∀ n, x n = x (n + 1) * t n)
    {w : Valuation K ℝ≥0} (C : ReturnedCoefficientPreparation A p (x 0 : K) w)
    (ht : ∀ n, 0 < realValuationOrder w (t n : K))
    (places : Set (MaximalSpectrum G))
    (hplaces : ∀ M ∈ places, A ≤ sourceMaximalStalk G M)
    (hunits : ∀ n M, M ∉ places → IsUnit (sourceMaximalMap G M (t n))) :
    ¬ Factorization.IsHereditarilyAtomic G := by
  let : IsDiscreteValuationRing C.coefficient := C.coefficient_dvr
  let : Algebra.IsAlgebraic C.coefficient K := C.coefficient_algebraic
  let q := p ^ C.frobeniusExponent
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  let xq := fun n => x n ^ q
  let tq := fun n => t n ^ q
  have hxq : ∀ n, xq n ≠ 0 := fun n => pow_ne_zero q (hx n)
  have hxqJ : Subring.inclusion hGA (xq 0) ∈ (⊥ : Ideal A).jacobson := by
    change Subring.inclusion hGA (x 0 ^ q) ∈ _
    rw [map_pow]
    exact Ideal.pow_mem_of_mem _ hxJ q hq
  have htqJ : ∀ n, Subring.inclusion hGA (tq n) ∈ (⊥ : Ideal A).jacobson := by
    intro n
    change Subring.inclusion hGA (t n ^ q) ∈ _
    rw [map_pow]
    exact Ideal.pow_mem_of_mem _ (htJ n) q hq
  have hstepq : ∀ n, xq n = xq (n + 1) * tq n := by
    intro n
    change x n ^ q = x (n + 1) ^ q * t n ^ q
    rw [hstep n, mul_pow]
  apply conductor_atc_not_hereditarilyAtomic_of_common_support p A C.coefficient G hGA
    C.uniformizerSource C.uniformizer C.uniformizer_eq C.irreducible C.jacobson
    C.unit C.unit_integral C.exponent C.exponent_pos xq tq hxq hxqJ htqJ hstepq C.anchor
    C.valuation C.bounded_source C.bounded_coefficient C.normalized ?_ places hplaces ?_
  · intro n
    change 0 < realValuationOrder C.valuation ((t n : K) ^ q)
    rw [C.order_power]
    exact ht n
  · intro n M hM
    change IsUnit (sourceMaximalMap G M (t n ^ q))
    rw [map_pow]
    exact (hunits n M hM).pow q

/-- Actual common-support source assembly from one original normalization
branch datum. Finite enlargement, RES, IC, Frobenius return, arithmetic
coefficients, finite conductor and ATC are all discharged internally. -/
theorem not_hereditarilyAtomic_of_pruefer_datum_common_support
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (A G O₀ : Subring K) [IsFractionRing A K] [Ring.KrullDimLE 1 A]
    [IsFractionRing G K] [IsDiscreteValuationRing O₀] [Algebra.IsAlgebraic O₀ K]
    (hGA : G ≤ A) (hB : IsPrueferDomain (integralClosure A K))
    (P : MaximalSpectrum (integralClosure A K))
    (hOV : O₀ ≤ (prueferMaximalValuation (integralClosure A K).toSubring hB P).toSubring)
    (r₀ : O₀) (hr₀ : Irreducible r₀)
    (hrV : (r₀ : K) ∈ (prueferMaximalValuation (integralClosure A K).toSubring hB P).nonunits)
    (x t : ℕ → G) (hx : ∀ n, x n ≠ 0)
    (hxJ : Subring.inclusion hGA (x 0) ∈ (⊥ : Ideal A).jacobson)
    (htJ : ∀ n, Subring.inclusion hGA (t n) ∈ (⊥ : Ideal A).jacobson)
    (hstep : ∀ n, x n = x (n + 1) * t n)
    (places : Set (MaximalSpectrum G))
    (hplaces : ∀ M ∈ places, A ≤ sourceMaximalStalk G M)
    (hunits : ∀ n M, M ∉ places → IsUnit (sourceMaximalMap G M (t n))) :
    ¬ Factorization.IsHereditarilyAtomic G := by
  let xA := Subring.inclusion hGA (x 0)
  have hxA : xA ≠ 0 := (map_ne_zero_iff _ (Subring.inclusion_injective hGA)).mpr (hx 0)
  obtain ⟨O, w, hDVR, halg, hO, hring, hcenter, ⟨C⟩⟩ :=
    exists_enlarged_integralCoefficientCorrection A O₀ hB P hOV r₀ hr₀ hrV xA hxA hxJ
  let : IsDiscreteValuationRing O := hDVR
  let : Algebra.IsAlgebraic O K := halg
  let B := (integralClosure A K).toSubring
  have hA : ∀ a : A, w (a : K) ≤ 1 := fun a => (hring a).mpr
    (LocalSubring.le_ofPrime B P.asIdeal ((integralClosure A K).algebraMap_mem a))
  obtain ⟨C'⟩ := C.exists_returnedPreparation p hA hO
  apply C'.not_hereditarilyAtomic_of_common_support hGA x t hx hxJ htJ hstep ?_
    places hplaces hunits
  intro n
  have ht0 : (t n : K) ≠ 0 := by
    intro hz
    have he := congrArg (fun z : G => (z : K)) (hstep n)
    exact Subtype.coe_ne_coe.mpr (hx n) (by simpa [hz] using he)
  apply (hcenter (t n) ht0).mpr
  apply (prueferMaximalValuation B hB P).mem_nonunits_iff.mpr
  let tB : B := algebraMap A (integralClosure A K) (Subring.inclusion hGA (t n))
  apply (prueferMaximalValuation_lt_one_iff B hB P tB).mpr
  apply (sInf_le ⟨bot_le, P.isMaximal⟩ : (⊥ : Ideal B).jacobson ≤ P.asIdeal)
  exact map_jacobson_le_of_integral (algebraMap A (integralClosure A K))
    Algebra.IsIntegral.isIntegral (Ideal.mem_map_of_mem _ (htJ n))

/-- Uniformizer certificates from the common-support chain and one branch datum.
The infinite common support is allowed. Its source intersection, dimension and
Jacobson conditions are constructed, followed by the complete coefficient and
conductor pipeline. -/
theorem ucall_not_hereditarilyAtomic
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (G O₀ : Subring K) [IsFractionRing G K]
    [IsDiscreteValuationRing O₀] [Algebra.IsAlgebraic O₀ K]
    (x t : ℕ → G) (hx : ∀ n, x n ≠ 0) (ht0 : ¬ IsUnit (t 0))
    (hstep : ∀ n, x n = x (n + 1) * t n)
    (hsupport : ∀ n (M : MaximalSpectrum G), t n ∈ M.asIdeal ↔ t 0 ∈ M.asIdeal)
    (hdim : ∀ M : MaximalSpectrum G, t 0 ∈ M.asIdeal →
      Ring.KrullDimLE 1 (sourceMaximalStalk G M))
    (hB : IsPrueferDomain (integralClosure (commonSupportIntersection G (t 0)) K))
    (P : MaximalSpectrum (integralClosure (commonSupportIntersection G (t 0)) K))
    (hOV : O₀ ≤ (prueferMaximalValuation
      (integralClosure (commonSupportIntersection G (t 0)) K).toSubring hB P).toSubring)
    (r₀ : O₀) (hr₀ : Irreducible r₀)
    (hrV : (r₀ : K) ∈ (prueferMaximalValuation
      (integralClosure (commonSupportIntersection G (t 0)) K).toSubring hB P).nonunits) :
    ¬ Factorization.IsHereditarilyAtomic G := by
  let A := commonSupportIntersection G (t 0)
  let : Ring.KrullDimLE 1 A := commonSupportIntersection_krullDimLE_one G (t 0) ht0 hdim
  have hGA : G ≤ A := le_commonSupportIntersection G (t 0)
  have hxJ : Subring.inclusion hGA (x 0) ∈ (⊥ : Ideal A).jacobson := by
    apply commonSupportIntersection_mem_jacobson_of_dvd G (t 0) ht0 (x 0)
    exact ⟨x 1, by rw [hstep 0]; ring⟩
  have htJ : ∀ n, Subring.inclusion hGA (t n) ∈ (⊥ : Ideal A).jacobson :=
    fun n => commonSupportIntersection_mem_jacobson_of_support G (t 0) ht0 (t n)
      (fun M hM => (hsupport n M).mpr hM)
  apply not_hereditarilyAtomic_of_pruefer_datum_common_support p A G O₀ hGA hB P hOV
    r₀ hr₀ hrV x t hx hxJ htJ hstep {M | t 0 ∈ M.asIdeal} ?_ ?_
  · intro M hM z hz
    exact (mem_commonSupportIntersection G (t 0) z).mp hz M hM
  · intro n M hM
    apply (isUnit_sourceMaximalMap_iff G M (t n)).mpr
    exact fun hn => hM ((hsupport n M).mp hn)

end HereditaryAtomicity.DVRBase

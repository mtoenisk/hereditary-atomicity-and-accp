import HereditaryAtomicity.DVRBase.ComponentArithmeticDimension
import HereditaryAtomicity.DVRBase.ArithmeticCoefficientBase
import HereditaryAtomicity.DVRBase.IntersectionLocalPicard

/-!
# Concrete arithmetic initial-segment and local-class clients

The actual image of k[X]_(X) at a source coordinate supplies the DVR used by
IS, EX and LOC. Transcendence degree one supplies its algebraicity and the
source dimension bound. The characteristic-p clients build all prime-field
scalar structures internally and retain the original source and maximal stalk.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped IntermediateField.algebraAdjoinAdjoin
open scoped Polynomial NNReal

/-- The literal arithmetic coordinate base contains the original field of constants. -/
theorem arithmeticCoefficientRing_algebraMap_mem
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    (π : K) (hπ : Transcendental k π) (c : k) :
    algebraMap k K c ∈ arithmeticCoefficientRing π hπ := by
  let := CharP.FunctionField.rationalAlgebra π hπ
  let := CharP.FunctionField.rationalAlgebra_scalarTower π hπ
  refine ⟨algebraMap k (RatFunc k) c, ?_, ?_⟩
  · apply (CharP.mem_arithmeticBase_iff k _).mpr
    refine ⟨Polynomial.C c, 1, by simp, ?_⟩
    simp
  · exact (IsScalarTower.algebraMap_apply k (RatFunc k) K c).symm

/-- Transcendence degree one gives algebraicity over the actual coefficient
DVR image, not just over an abstract coordinate field. -/
theorem arithmeticCoefficientRing_isAlgebraic_of_trdeg_one
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    (htr : Algebra.trdeg k K = 1) (π : K) (hπ : Transcendental k π) :
    Algebra.IsAlgebraic (arithmeticCoefficientRing π hπ) K := by
  let O := arithmeticCoefficientRing π hπ
  let A := Algebra.adjoin k {π}
  let F := IntermediateField.adjoin k {π}
  let OC : Subalgebra k K := { O with
    algebraMap_mem' := arithmeticCoefficientRing_algebraMap_mem π hπ }
  have hπO : π ∈ O := by
    rw [← arithmeticCoefficientUniformizer_coe π hπ]
    exact (arithmeticCoefficientUniformizer π hπ).property
  have hAO : A.toSubring ≤ O :=
    Algebra.adjoin_le (S := OC) (Set.singleton_subset_iff.mpr hπO)
  let : Algebra A O := (Subring.inclusion hAO).toAlgebra
  let : IsScalarTower A O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra.IsAlgebraic A F :=
    IntermediateField.algebraAdjoinAdjoin.instIsAlgebraicSubtypeMemSubalgebraAdjoinAdjoin k {π}
  let : Algebra.IsAlgebraic F K :=
    CharP.FunctionField.isAlgebraic_adjoin_of_trdeg_one k K htr π hπ
  let : Algebra.IsAlgebraic A K := Algebra.IsAlgebraic.trans A F K
  let : Algebra.IsAlgebraic A.toSubring K := ⟨fun x => by
    change IsAlgebraic A x
    exact Algebra.IsAlgebraic.isAlgebraic x⟩
  exact Algebra.IsAlgebraic.extendScalars (Subring.inclusion_injective hAO)


/-- The actual local arithmetic base at a nonzero nonunit source coordinate.
Its algebraicity and all stalk containments are proved from transcendence degree one. -/
theorem exists_arithmetic_source_base_of_trdeg_one
    (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]
    (D : Subring K) [IsFractionRing D K] [Algebra k D] [IsScalarTower k D K]
    (htr : Algebra.trdeg k K = 1) (πD : D) (hπ0 : πD ≠ 0) (hπnu : ¬ IsUnit πD) :
    ∃ (hπtr : Transcendental k (πD : K)) (O : Subring K) (πO : O),
      O = arithmeticCoefficientRing (πD : K) hπtr ∧
      IsDiscreteValuationRing O ∧ Algebra.IsAlgebraic O K ∧
      (πO : K) = (πD : K) ∧ Irreducible πO ∧
      ∀ Q : MaximalSpectrum D, πD ∈ Q.asIdeal → O ≤ sourceMaximalStalk D Q := by
  have hπtr := (dimensionLE_one_of_trdeg_one_nonunit k D K htr πD hπ0 hπnu).1
  let O := arithmeticCoefficientRing (πD : K) hπtr
  let πO : O := arithmeticCoefficientUniformizer (πD : K) hπtr
  refine ⟨hπtr, O, πO, rfl, arithmeticCoefficientRing_dvr _ _,
    arithmeticCoefficientRing_isAlgebraic_of_trdeg_one htr _ hπtr,
    arithmeticCoefficientUniformizer_coe _ _, arithmeticCoefficientUniformizer_irreducible _ _, ?_⟩
  intro Q hQ
  have hle := arithmeticCoefficientRing_le_ofPrime D πD hπtr Q.asIdeal hQ
  simpa only [ofPrime_eq_localization_ofField, sourceMaximalStalk] using hle

/-- The dimension-one hypothesis needed by component classes is a conclusion
of transcendence degree one and a specified nonzero maximal-ideal element. -/
theorem dimensionLE_one_of_trdeg_one_mem_maximal
    (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]
    (D : Subring K) [IsFractionRing D K] [Algebra k D] [IsScalarTower k D K]
    (htr : Algebra.trdeg k K = 1) (π : D) (hπ0 : π ≠ 0)
    (M : MaximalSpectrum D) (hπM : π ∈ M.asIdeal) : Ring.KrullDimLE 1 D := by
  apply (dimensionLE_one_of_trdeg_one_nonunit k D K htr π hπ0 ?_).2
  intro hu
  exact M.isMaximal.ne_top (M.asIdeal.eq_top_of_isUnit_mem hπM hu)

/-- Concrete LOC: the original transcendence-degree-one arithmetic data
construct the DVR and dimension inputs for actual maximal-stalk ACCP. -/
theorem arithmetic_maximal_stalk_wfDvdMonoid_of_local_component_bound
    (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]
    (D : Subring K) [IsFractionRing D K] [Algebra k D] [IsScalarTower k D K]
    (htr : Algebra.trdeg k K = 1) (π : D) (hπ0 : π ≠ 0)
    (M : MaximalSpectrum D) (hπM : π ∈ M.asIdeal) (h : ℕ) (hh : 0 < h) :
    letI := dimensionLE_one_of_trdeg_one_mem_maximal k D htr π hπ0 M hπM
    LocalComponentPowerBound D π M h → Factorization.IsHereditarilyAtomic D →
      WfDvdMonoid (Localization.AtPrime M.asIdeal) := by
  let := dimensionLE_one_of_trdeg_one_mem_maximal k D htr π hπ0 M hπM
  intro hbound hD
  have hπnu : ¬ IsUnit π := fun hu =>
    M.isMaximal.ne_top (M.asIdeal.eq_top_of_isUnit_mem hπM hu)
  obtain ⟨hπtr, O, πO, _, hOdvr, hOalg, hπeq, hπirr, hOA⟩ :=
    exists_arithmetic_source_base_of_trdeg_one k D htr π hπ0 hπnu
  let := hOdvr
  let := hOalg
  exact maximal_stalk_wfDvdMonoid_of_local_component_bound D O πO hπirr π hπeq.symm
    hOA M hπM h hh hbound hD

/-- Concrete EX: a recurrent source chain and a local component-class bound
contradict hereditary atomicity, with no separately supplied arithmetic base. -/
theorem arithmetic_not_hereditarilyAtomic_of_recurrent_chain_local_component_bound
    (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]
    (D : Subring K) [IsFractionRing D K] [Algebra k D] [IsScalarTower k D K]
    (htr : Algebra.trdeg k K = 1) (π : D) (hπ0 : π ≠ 0)
    (M : MaximalSpectrum D) (hπM : π ∈ M.asIdeal) (h : ℕ) (hh : 0 < h)
    (x t : ℕ → D) (hx : ∀ n, x n ≠ 0) (hxt : ∀ n, x n = x (n + 1) * t n)
    (hrecur : {n : ℕ | t n ∈ M.asIdeal}.Infinite) :
    letI := dimensionLE_one_of_trdeg_one_mem_maximal k D htr π hπ0 M hπM
    LocalComponentPowerBound D π M h → ¬ Factorization.IsHereditarilyAtomic D := by
  let := dimensionLE_one_of_trdeg_one_mem_maximal k D htr π hπ0 M hπM
  intro hbound hD
  exact not_wfDvdMonoid_stalk_of_recurrent_chain D M x t hx hxt hrecur
    (arithmetic_maximal_stalk_wfDvdMonoid_of_local_component_bound
      k D htr π hπ0 M hπM h hh hbound hD)


/-- Concrete EX exposes the actual original-source initial-segment chain,
including its normalized valuation and exact uniformizer-power top. -/
theorem arithmetic_exists_initialSegmentSourceChain_of_recurrent_chain
    (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]
    (D : Subring K) [IsFractionRing D K] [Algebra k D] [IsScalarTower k D K]
    (htr : Algebra.trdeg k K = 1) (π : D) (hπ0 : π ≠ 0)
    (M : MaximalSpectrum D) (hπM : π ∈ M.asIdeal) (h : ℕ) (hh : 0 < h)
    (x t : ℕ → D) (hx : ∀ n, x n ≠ 0) (hxt : ∀ n, x n = x (n + 1) * t n)
    (hrecur : {n : ℕ | t n ∈ M.asIdeal}.Infinite) :
    letI := dimensionLE_one_of_trdeg_one_mem_maximal k D htr π hπ0 M hπM
    LocalComponentPowerBound D π M h →
      ∃ w : Valuation K ℝ≥0, realValuationOrder w (π : K) = 1 ∧
        Nonempty (InitialSegmentSourceChain D {Q | π ∈ Q.asIdeal} M π w) := by
  let := dimensionLE_one_of_trdeg_one_mem_maximal k D htr π hπ0 M hπM
  intro hbound
  have hπnu : ¬ IsUnit π := fun hu =>
    M.isMaximal.ne_top (M.asIdeal.eq_top_of_isUnit_mem hπM hu)
  obtain ⟨hπtr, O, πO, _, hOdvr, hOalg, hπeq, hπirr, hOA⟩ :=
    exists_arithmetic_source_base_of_trdeg_one k D htr π hπ0 hπnu
  let := hOdvr
  let := hOalg
  obtain ⟨w, hw, _, hH⟩ := exists_initialSegmentSourceChain_of_not_wfDvdMonoid
    D O πO hπirr π hπeq.symm hOA M hπM h hh hbound
    (not_wfDvdMonoid_stalk_of_recurrent_chain D M x t hx hxt hrecur)
  exact ⟨w, by simpa only [hπeq] using hw, by simpa only [hπeq] using hH⟩

/-- Concrete arithmetic IS at the supplied dominating valuation ring. The
actual coefficient DVR and every selected-stalk containment are constructed
from the source coordinate and transcendence-degree-one fraction field. -/
theorem arithmetic_initial_segment_not_hereditarilyAtomic
    (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]
    (D : Subring K) [IsFractionRing D K] [Algebra k D] [IsScalarTower k D K]
    (htr : Algebra.trdeg k K = 1) (π : D) (hπ0 : π ≠ 0)
    (places : Set (MaximalSpectrum D))
    (hplaces : ∀ Q ∈ places, π ∈ Q.asIdeal)
    (M : MaximalSpectrum D) (hM : M ∈ places)
    (κ : ℕ) (hκ : 0 < κ) (c t : ℕ → D) (hc0 : ∀ n, c n ≠ 0)
    (htop : c 0 = π ^ κ) (hstep : ∀ n, c n = c (n + 1) * t n)
    (hsupport : ∀ n (Q : MaximalSpectrum D), t n ∈ Q.asIdeal → Q ∈ places)
    (hinitial : ∀ Q ∈ places,
      ∀ n, c n ∈ Q.asIdeal → ∀ i < n, t i ∈ Q.asIdeal)
    (hcM : ∀ n, c n ∈ M.asIdeal)
    (V : ValuationSubring K) (hMV : sourceMaximalStalk D M ≤ V.toSubring)
    (hcenter : ∀ d : D, d ∈ M.asIdeal → (d : K) ∈ V.nonunits)
    (hcV : ∀ n, (c n : K) / (π : K) ∈ V) :
    ¬ Factorization.IsHereditarilyAtomic D := by
  have hπM : π ∈ M.asIdeal := hplaces M hM
  have hπnu : ¬ IsUnit π := fun hu =>
    M.isMaximal.ne_top (M.asIdeal.eq_top_of_isUnit_mem hπM hu)
  obtain ⟨hπtr, O, πO, _, hOdvr, hOalg, hπeq, hπirr, hOA⟩ :=
    exists_arithmetic_source_base_of_trdeg_one k D htr π hπ0 hπnu
  let := hOdvr
  let := hOalg
  apply initial_segment_not_hereditarilyAtomic_at_valuationSubring D O
    places (fun Q hQ => hOA Q (hplaces Q hQ)) M hM πO hπirr
    (by rw [hπeq]; exact π.property) κ hκ c t hc0 ?_ hstep hsupport hinitial hcM
    V hMV hcenter ?_
  · rw [hπeq]
    exact congrArg D.subtype htop
  · simpa only [hπeq] using hcV


section PrimeField
variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p]

local instance primeFieldCoordinateAlgebra : Algebra (ZMod p) K := ZMod.algebra K p

variable (D : Subring K) [IsFractionRing D K]

local instance primeFieldSourceChar : CharP D p := D.subtype.charP D.subtype_injective p
local instance primeFieldSourceAlgebra : Algebra (ZMod p) D := ZMod.algebra D p
local instance primeFieldSourceSMul : SMul (ZMod p) D :=
  (primeFieldSourceAlgebra p D).toSMul
local instance primeFieldSourceTower : IsScalarTower (ZMod p) D K :=
  IsScalarTower.of_algebraMap_eq fun a =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod p) K)
      ((algebraMap D K).comp (algebraMap (ZMod p) D))) a

/-- Local chain extraction in characteristic p with the literal arithmetic coordinate
base and dimension constructed from the original transcendence-degree-one input. -/
theorem primeField_maximal_stalk_wfDvdMonoid_of_local_component_bound
    (htr : Algebra.trdeg (ZMod p) K = 1) (π : D) (hπ0 : π ≠ 0)
    (M : MaximalSpectrum D) (hπM : π ∈ M.asIdeal) (h : ℕ) (hh : 0 < h) :
    letI := dimensionLE_one_of_trdeg_one_mem_maximal (ZMod p) D htr π hπ0 M hπM
    LocalComponentPowerBound D π M h → Factorization.IsHereditarilyAtomic D →
      WfDvdMonoid (Localization.AtPrime M.asIdeal) :=
  arithmetic_maximal_stalk_wfDvdMonoid_of_local_component_bound
    (ZMod p) D htr π hπ0 M hπM h hh

/-- The component-exponent bound in characteristic p, with no supplied DVR, algebraicity or
source-dimension premise. -/
theorem primeField_not_hereditarilyAtomic_of_recurrent_chain_local_component_bound
    (htr : Algebra.trdeg (ZMod p) K = 1) (π : D) (hπ0 : π ≠ 0)
    (M : MaximalSpectrum D) (hπM : π ∈ M.asIdeal) (h : ℕ) (hh : 0 < h)
    (x t : ℕ → D) (hx : ∀ n, x n ≠ 0) (hxt : ∀ n, x n = x (n + 1) * t n)
    (hrecur : {n : ℕ | t n ∈ M.asIdeal}.Infinite) :
    letI := dimensionLE_one_of_trdeg_one_mem_maximal (ZMod p) D htr π hπ0 M hπM
    LocalComponentPowerBound D π M h → ¬ Factorization.IsHereditarilyAtomic D :=
  arithmetic_not_hereditarilyAtomic_of_recurrent_chain_local_component_bound
    (ZMod p) D htr π hπ0 M hπM h hh x t hx hxt hrecur

/-- The characteristic-p EX factory retains the actual returned source chain. -/
theorem primeField_exists_initialSegmentSourceChain_of_recurrent_chain
    (htr : Algebra.trdeg (ZMod p) K = 1) (π : D) (hπ0 : π ≠ 0)
    (M : MaximalSpectrum D) (hπM : π ∈ M.asIdeal) (h : ℕ) (hh : 0 < h)
    (x t : ℕ → D) (hx : ∀ n, x n ≠ 0) (hxt : ∀ n, x n = x (n + 1) * t n)
    (hrecur : {n : ℕ | t n ∈ M.asIdeal}.Infinite) :
    letI := dimensionLE_one_of_trdeg_one_mem_maximal (ZMod p) D htr π hπ0 M hπM
    LocalComponentPowerBound D π M h →
      ∃ w : Valuation K ℝ≥0, realValuationOrder w (π : K) = 1 ∧
        Nonempty (InitialSegmentSourceChain D {Q | π ∈ Q.asIdeal} M π w) :=
  arithmetic_exists_initialSegmentSourceChain_of_recurrent_chain
    (ZMod p) D htr π hπ0 M hπM h hh x t hx hxt hrecur

/-- The initial-segment construction in characteristic p at the prescribed dominating valuation
ring, with the actual F_p[π]_(π) base built inside every selected stalk. -/
theorem primeField_initial_segment_not_hereditarilyAtomic
    (htr : Algebra.trdeg (ZMod p) K = 1) (π : D) (hπ0 : π ≠ 0)
    (places : Set (MaximalSpectrum D))
    (hplaces : ∀ Q ∈ places, π ∈ Q.asIdeal)
    (M : MaximalSpectrum D) (hM : M ∈ places)
    (κ : ℕ) (hκ : 0 < κ) (c t : ℕ → D) (hc0 : ∀ n, c n ≠ 0)
    (htop : c 0 = π ^ κ) (hstep : ∀ n, c n = c (n + 1) * t n)
    (hsupport : ∀ n (Q : MaximalSpectrum D), t n ∈ Q.asIdeal → Q ∈ places)
    (hinitial : ∀ Q ∈ places,
      ∀ n, c n ∈ Q.asIdeal → ∀ i < n, t i ∈ Q.asIdeal)
    (hcM : ∀ n, c n ∈ M.asIdeal)
    (V : ValuationSubring K) (hMV : sourceMaximalStalk D M ≤ V.toSubring)
    (hcenter : ∀ d : D, d ∈ M.asIdeal → (d : K) ∈ V.nonunits)
    (hcV : ∀ n, (c n : K) / (π : K) ∈ V) :
    ¬ Factorization.IsHereditarilyAtomic D :=
  arithmetic_initial_segment_not_hereditarilyAtomic (ZMod p) D htr π hπ0 places hplaces M hM
    κ hκ c t hc0 htop hstep hsupport hinitial hcM V hMV hcenter hcV

end PrimeField
end HereditaryAtomicity.DVRBase

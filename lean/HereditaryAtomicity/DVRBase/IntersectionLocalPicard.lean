import HereditaryAtomicity.DVRBase.SourceSupportNeighborhood
import HereditaryAtomicity.DVRBase.ComponentClasses

/-!
# Local component-class bounds and source chains

The bound is stated in the genuine class group of invertible fractional
ideals. It is used only on components of actual nonzero principal ideals in
clopen neighborhoods of the chosen maximal ideal.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped BigOperators NNReal nonZeroDivisors
variable {K : Type*} [Field K]

/-- The local class bound for local chain extraction, multiplicatively written. -/
def LocalComponentPowerBound (D : Subring K) [Ring.KrullDimLE 1 D]
    (π : D) (M : MaximalSpectrum D) (h : ℕ) : Prop :=
  ∀ (U : Set (MaximalSpectrum D)) (hU : IsClopenInFiber π U), M ∈ U →
    ∀ d : D⁰, componentClassHom hU d ^ h = 1

/-- Transport the component generator into the actual embedded maximal stalks. -/
theorem exists_component_generator_pow_sourceStalk
    (D : Subring K) [IsFractionRing D K] [Ring.KrullDimLE 1 D]
    {π : D} {U : Set (MaximalSpectrum D)} (hU : IsClopenInFiber π U)
    (d : D) (hd : d ≠ 0) (h : ℕ) (hh : 0 < h)
    (hclass : componentClassHom hU ⟨d, mem_nonZeroDivisors_of_ne_zero hd⟩ ^ h = 1) :
    ∃ c : D, c ≠ 0 ∧
      (∀ Q : MaximalSpectrum D, Q ∈ U →
        Associated (sourceMaximalMap D Q c) (sourceMaximalMap D Q d ^ h)) ∧
      (∀ Q : MaximalSpectrum D, c ∈ Q.asIdeal ↔ Q ∈ U ∧ d ∈ Q.asIdeal) := by
  obtain ⟨c, hc, hassoc, hsupp⟩ := exists_component_generator_pow_support hU d hd h hh hclass
  refine ⟨c, hc, ?_, hsupp⟩
  intro Q hQ
  let S := Localization.subalgebra.ofField K Q.asIdeal.primeCompl
    Q.asIdeal.primeCompl_le_nonZeroDivisors
  let : Algebra D (sourceMaximalStalk D Q) := inferInstanceAs (Algebra D S)
  let : IsLocalization.AtPrime (sourceMaximalStalk D Q) Q.asIdeal :=
    inferInstanceAs (IsLocalization.AtPrime S Q.asIdeal)
  let e := IsLocalization.algEquiv Q.asIdeal.primeCompl
    (Localization.AtPrime Q.asIdeal) (sourceMaximalStalk D Q)
  have he := (hassoc Q hQ).map e
  have hmap (z : D) : algebraMap D (sourceMaximalStalk D Q) z = sourceMaximalMap D Q z := by
    apply Subtype.ext
    rfl
  simpa only [map_pow, e.commutes, hmap] using he

/-- A source numerator is associated in a stalk to its represented fraction
when the denominator avoids that stalk's center. -/
theorem associated_source_numerator_of_fraction
    (D : Subring K) [IsFractionRing D K] (Q : MaximalSpectrum D)
    (d s : D) (hs : s ∉ Q.asIdeal) (x : sourceMaximalStalk D Q)
    (hx : (x : K) = (d : K) / (s : K)) :
    Associated (sourceMaximalMap D Q d) x := by
  have hsu := (isUnit_sourceMaximalMap_iff D Q s).mpr hs
  have hs0 : (s : K) ≠ 0 := by
    intro hz
    have he : s = 0 := Subtype.ext hz
    exact hs (he ▸ Q.asIdeal.zero_mem)
  have heq : sourceMaximalMap D Q d = x * sourceMaximalMap D Q s := by
    apply Subtype.ext
    change (d : K) = (x : K) * (s : K)
    rw [hx, div_mul_cancel₀ _ hs0]
  rw [heq]
  exact associated_mul_unit_left _ _ hsu


/-- Actual original-source data satisfying the initial-segment criterion. -/
structure InitialSegmentSourceChain (D : Subring K) (places : Set (MaximalSpectrum D))
    (M : MaximalSpectrum D) (π : K) (w : Valuation K ℝ≥0) where
  exponent : ℕ
  exponent_pos : 0 < exponent
  endpoint : ℕ → D
  ratio : ℕ → D
  endpoint_ne_zero : ∀ n, endpoint n ≠ 0
  top : (endpoint 0 : K) = π ^ exponent
  step : ∀ n, endpoint n = endpoint (n + 1) * ratio n
  ratio_support : ∀ n (Q : MaximalSpectrum D), ratio n ∈ Q.asIdeal → Q ∈ places
  initial_segment : ∀ Q ∈ places, ∀ n, endpoint n ∈ Q.asIdeal →
    ∀ i < n, ratio i ∈ Q.asIdeal
  endpoint_mem_chosen : ∀ n, endpoint n ∈ M.asIdeal
  ratio_order_pos : ∀ n, 0 < realValuationOrder w (ratio n : K)
  endpoint_order_ge_one : ∀ n, 1 ≤ realValuationOrder w (endpoint n : K)

/-- The actual chain object has the proved IS conclusion. -/
theorem InitialSegmentSourceChain.not_hereditarilyAtomic
    (D O : Subring K) [IsFractionRing D K] [IsDiscreteValuationRing O]
    [Algebra.IsAlgebraic O K] (places : Set (MaximalSpectrum D))
    (hOA : ∀ Q ∈ places, O ≤ sourceMaximalStalk D Q)
    (M : MaximalSpectrum D) (hM : M ∈ places) (π : O) (hπ : Irreducible π)
    (w : Valuation K ℝ≥0) (hO : ∀ a : O, w (a : K) ≤ 1)
    (hnorm : realValuationOrder w (π : K) = 1)
    (H : InitialSegmentSourceChain D places M π w) :
    ¬ Factorization.IsHereditarilyAtomic D :=
  initial_segment_not_hereditarilyAtomic D O places hOA M hM π hπ H.exponent
    H.exponent_pos H.endpoint H.ratio H.endpoint_ne_zero H.top H.step H.ratio_support
    H.initial_segment H.endpoint_mem_chosen w hO hnorm H.ratio_order_pos H.endpoint_order_ge_one

/-- Local component-class bounds return a prescribed scaled local chain to
an actual initial-segment source chain. All neighborhoods and component
principal generators are constructed inside the proof. -/
theorem exists_initialSegmentSourceChain_of_local_component_bound
    (D O : Subring K) [IsFractionRing D K] [Ring.KrullDimLE 1 D]
    (M : MaximalSpectrum D) (π : O) (πD : D) (hπD : (πD : K) = (π : K))
    (hπ0 : π ≠ 0) (hπM : πD ∈ M.asIdeal) (hOR : O ≤ sourceMaximalStalk D M)
    (h : ℕ) (hh : 0 < h) (hbound : LocalComponentPowerBound D πD M h)
    (t : ℕ → sourceMaximalStalk D M)
    (C : UniformizerChainData (Subring.inclusion hOR π) t)
    (w : Valuation K ℝ≥0) (hw : ∀ x : sourceMaximalStalk D M, w (x : K) ≤ 1)
    (hcenter : ∀ x : sourceMaximalStalk D M, x ≠ 0 →
      (0 < realValuationOrder w (x : K) ↔ ¬ IsUnit x))
    (htpos : ∀ n, 0 < realValuationOrder w (t n : K))
    (hcval : ∀ n, 1 ≤ realValuationOrder w (C.endpoint n : K)) :
    Nonempty (InitialSegmentSourceChain D {Q | πD ∈ Q.asIdeal} M π w) := by
  have hcnu (n : ℕ) : ¬ IsUnit (C.endpoint n) :=
    not_isUnit_of_mapped_order_pos (sourceMaximalStalk D M).subtype w hw
      (zero_lt_one.trans_le (hcval n))
  have htnu (n : ℕ) : ¬ IsUnit (t n) :=
    not_isUnit_of_mapped_order_pos (sourceMaximalStalk D M).subtype w hw (htpos n)
  choose d s hd0 hdM hsM hxrepr using fun n =>
    exists_fraction_of_nonunit_sourceStalk D M (C.endpoint (n + 1))
      (C.endpoint_ne_zero _) (hcnu _)
  choose a b ha0 haM hbM htrepr using fun n =>
    exists_fraction_of_nonunit_sourceStalk D M (t n) (C.ratio_ne_zero _) (htnu _)
  have hπD0 : πD ≠ 0 := by
    intro he
    apply hπ0
    apply Subtype.ext
    exact hπD.symm.trans (congrArg D.subtype he)
  let U := localChainNeighborhoods πD d s a b
  have hUc (n : ℕ) : IsClopenInFiber πD (U n) :=
    localChainNeighborhoods_clopen πD hπD0 d s a b n
  have hUM (n : ℕ) : M ∈ U n :=
    mem_localChainNeighborhoods πD d s a b M hπM hdM haM hsM hbM n
  have hUn (n : ℕ) : U (n + 1) ⊆ U n := localChainNeighborhoods_succ_subset _ _ _ _ _ n
  choose cpos hcpos0 hcassoc hcsupport using fun n =>
    exists_component_generator_pow_sourceStalk D (hUc (n + 1)) (d n) (hd0 n) h hh
      (hbound _ (hUc (n + 1)) (hUM _) ⟨d n, mem_nonZeroDivisors_of_ne_zero (hd0 n)⟩)
  let c : ℕ → D := fun n => match n with
    | 0 => πD ^ (C.exponent * h)
    | n + 1 => cpos n
  have hc0 (n : ℕ) : c n ≠ 0 := by
    cases n with
    | zero => exact pow_ne_zero _ hπD0
    | succ n => exact hcpos0 n
  have hcs (n : ℕ) (Q : MaximalSpectrum D) : c n ∈ Q.asIdeal ↔ Q ∈ U n := by
    cases n with
    | zero =>
      exact (inferInstance : Q.asIdeal.IsPrime).pow_mem_iff_mem _ (Nat.mul_pos C.exponent_pos hh)
    | succ n =>
      change cpos n ∈ Q.asIdeal ↔ Q ∈ U (n + 1)
      rw [hcsupport n Q]
      exact ⟨And.left, fun hQ => ⟨hQ, hQ.1.1.1.2⟩⟩
  have hcompare (n : ℕ) (Q : MaximalSpectrum D) (hQ : Q ∈ U n) :
      ∃ xQ : sourceMaximalStalk D Q, (xQ : K) = (C.endpoint n : K) ∧
        Associated (sourceMaximalMap D Q (c n)) (xQ ^ h) := by
    cases n with
    | zero =>
      let xQ := sourceMaximalMap D Q (πD ^ C.exponent)
      refine ⟨xQ, ?_, ?_⟩
      · change (πD : K) ^ C.exponent = (C.endpoint 0 : K)
        rw [C.top]
        change (πD : K) ^ C.exponent = (π : K) ^ C.exponent
        rw [hπD]
      · have heq : sourceMaximalMap D Q (c 0) = xQ ^ h := by
          change sourceMaximalMap D Q (πD ^ (C.exponent * h)) =
            sourceMaximalMap D Q (πD ^ C.exponent) ^ h
          rw [← map_pow, pow_mul]
        rw [heq]
    | succ n =>
      obtain ⟨xQ, hxQ, _⟩ := source_fraction_nonunit_at_support D Q (d n) (s n)
        hQ.1.1.1.2 hQ.1.2
      refine ⟨xQ, hxQ.trans (hxrepr n).symm, ?_⟩
      exact (hcassoc n Q hQ).trans
        (associated_source_numerator_of_fraction D Q (d n) (s n) hQ.1.2 xQ hxQ).pow_pow
  have hrlocal (n : ℕ) (Q : MaximalSpectrum D) (hQ : Q ∈ U (n + 1)) :
      ∃ rQ : sourceMaximalStalk D Q, (rQ : K) = (t n : K) ∧ ¬ IsUnit rQ := by
    obtain ⟨rQ, hrQ, hru⟩ := source_fraction_nonunit_at_support D Q (a n) (b n)
      hQ.1.1.2 hQ.2
    exact ⟨rQ, hrQ.trans (htrepr n).symm, hru⟩
  obtain ⟨r, hrquot, hrstep, hrsupport⟩ := exists_source_chain_of_supported_local_powers
    D h hh U hUn c hc0 hcs (fun n => (C.endpoint n : K)) (fun n => (t n : K))
    (fun n => congrArg (sourceMaximalStalk D M).subtype (C.step n)) hcompare hrlocal
  have hcorder (n : ℕ) : realValuationOrder w (c n : K) =
      (h : ℝ) * realValuationOrder w (C.endpoint n : K) := by
    obtain ⟨xQ, hxQ, has⟩ := hcompare n M (hUM n)
    obtain ⟨u, hu⟩ := has.symm
    have hxQ0 : (xQ : K) ≠ 0 := hxQ ▸ Subtype.coe_ne_coe.mpr (C.endpoint_ne_zero n)
    have hu0 : ((u : sourceMaximalStalk D M) : K) ≠ 0 := Subtype.coe_ne_coe.mpr u.ne_zero
    have heq := congrArg (sourceMaximalStalk D M).subtype hu
    change (xQ : K) ^ h * ((u : sourceMaximalStalk D M) : K) = (c n : K) at heq
    rw [← heq, realValuationOrder_mul w (pow_ne_zero _ hxQ0) hu0,
      coefficient_unit_order _ w hw u, realValuationOrder_pow, add_zero, hxQ]
  refine ⟨{
    exponent := C.exponent * h
    exponent_pos := Nat.mul_pos C.exponent_pos hh
    endpoint := c
    ratio := r
    endpoint_ne_zero := hc0
    top := by change (πD : K) ^ _ = _; rw [hπD]
    step := hrstep
    ratio_support := ?_
    initial_segment := ?_
    endpoint_mem_chosen := fun n => (hcs n M).mpr (hUM n)
    ratio_order_pos := ?_
    endpoint_order_ge_one := ?_ }⟩
  · intro n Q hn
    exact (hUc n).1 ((hrsupport n Q).mp hn)
  · intro Q _ n hn i hi
    exact (hrsupport i Q).mpr
      (localChainNeighborhoods_antitone πD d s a b (Nat.le_of_lt hi) ((hcs n Q).mp hn))
  · intro n
    have hr0 : r n ≠ 0 := by
      intro hz
      exact hc0 n (by rw [hrstep n, hz, mul_zero])
    apply (hcenter (sourceMaximalMap D M (r n))
      ((map_ne_zero_iff _ (Subring.inclusion_injective (le_sourceMaximalStalk D M))).mpr hr0)).mpr
    intro hu
    exact ((isUnit_sourceMaximalMap_iff D M _).mp hu) ((hrsupport n M).mpr (hUM n))
  · intro n
    rw [hcorder]
    have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
    nlinarith [hcval n]


/-- Chain extraction from failure of ACCP in the actual maximal
localization. The coefficient DVR and local class bound are the only arithmetic
inputs; no chain, support pattern or principal generator is assumed. -/
theorem exists_initialSegmentSourceChain_of_not_wfDvdMonoid
    (D O : Subring K) [IsFractionRing D K] [Ring.KrullDimLE 1 D]
    [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    (π : O) (hπ : Irreducible π) (πD : D) (hπD : (πD : K) = (π : K))
    (hOA : ∀ Q : MaximalSpectrum D, πD ∈ Q.asIdeal → O ≤ sourceMaximalStalk D Q)
    (M : MaximalSpectrum D) (hπM : πD ∈ M.asIdeal)
    (h : ℕ) (hh : 0 < h) (hbound : LocalComponentPowerBound D πD M h)
    (hfail : ¬ WfDvdMonoid (Localization.AtPrime M.asIdeal)) :
    ∃ w : Valuation K ℝ≥0, realValuationOrder w (π : K) = 1 ∧
      (∀ a : O, w (a : K) ≤ 1) ∧
      Nonempty (InitialSegmentSourceChain D {Q | πD ∈ Q.asIdeal} M π w) := by
  let R := sourceMaximalStalk D M
  let S := Localization.subalgebra.ofField K M.asIdeal.primeCompl
    M.asIdeal.primeCompl_le_nonZeroDivisors
  let : Algebra D R := inferInstanceAs (Algebra D S)
  let : IsLocalization.AtPrime R M.asIdeal := inferInstanceAs (IsLocalization.AtPrime S M.asIdeal)
  let : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R M.asIdeal
  let : IsFractionRing R K := inferInstanceAs (IsFractionRing S K)
  let e := IsLocalization.algEquiv M.asIdeal.primeCompl (Localization.AtPrime M.asIdeal) R
  have hfailR : ¬ WfDvdMonoid R := fun hw =>
    hfail (Factorization.wfDvdMonoid_of_ringEquiv e.toRingEquiv hw)
  obtain ⟨t, _, C, w, hnorm, hw, hcenter, htpos, hcval⟩ :=
    exists_valued_uniformizerChainData_of_not_wfDvdMonoid O R (hOA M hπM) π hπ hfailR
  refine ⟨w, hnorm, (fun a => hw (Subring.inclusion (hOA M hπM) a)), ?_⟩
  exact exists_initialSegmentSourceChain_of_local_component_bound D O M π πD hπD hπ.ne_zero
    hπM (hOA M hπM) h hh hbound t C w hw
    (fun x hx => (hcenter x hx).trans (IsLocalRing.mem_maximalIdeal x)) htpos hcval

/-- The LOC obstruction lives in a unital subring of the original source. -/
theorem not_hereditarilyAtomic_of_not_wfDvdMonoid_local_component_bound
    (D O : Subring K) [IsFractionRing D K] [Ring.KrullDimLE 1 D]
    [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    (π : O) (hπ : Irreducible π) (πD : D) (hπD : (πD : K) = (π : K))
    (hOA : ∀ Q : MaximalSpectrum D, πD ∈ Q.asIdeal → O ≤ sourceMaximalStalk D Q)
    (M : MaximalSpectrum D) (hπM : πD ∈ M.asIdeal)
    (h : ℕ) (hh : 0 < h) (hbound : LocalComponentPowerBound D πD M h)
    (hfail : ¬ WfDvdMonoid (Localization.AtPrime M.asIdeal)) :
    ¬ Factorization.IsHereditarilyAtomic D := by
  obtain ⟨w, hnorm, hO, ⟨H⟩⟩ := exists_initialSegmentSourceChain_of_not_wfDvdMonoid D O
    π hπ πD hπD hOA M hπM h hh hbound hfail
  exact H.not_hereditarilyAtomic D O _ hOA M hπM π hπ w hO hnorm

/-- Local bounded component classes force ACCP at the chosen actual maximal
stalk of a hereditarily atomic source. The source need not be semilocal. -/
theorem maximal_stalk_wfDvdMonoid_of_local_component_bound
    (D O : Subring K) [IsFractionRing D K] [Ring.KrullDimLE 1 D]
    [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    (π : O) (hπ : Irreducible π) (πD : D) (hπD : (πD : K) = (π : K))
    (hOA : ∀ Q : MaximalSpectrum D, πD ∈ Q.asIdeal → O ≤ sourceMaximalStalk D Q)
    (M : MaximalSpectrum D) (hπM : πD ∈ M.asIdeal)
    (h : ℕ) (hh : 0 < h) (hbound : LocalComponentPowerBound D πD M h)
    (hD : Factorization.IsHereditarilyAtomic D) :
    WfDvdMonoid (Localization.AtPrime M.asIdeal) := by
  by_contra hfail
  exact not_hereditarilyAtomic_of_not_wfDvdMonoid_local_component_bound D O π hπ πD hπD
    hOA M hπM h hh hbound hfail hD

/-- A recurrent maximal center forces failure of ACCP in its actual stalk. -/
theorem not_wfDvdMonoid_stalk_of_recurrent_chain
    (D : Subring K) [IsFractionRing D K] (M : MaximalSpectrum D)
    (x t : ℕ → D) (hx : ∀ n, x n ≠ 0) (hxt : ∀ n, x n = x (n + 1) * t n)
    (hrecur : {n : ℕ | t n ∈ M.asIdeal}.Infinite) :
    ¬ WfDvdMonoid (Localization.AtPrime M.asIdeal) := by
  intro hw
  let f := algebraMap D (Localization.AtPrime M.asIdeal)
  have hfi : Function.Injective f := IsLocalization.injective (Localization.AtPrime M.asIdeal)
    M.asIdeal.primeCompl_le_nonZeroDivisors
  obtain ⟨N, hN⟩ := Factorization.eventually_isUnit_ratios_of_wfDvdMonoid hw
    (fun n => f (x n)) (fun n => f (t n))
    (fun n => (map_ne_zero_iff _ hfi).mpr (hx n))
    (fun n => by simpa only [map_mul] using congrArg f (hxt n))
  obtain ⟨n, hn, hNn⟩ := hrecur.exists_gt N
  exact ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime M.asIdeal)
    M.asIdeal (t n)).mp (hN n hNn.le)) hn

/-- The component-exponent bound follows from actual recurrence and the local component-class
bound. It constructs the source initial-segment chain through the LOC extraction. -/
theorem not_hereditarilyAtomic_of_recurrent_chain_local_component_bound
    (D O : Subring K) [IsFractionRing D K] [Ring.KrullDimLE 1 D]
    [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    (π : O) (hπ : Irreducible π) (πD : D) (hπD : (πD : K) = (π : K))
    (hOA : ∀ Q : MaximalSpectrum D, πD ∈ Q.asIdeal → O ≤ sourceMaximalStalk D Q)
    (M : MaximalSpectrum D) (hπM : πD ∈ M.asIdeal)
    (h : ℕ) (hh : 0 < h) (hbound : LocalComponentPowerBound D πD M h)
    (x t : ℕ → D) (hx : ∀ n, x n ≠ 0) (hxt : ∀ n, x n = x (n + 1) * t n)
    (hrecur : {n : ℕ | t n ∈ M.asIdeal}.Infinite) :
    ¬ Factorization.IsHereditarilyAtomic D :=
  not_hereditarilyAtomic_of_not_wfDvdMonoid_local_component_bound D O π hπ πD hπD hOA
    M hπM h hh hbound (not_wfDvdMonoid_stalk_of_recurrent_chain D M x t hx hxt hrecur)

/-- A bound on the genuine subgroup generated by comaximal-factor classes
supplies every local component bound, hence actual maximal-stalk ACCP. -/
theorem maximal_stalk_wfDvdMonoid_of_comaximalFactorClassGroup_bound
    (D O : Subring K) [IsFractionRing D K] [Ring.KrullDimLE 1 D]
    [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    (π : O) (hπ : Irreducible π) (πD : D) (hπD : (πD : K) = (π : K))
    (hOA : ∀ Q : MaximalSpectrum D, πD ∈ Q.asIdeal → O ≤ sourceMaximalStalk D Q)
    (M : MaximalSpectrum D) (hπM : πD ∈ M.asIdeal) (h : ℕ) (hh : 0 < h)
    (hbound : ∀ a ∈ comaximalFactorClassGroup (R := D), a ^ h = 1)
    (hD : Factorization.IsHereditarilyAtomic D) :
    WfDvdMonoid (Localization.AtPrime M.asIdeal) :=
  maximal_stalk_wfDvdMonoid_of_local_component_bound D O π hπ πD hπD hOA M hπM h hh
    (fun _ hU _ d => componentClassHom_pow_eq_one_of_subgroup_bound h hbound hU d) hD

end HereditaryAtomicity.DVRBase

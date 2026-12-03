import HereditaryAtomicity.DVRBase.ComponentClasses
import HereditaryAtomicity.DVRBase.CommonSupportClients
import HereditaryAtomicity.DVRBase.SourceRecurrenceBlocking

/-!
# Source chains from constant genuine component classes

Positive powers of actual component classes that remain constant along a chain
produce a literal source chain with exactly the selected ratio supports. The
common-support model supplies the resulting hereditary atomicity obstruction.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped nonZeroDivisors BigOperators
variable {R : Type*} [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R]

/-- A fixed component-class power along a chain gives a literal source chain
whose ratios generate those component powers. -/
theorem exists_principalized_chain_of_component_class_constant
    {π : R} {U : Set (MaximalSpectrum R)} (hU : IsClopenInFiber π U)
    (x t : ℕ → R) (hx : ∀ n, x n ≠ 0) (hxt : ∀ n, x n = x (n + 1) * t n)
    (h : ℕ)
    (hclass : ∀ n, componentClassHom hU ⟨x n, mem_nonZeroDivisors_of_ne_zero (hx n)⟩ ^ h =
      componentClassHom hU ⟨x 0, mem_nonZeroDivisors_of_ne_zero (hx 0)⟩ ^ h) :
    ∃ (c a : ℕ → R), (∀ n, c n ≠ 0) ∧ Associated (c 0) (x 0 ^ h) ∧
      (∀ n, c n = c (n + 1) * a n) ∧
      ∀ n (ht : t n ≠ 0), Ideal.span {a n} = componentIdeal hU (t n) ht ^ h := by
  have ht (n : ℕ) : t n ≠ 0 := fun hz => hx n (by rw [hxt n, hz, mul_zero])
  let I (n : ℕ) := componentIdeal hU (x n) (hx n)
  obtain ⟨J, hIJ, hcop⟩ := (componentIdeal_spec hU (x 0) (hx 0)).comaximal
  have hJ : IsUnit (J : FractionalIdeal R⁰ (FractionRing R)) :=
    (show IsComaximalFactor (x 0) J from ⟨I 0, by simpa [I, mul_comm] using hIJ,
      by simpa only [sup_comm] using hcop⟩).isUnit (hx 0)
  let H (n : ℕ) := I n ^ h * J ^ h
  let V (n : ℕ) : (FractionalIdeal R⁰ (FractionRing R))ˣ :=
    componentUnit hU (x n) (hx n) ^ h * hJ.unit ^ h
  have hV (n : ℕ) : (V n : FractionalIdeal R⁰ (FractionRing R)) = H n := by
    simp only [V, H, I, Units.val_mul, Units.val_pow_eq_pow_val, componentUnit_coe,
      IsUnit.unit_spec, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow]
  have hH0 : H 0 = Ideal.span {x 0 ^ h} := by
    dsimp [H, I]
    rw [← mul_pow, hIJ, Ideal.span_singleton_pow]
  have hV0 : ClassGroup.mk (FractionRing R) (V 0) = 1 :=
    (ClassGroup.mk_eq_one_of_coe_ideal (hV 0)).mpr ⟨x 0 ^ h, pow_ne_zero h (hx 0), hH0⟩
  have hVclass (n : ℕ) : ClassGroup.mk (FractionRing R) (V n) = 1 := by
    have hc := hclass n
    change ClassGroup.mk (FractionRing R) (componentUnit hU (x n) (hx n)) ^ h =
      ClassGroup.mk (FractionRing R) (componentUnit hU (x 0) (hx 0)) ^ h at hc
    calc
      _ = ClassGroup.mk (FractionRing R) (V 0) := by
        simp only [V, map_mul, map_pow, hc]
      _ = 1 := hV0
  choose c hc0 hc using fun n => (ClassGroup.mk_eq_one_of_coe_ideal (hV n)).mp (hVclass n)
  have hIstep (n : ℕ) : I n = I (n + 1) * componentIdeal hU (t n) (ht n) := by
    dsimp [I]
    simp only [hxt n]
    exact componentIdeal_mul hU _ _ (hx (n + 1)) (ht n)
  have hHstep (n : ℕ) : H n = H (n + 1) * componentIdeal hU (t n) (ht n) ^ h := by
    simp only [H, hIstep n, mul_pow]
    ring
  have hcdiv (n : ℕ) : c (n + 1) ∣ c n := by
    apply Ideal.span_singleton_le_span_singleton.mp
    rw [← hc, ← hc, hHstep]
    exact Ideal.mul_le_left
  choose a ha using hcdiv
  refine ⟨c, a, hc0, ?_, ha, ?_⟩
  · apply Ideal.span_singleton_eq_span_singleton.mp
    exact (hc 0).symm.trans hH0
  · intro n htn
    apply (Ideal.span_singleton_mul_left_inj (hc0 (n + 1))).mp
    rw [Ideal.span_singleton_mul_span_singleton, mul_comm (a n), ← ha,
      ← hc (n + 1), ← hc n, hHstep, mul_comm (H (n + 1))]


/-- Any generator of a positive component power has exactly its selected support. -/
theorem support_of_span_eq_component_pow
    {π : R} {U : Set (MaximalSpectrum R)} (hU : IsClopenInFiber π U)
    (d : R) (hd : d ≠ 0) (h : ℕ) (hh : 0 < h) (a : R)
    (ha : Ideal.span {a} = componentIdeal hU d hd ^ h) (P : MaximalSpectrum R) :
    a ∈ P.asIdeal ↔ P ∈ U ∧ d ∈ P.asIdeal := by
  have he := congrArg (Ideal.map (algebraMap R (Localization.AtPrime P.asIdeal))) ha
  rw [Ideal.map_pow] at he
  by_cases hP : P ∈ U
  · rw [(componentIdeal_spec hU d hd).map_mem P hP] at he
    have hspan : Ideal.span {algebraMap R (Localization.AtPrime P.asIdeal) a} =
        Ideal.span {(algebraMap R (Localization.AtPrime P.asIdeal) d) ^ h} := by
      simpa only [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow] using he
    have hu := (Ideal.span_singleton_eq_span_singleton.mp hspan).isUnit_iff.trans
      (isUnit_pow_iff hh.ne')
    rw [IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P.asIdeal) P.asIdeal a,
      IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P.asIdeal) P.asIdeal d] at hu
    change (a ∉ P.asIdeal ↔ d ∉ P.asIdeal) at hu
    simpa only [hP, true_and, not_not] using not_congr hu
  · rw [(componentIdeal_spec hU d hd).map_not_mem P hP] at he
    have htop : (⊤ : Ideal (Localization.AtPrime P.asIdeal)) ^ h = ⊤ := by
      rw [← Ideal.one_eq_top, one_pow]
    rw [htop] at he
    have hu : IsUnit (algebraMap R (Localization.AtPrime P.asIdeal) a) :=
      Ideal.span_singleton_eq_top.mp (by
        simpa only [Ideal.map_span, Set.image_singleton] using he)
    have haP : a ∉ P.asIdeal :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P.asIdeal) P.asIdeal a).mp hu
    simp only [haP, hP, false_and]

/-- The source chain obtained from a fixed component-class power has exact
ratio support, rather than a separately supplied support certificate. -/
theorem exists_supported_chain_of_component_class_constant
    {π : R} {U : Set (MaximalSpectrum R)} (hU : IsClopenInFiber π U)
    (x t : ℕ → R) (hx : ∀ n, x n ≠ 0) (hxt : ∀ n, x n = x (n + 1) * t n)
    (h : ℕ) (hh : 0 < h)
    (hclass : ∀ n, componentClassHom hU ⟨x n, mem_nonZeroDivisors_of_ne_zero (hx n)⟩ ^ h =
      componentClassHom hU ⟨x 0, mem_nonZeroDivisors_of_ne_zero (hx 0)⟩ ^ h) :
    ∃ (c a : ℕ → R), (∀ n, c n ≠ 0) ∧ Associated (c 0) (x 0 ^ h) ∧
      (∀ n, c n = c (n + 1) * a n) ∧
      ∀ n (P : MaximalSpectrum R), a n ∈ P.asIdeal ↔ P ∈ U ∧ t n ∈ P.asIdeal := by
  obtain ⟨c, a, hc, hc0, hstep, hgen⟩ :=
    exists_principalized_chain_of_component_class_constant hU x t hx hxt h hclass
  refine ⟨c, a, hc, hc0, hstep, ?_⟩
  intro n P
  have ht : t n ≠ 0 := fun hz => hx n (by rw [hxt n, hz, mul_zero])
  exact support_of_span_eq_component_pow hU (t n) ht h hh (a n) (hgen n ht) P


/-- A constant positive component-class power on a common-support source chain
contradicts HA through the proved common-support model over its inside DVR. -/
theorem not_hereditarilyAtomic_of_common_support_component_class_constant
    {K : Type*} [Field K] (D O : Subring K) [IsFractionRing D K]
    [Ring.KrullDimLE 1 D] [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    (π : O) (hπ : Irreducible π) (πD : D) (hπD : (πD : K) = (π : K))
    (U places : Set (MaximalSpectrum D)) (hU : IsClopenInFiber πD U)
    (hplaces : (U ∩ places).Nonempty)
    (hOA : ∀ Q ∈ U ∩ places, O ≤ sourceMaximalStalk D Q)
    (x t : ℕ → D) (hx : ∀ n, x n ≠ 0) (hxt : ∀ n, x n = x (n + 1) * t n)
    (hsupport : ∀ n (P : MaximalSpectrum D), t n ∈ P.asIdeal ↔ P ∈ places)
    (h : ℕ) (hh : 0 < h)
    (hclass : ∀ n, componentClassHom hU ⟨x n, mem_nonZeroDivisors_of_ne_zero (hx n)⟩ ^ h =
      componentClassHom hU ⟨x 0, mem_nonZeroDivisors_of_ne_zero (hx 0)⟩ ^ h) :
    ¬ Factorization.IsHereditarilyAtomic D := by
  obtain ⟨c, a, hc, _, hca, hsa⟩ :=
    exists_supported_chain_of_component_class_constant hU x t hx hxt h hh hclass
  have hπmem : (π : K) ∈ D := by rw [← hπD]; exact πD.property
  apply common_support_not_hereditarilyAtomic D O (U ∩ places) hplaces hOA π hπ hπmem
    (fun Q hQ => ?_) c a hc hca (fun n Q => ?_)
  · have heq : (⟨π, hπmem⟩ : D) = πD := Subtype.ext hπD.symm
    rw [heq]
    exact hU.1 hQ.1
  · exact (hsa n Q).trans (and_congr_right fun _ => hsupport n Q)


/-- Actual HA forces every positive multiple of the component endpoint class
to have finite fibers when the selected region contains a recurrent center.
The finite top support, recurrence blocking, ideal principalization and
nonatomic common-support source are all used inside the proof. -/
theorem finite_component_class_pow_fibers_of_hereditarilyAtomic
    {K : Type*} [Field K] (D O : Subring K) [IsFractionRing D K]
    [Ring.KrullDimLE 1 D] [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    (π : O) (hπ : Irreducible π) (πD : D) (hπD : (πD : K) = (π : K))
    (U : Set (MaximalSpectrum D)) (hU : IsClopenInFiber πD U)
    (hOA : ∀ Q ∈ U, O ≤ sourceMaximalStalk D Q)
    (x t : ℕ → D) (hx : ∀ n, x n ≠ 0) (hxt : ∀ n, x n = x (n + 1) * t n)
    (hfinite : Set.Finite {P : MaximalSpectrum D | x 0 ∈ P.asIdeal})
    (M : MaximalSpectrum D) (hMU : M ∈ U) (hrecur : {n : ℕ | t n ∈ M.asIdeal}.Infinite)
    (hD : Factorization.IsHereditarilyAtomic D) (h : ℕ) (hh : 0 < h) (γ : ClassGroup D) :
    Set.Finite {n | componentClassHom hU
      ⟨x n, mem_nonZeroDivisors_of_ne_zero (hx n)⟩ ^ h = γ} := by
  by_contra hinf
  obtain ⟨f, r, _, hf, hfr, hrsupp⟩ := exists_sourceChain_recurrent_blocking x t hxt hfinite
    {n | componentClassHom hU ⟨x n, mem_nonZeroDivisors_of_ne_zero (hx n)⟩ ^ h = γ} hinf
  let places : Set (MaximalSpectrum D) := {P | Set.Infinite {n | t n ∈ P.asIdeal}}
  apply not_hereditarilyAtomic_of_common_support_component_class_constant D O π hπ πD hπD
    U places hU ⟨M, hMU, hrecur⟩ (fun Q hQ => hOA Q hQ.1)
    (fun n => x (f n)) r (fun n => hx (f n)) hfr hrsupp h hh ?_ hD
  intro n
  exact (hf n).trans (hf 0).symm


/-- The literal prefix product of nonzero source ratios, as a source nonzero element. -/
def sourcePrefixNonzero (t : ℕ → R) (ht : ∀ n, t n ≠ 0) (n : ℕ) : R⁰ :=
  ⟨∏ i ∈ Finset.range n, t i,
    mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => ht i))⟩

/-- The prefix-class formulation of PX: every positive multiple of the class
of the actual source quotient x₀/xₙ has finite fibers. -/
theorem finite_component_prefix_class_pow_fibers_of_hereditarilyAtomic
    {K : Type*} [Field K] (D O : Subring K) [IsFractionRing D K]
    [Ring.KrullDimLE 1 D] [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    (π : O) (hπ : Irreducible π) (πD : D) (hπD : (πD : K) = (π : K))
    (U : Set (MaximalSpectrum D)) (hU : IsClopenInFiber πD U)
    (hOA : ∀ Q ∈ U, O ≤ sourceMaximalStalk D Q)
    (x t : ℕ → D) (hx : ∀ n, x n ≠ 0) (hxt : ∀ n, x n = x (n + 1) * t n)
    (ht : ∀ n, t n ≠ 0)
    (hfinite : Set.Finite {P : MaximalSpectrum D | x 0 ∈ P.asIdeal})
    (M : MaximalSpectrum D) (hMU : M ∈ U) (hrecur : {n : ℕ | t n ∈ M.asIdeal}.Infinite)
    (hD : Factorization.IsHereditarilyAtomic D) (h : ℕ) (hh : 0 < h) (γ : ClassGroup D) :
    Set.Finite {n | componentClassHom hU (sourcePrefixNonzero t ht n) ^ h = γ} := by
  apply (finite_component_class_pow_fibers_of_hereditarilyAtomic D O π hπ πD hπD U hU hOA
    x t hx hxt hfinite M hMU hrecur hD h hh
    (componentClassHom hU ⟨x 0, mem_nonZeroDivisors_of_ne_zero (hx 0)⟩ ^ h / γ)).subset
  intro n hn
  have hmul : (⟨x 0, mem_nonZeroDivisors_of_ne_zero (hx 0)⟩ : D⁰) =
      ⟨x n, mem_nonZeroDivisors_of_ne_zero (hx n)⟩ * sourcePrefixNonzero t ht n :=
    Subtype.ext (sourceChain_prefix_product x t hxt n)
  have he := congrArg (fun z : D⁰ => componentClassHom hU z ^ h) hmul
  rw [map_mul, mul_pow, hn] at he
  apply (mul_left_inj γ).mp
  exact he.symm.trans (div_mul_cancel _ γ).symm


/-- Finite fibers for all positive natural powers also give finite fibers
for every nonzero integer power, including the negative coefficients in BI. -/
theorem finite_zpow_fibers_of_positive_pow_fibers
    {G : Type*} [Group G] (θ : ℕ → G)
    (hθ : ∀ h : ℕ, 0 < h → ∀ γ : G, Set.Finite {n | θ n ^ h = γ})
    (h : ℤ) (hh : h ≠ 0) (γ : G) : Set.Finite {n | θ n ^ h = γ} := by
  cases h with
  | ofNat k =>
    have hp : 0 < k := Nat.pos_of_ne_zero (fun hk => hh (by simp [hk]))
    change Set.Finite {n | θ n ^ (k : ℤ) = γ}
    simpa only [zpow_natCast] using hθ k hp γ
  | negSucc k =>
    apply (hθ (k + 1) (Nat.succ_pos k) γ⁻¹).subset
    intro n hn
    change θ n ^ Int.negSucc k = γ at hn
    change θ n ^ (k + 1) = γ⁻¹
    simpa only [zpow_negSucc, inv_inv] using congrArg (fun a : G => a⁻¹) hn

end HereditaryAtomicity.DVRBase

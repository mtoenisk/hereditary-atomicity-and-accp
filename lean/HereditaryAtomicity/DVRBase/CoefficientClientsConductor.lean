import HereditaryAtomicity.DVRBase.ConductorChainPreparation
import HereditaryAtomicity.DVRBase.ArithmeticCoefficientGlobal
import HereditaryAtomicity.DVRBase.CoefficientClientsGRT

/-! Prepared normalized conductor-chain clients for GALL/UCALL/GRT.
The original datum correction and source geometry are assembled separately. -/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped NNReal
variable {K : Type*} [Field K]

/-- The actual normalized algebraic preparation for GALL/UCALL/GRT. A single
integral coefficient unit supplies the finite conductor. Jacobson membership
supplies all big-power witnesses and the literal small coefficient base. -/
theorem exists_conductor_atc_preparation
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (A O : Subring K) [IsFractionRing A K] [Ring.KrullDimLE 1 A]
    [IsDiscreteValuationRing O] (πA : A) (πO : O)
    (hπeq : (πA : K) = (πO : K)) (hπirr : Irreducible πO)
    (hπJ : πA ∈ (⊥ : Ideal A).jacobson)
    (u : Oˣ) (hu : IsIntegral A (u : K)) (m : ℕ) (hm : 0 < m)
    (x t : ℕ → A) (hx : ∀ n, x n ≠ 0)
    (hxJ : x 0 ∈ (⊥ : Ideal A).jacobson)
    (htJ : ∀ n, t n ∈ (⊥ : Ideal A).jacobson)
    (hstep : ∀ n, x n = x (n + 1) * t n)
    (hanchor : (u : K) * (x 0 : K) = (πO : K) ^ m)
    (w : Valuation K ℝ≥0) (hA : ∀ a : A, w (a : K) ≤ 1)
    (hO : ∀ a : O, w (a : K) ≤ 1)
    (hnorm : realValuationOrder w (πO : K) = 1) :
    let E := Algebra.adjoin A {(u : K)}
    let xE : ℕ → E := fun n => algebraMap A E (x n)
    ∃ (B : Subring K) (πB : B) (hBO : B ≤ O) (hBA : B ≤ A)
      (C : ConductorScaledChain A E xE t 2),
      (πB : K) = (πO : K) ∧ Irreducible (Subring.inclusion hBO πB) ∧
      UniformizerDivisionClosed B πB w ∧
      (u : K) ^ C.exponent * (C.endpoint 0 : K) = (πB : K) ^ (C.exponent * m) ∧
      (∀ n, ∃ e : ℕ, 0 < e ∧
        (Subring.inclusion hBA πB) ^ (C.exponent * m) ∣ t n ^ e) ∧
      (∀ n, 1 ≤ realValuationOrder w (C.endpoint n : K)) := by
  intro E xE
  let : Module.Finite A E := Algebra.finite_adjoin_simple_of_isIntegral hu
  obtain ⟨_, B, πB, hBO, _, _, hπB, _, hπBO, hAF, _, hBA⟩ :=
    exists_primeField_global_coefficient_base p A O πA πO hπeq hπirr hπJ w hO hnorm
  have hmapinj : Function.Injective (algebraMap A E) := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : E => (z : K)) h)
  have hxE : ∀ n, xE n ≠ 0 := fun n => (map_ne_zero_iff _ hmapinj).mpr (hx n)
  have hxJE : xE 0 ∈ (⊥ : Ideal E).jacobson :=
    map_jacobson_le_of_integral (algebraMap A E) Algebra.IsIntegral.isIntegral
      (Ideal.mem_map_of_mem _ hxJ)
  have hstepE : ∀ n, xE n = xE (n + 1) * algebraMap A E (t n) := by
    intro n
    simpa only [map_mul] using congrArg (algebraMap A E) (hstep n)
  obtain ⟨C⟩ := nonempty_conductorScaledChain A E xE t hxE hxJE hstepE 2
  refine ⟨B, πB, hBO, hBA, C, hπB, hπBO, hAF, ?_, ?_, ?_⟩
  · rw [hπB]
    exact C.unit_anchor (u : K) (πO : K) m hanchor
  · intro n
    have hp0 : (Subring.inclusion hBA πB) ^ (C.exponent * m) ≠ 0 := by
      apply pow_ne_zero
      intro hz
      apply hπirr.ne_zero
      exact Subtype.ext (hπB ▸ congrArg (fun a : A => (a : K)) hz)
    obtain ⟨e, he, hmem⟩ := exists_pos_pow_mem_of_mem_jacobson
      (Ideal.span ({(Subring.inclusion hBA πB) ^ (C.exponent * m)} : Set A))
      (fun heq => hp0 (Ideal.span_singleton_eq_bot.mp heq)) (htJ n)
    exact ⟨e, he, Ideal.mem_span_singleton.mp hmem⟩
  · have htop : realValuationOrder w (x 0 : K) = m := by
      have hu0 : (u : K) ≠ 0 := Subtype.coe_ne_coe.mpr u.ne_zero
      have he := congrArg (realValuationOrder w) hanchor
      rw [realValuationOrder_mul w hu0 (Subtype.coe_ne_coe.mpr (hx 0)),
        coefficient_unit_order O w hO u, realValuationOrder_pow, hnorm] at he
      simpa using he
    intro n
    rw [C.endpoint_eq]
    change 1 ≤ realValuationOrder w ((x 0 : K) ^ (C.exponent - 1) * (x n : K))
    rw [realValuationOrder_mul w (pow_ne_zero _ (Subtype.coe_ne_coe.mpr (hx 0)))
      (Subtype.coe_ne_coe.mpr (hx n)), realValuationOrder_pow, htop]
    have hne : (1 : ℝ) ≤ (C.exponent - 1 : ℕ) := by
      exact_mod_cast (show 1 ≤ C.exponent - 1 by have := C.one_lt_exponent; omega)
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hn0 := (realValuationOrder_nonneg_iff w (Subtype.coe_ne_coe.mpr (hx n))).mpr (hA (x n))
    nlinarith

/-- The normalized finite-conductor construction followed by ATC's global
common-support clause. The finite extension, conductor power, coefficient base,
big-power witnesses and actual target return are all constructed here. -/
theorem conductor_atc_not_hereditarilyAtomic_of_common_support
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (A O G : Subring K) [IsFractionRing A K] [Ring.KrullDimLE 1 A]
    [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K] [IsFractionRing G K]
    (hGA : G ≤ A) (πA : A) (πO : O)
    (hπeq : (πA : K) = (πO : K)) (hπirr : Irreducible πO)
    (hπJ : πA ∈ (⊥ : Ideal A).jacobson)
    (u : Oˣ) (hu : IsIntegral A (u : K)) (m : ℕ) (hm : 0 < m)
    (x t : ℕ → G) (hx : ∀ n, x n ≠ 0)
    (hxJ : Subring.inclusion hGA (x 0) ∈ (⊥ : Ideal A).jacobson)
    (htJ : ∀ n, Subring.inclusion hGA (t n) ∈ (⊥ : Ideal A).jacobson)
    (hstep : ∀ n, x n = x (n + 1) * t n)
    (hanchor : (u : K) * (x 0 : K) = (πO : K) ^ m)
    (w : Valuation K ℝ≥0) (hA : ∀ a : A, w (a : K) ≤ 1)
    (hO : ∀ a : O, w (a : K) ≤ 1)
    (hnorm : realValuationOrder w (πO : K) = 1)
    (ht : ∀ n, 0 < realValuationOrder w (t n : K))
    (places : Set (MaximalSpectrum G))
    (hplaces : ∀ M ∈ places, A ≤ sourceMaximalStalk G M)
    (hunits : ∀ n M, M ∉ places → IsUnit (sourceMaximalMap G M (t n))) :
    ¬ Factorization.IsHereditarilyAtomic G := by
  let xA := fun n => Subring.inclusion hGA (x n)
  let tA := fun n => Subring.inclusion hGA (t n)
  have hxA : ∀ n, xA n ≠ 0 := fun n =>
    (map_ne_zero_iff _ (Subring.inclusion_injective hGA)).mpr (hx n)
  have hstepA : ∀ n, xA n = xA (n + 1) * tA n := by
    intro n
    simpa only [map_mul] using congrArg (Subring.inclusion hGA) (hstep n)
  obtain ⟨B, πB, hBO, hBA, C, hπB, hπBO, hAF, htop, hpower, hfloor⟩ :=
    exists_conductor_atc_preparation p A O πA πO hπeq hπirr hπJ u hu m hm
      xA tA hxA hxJ htJ hstepA hanchor w hA hO hnorm
  let E := Algebra.adjoin A {(u : K)}
  have hAE : A ≤ E.toSubring := fun a ha => E.algebraMap_mem (⟨a, ha⟩ : A)
  have huE : (u : K) ∈ E := Algebra.subset_adjoin (Set.mem_singleton _)
  apply atc_not_hereditarilyAtomic B O A E.toSubring G hBO hBA hAE πB hπBO
    (C.exponent * m) (Nat.mul_pos (by have := C.one_lt_exponent; omega) hm)
    (u ^ C.exponent) (by change (u : K) ^ C.exponent ∈ E; exact E.pow_mem huE C.exponent)
    C.endpoint tA C.endpoint_ne_zero (by simpa only [Units.val_pow_eq_pow_val, Subring.coe_pow] using htop)
    C.step hpower (sourceConductor A E) (sourceConductor_mem_source A E)
    (fun n _ => C.endpoint_conductor n) w hO (hπB ▸ hnorm) hAF ht hfloor places hplaces
    ?_ (fun n => (t n).property) ?_
  · rw [C.top]
    exact G.pow_mem (x 0).property C.exponent
  · intro n M hM
    exact hunits n M hM

/-- The same constructed conductor chain descends through a closed-tail core,
using GRT's proved concentration and late-return argument. -/
theorem conductor_atc_not_hereditarilyAtomic_of_closed_tail_core
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (A O G : Subring K) [IsFractionRing A K] [Ring.KrullDimLE 1 A]
    [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K] [IsFractionRing G K]
    (hGA : G ≤ A) (πA : A) (πO : O)
    (hπeq : (πA : K) = (πO : K)) (hπirr : Irreducible πO)
    (hπJ : πA ∈ (⊥ : Ideal A).jacobson)
    (u : Oˣ) (hu : IsIntegral A (u : K)) (m : ℕ) (hm : 0 < m)
    (x t : ℕ → G) (hx : ∀ n, x n ≠ 0)
    (hxJ : Subring.inclusion hGA (x 0) ∈ (⊥ : Ideal A).jacobson)
    (htJ : ∀ n, Subring.inclusion hGA (t n) ∈ (⊥ : Ideal A).jacobson)
    (hstep : ∀ n, x n = x (n + 1) * t n)
    (hanchor : (u : K) * (x 0 : K) = (πO : K) ^ m)
    (w : Valuation K ℝ≥0) (hA : ∀ a : A, w (a : K) ≤ 1)
    (hO : ∀ a : O, w (a : K) ≤ 1)
    (hnorm : realValuationOrder w (πO : K) = 1)
    (ht : ∀ n, 0 < realValuationOrder w (t n : K))
    (hcore : ∀ M ∈ maximalClosedTailCore t, A ≤ sourceMaximalStalk G M) :
    ¬ Factorization.IsHereditarilyAtomic G := by
  let xA := fun n => Subring.inclusion hGA (x n)
  let tA := fun n => Subring.inclusion hGA (t n)
  have hxA : ∀ n, xA n ≠ 0 := fun n =>
    (map_ne_zero_iff _ (Subring.inclusion_injective hGA)).mpr (hx n)
  have hstepA : ∀ n, xA n = xA (n + 1) * tA n := by
    intro n
    simpa only [map_mul] using congrArg (Subring.inclusion hGA) (hstep n)
  obtain ⟨B, πB, hBO, hBA, C, hπB, hπBO, hAF, htop, hpower, hfloor⟩ :=
    exists_conductor_atc_preparation p A O πA πO hπeq hπirr hπJ u hu m hm
      xA tA hxA hxJ htJ hstepA hanchor w hA hO hnorm
  let E := Algebra.adjoin A {(u : K)}
  have hAE : A ≤ E.toSubring := fun a ha => E.algebraMap_mem (⟨a, ha⟩ : A)
  have huE : (u : K) ∈ E := Algebra.subset_adjoin (Set.mem_singleton _)
  let d : E := algebraMap A E (xA 0) ^ (C.exponent - 1)
  have hd0 : (d : K) ≠ 0 := pow_ne_zero _ (Subtype.coe_ne_coe.mpr (hx 0))
  have hdG : (d : K) ∈ G := G.pow_mem (x 0).property _
  apply grt_not_hereditarilyAtomic_of_conductor_chain B O A E.toSubring G hBO hBA hAE hGA
    πB hπBO (C.exponent * m) (Nat.mul_pos (by have := C.one_lt_exponent; omega) hm)
    (u ^ C.exponent) (by change (u : K) ^ C.exponent ∈ E; exact E.pow_mem huE C.exponent)
    C.endpoint tA C.endpoint_ne_zero (by simpa only [Units.val_pow_eq_pow_val, Subring.coe_pow] using htop)
    C.step hpower (sourceConductor A E) (sourceConductor_mem_source A E)
    d C.factor_conductor hd0 hdG x C.endpoint_eq w hO (hπB ▸ hnorm) hAF ht hfloor
    (fun n => (t n).property) hcore

end HereditaryAtomicity.DVRBase

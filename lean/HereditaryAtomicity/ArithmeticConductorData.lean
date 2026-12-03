import HereditaryAtomicity.ArithmeticProfiles
import HereditaryAtomicity.BoundedIntegralDegree
import HereditaryAtomicity.ApproximateDenominator
import HereditaryAtomicity.ProfileNormalization

/-! # Actual arithmetic normalization data for conductor arguments -/
noncomputable section
open scoped NNReal
namespace HereditaryAtomicity
variable {K:Type*} [Field K]

/-- The canonical normalization valuations at an arithmetic DVR uniformizer
have finite ranges and an actual conductor cutoff. -/
theorem arithmetic_local_conductor_data
    (R:Subring K) [IsLocalRing R] [IsFractionRing R K] [Ring.KrullDimLE 1 R]
    (hfield:¬IsField R) (hB:IsPrueferDomain (integralClosure R K))
    (A:Subring K) [IsDiscreteValuationRing A] [Algebra.IsAlgebraic A K]
    (hAR:A≤R) (π:A) (hπ:Irreducible π)
    (hπnu:¬IsUnit (Subring.inclusion hAR π))
    {d:K} (hd0:d≠0) (hd:∀b:integralClosure R K,d*(b:K)∈R) :
    let t:R := Subring.inclusion hAR π
    let ht0:t≠0 := (map_ne_zero_iff _ (Subring.inclusion_injective hAR)).mpr hπ.ne_zero
    let v := localNormalizationValuations R K hfield hB t ht0 hπnu
    (∀P,realValuationOrder (v P) (π:K)=1) ∧
    (∀z:K,z≠0→Set.Finite (Set.range (fun P => realValuationOrder (v P) z))) ∧
    ∃c:ℕ,0<c ∧ ∀z:K,z≠0→(∀P,(c:ℝ)<realValuationOrder (v P) z)→z∈R := by
  dsimp only
  let B := (integralClosure R K).toSubring
  let : IsFractionRing B K := normalization_isFractionRing R K
  let : Algebra R B := inferInstanceAs (Algebra R (integralClosure R K))
  let : Algebra.IsIntegral R B := inferInstanceAs (Algebra.IsIntegral R (integralClosure R K))
  let : FaithfulSMul R B := inferInstanceAs (FaithfulSMul R (integralClosure R K))
  let : Ring.KrullDimLE 1 B := krullDimLE_one_of_integral R B
  have hBfield:¬IsField B := fun h => hfield
    (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective R B) h)
  have hRB:R≤B := fun z hz => (integralClosure R K).algebraMap_mem ⟨z,hz⟩
  let t:R := Subring.inclusion hAR π
  have ht0:t≠0 := (map_ne_zero_iff _ (Subring.inclusion_injective hAR)).mpr hπ.ne_zero
  let tB:B := algebraMap R B t
  have htB0:tB≠0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)).mpr ht0
  have htBJ:tB∈Ideal.jacobson (⊥:Ideal B) := local_nonunit_mem_normalization_jacobson R K t hπnu
  let v := localNormalizationValuations R K hfield hB t ht0 hπnu
  have hnorm : ∀P,realValuationOrder (v P) (π:K)=1 := by
    intro P
    exact branchProfile_self B hB hBfield tB htB0 htBJ P
  have hfinite : ∀z:K,z≠0→Set.Finite (Set.range (fun P => realValuationOrder (v P) z)) := by
    intro z hz
    exact finite_range_branchProfile_of_dvr B hB hBfield tB htB0 htBJ A
      (hAR.trans hRB) π hπ rfl hz
  have hmem : ∀z:K,z∈B↔∀P,v P z≤1 := by
    intro z
    by_cases hz:z=0
    · simp [hz]
    exact (mem_normalization_iff_localNormalizationProfile_nonneg R K hfield hB
      t ht0 hπnu hz).trans (forall_congr' (fun P => realValuationOrder_nonneg_iff (v P) hz))
  obtain ⟨c,hc,hcond⟩ := exists_uniformizer_power_conductor_of_bddAbove v B R hmem
    (Subtype.coe_ne_coe.mpr hπ.ne_zero) hd0 hnorm (hfinite d hd0).bddAbove hd
  exact ⟨hnorm,hfinite,c,hc,fun z hz hv => open_tail_mem_of_conductor v B R hmem
    (Subtype.coe_ne_coe.mpr hπ.ne_zero) hnorm c hcond hz hv⟩

/-- The returned denominator supplies the fixed unit seed; the endpoint is
an actual uniformly small source element multiplied by the conductor power. -/
theorem exists_sparse_conductor_seeds
    {D:Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    [Algebra D K] (hD:Factorization.IsHereditarilyAtomic D)
    (M:Ideal D) [M.IsMaximal]
    (R:Subring K) [Algebra D R] [IsLocalization.AtPrime R M]
    (π:R) (hπ0:π≠0) (hπnu:¬IsUnit π)
    {ι:Type*} (v:ι→Valuation K ℝ≥0)
    (hR:∀z:R,z≠0→∀i,0≤realValuationOrder (v i) z)
    (hnorm:∀i,realValuationOrder (v i) (π:K)=1)
    (c:ℕ) (hc:0<c)
    (hsmall:∀ε:ℝ,0<ε→∃b:R,b≠0 ∧ ∀i,0<realValuationOrder (v i) b ∧ realValuationOrder (v i) b<ε) :
    ∃x y:Kˣ, ∃s:D, IsLocalization.Away s R ∧
      (∀i,(c:ℝ)<realValuationOrder (v i) x ∧ realValuationOrder (v i) x<(c:ℝ)+1) ∧
      (∀i,4*(c:ℝ)≤realValuationOrder (v i) y) ∧
      ((algebraMap D R s:K)=1 ∨ (algebraMap D R s:K)=1+(y:K)) := by
  classical
  let : Ring.KrullDimLE 1 D := semilocal_dimensionLE_one hD
  obtain ⟨b,hb0,hb⟩ := hsmall 1 zero_lt_one
  let x:Kˣ := Units.mk0 ((π:K)^c*(b:K))
    (mul_ne_zero (pow_ne_zero _ (Subtype.coe_ne_coe.mpr hπ0)) (Subtype.coe_ne_coe.mpr hb0))
  have hx : ∀i,(c:ℝ)<realValuationOrder (v i) x ∧ realValuationOrder (v i) x<(c:ℝ)+1 := by
    intro i
    change (c:ℝ)<realValuationOrder (v i) ((π:K)^c*(b:K)) ∧
      realValuationOrder (v i) ((π:K)^c*(b:K))<(c:ℝ)+1
    rw [realValuationOrder_mul (v i) (pow_ne_zero _ (Subtype.coe_ne_coe.mpr hπ0))
      (Subtype.coe_ne_coe.mpr hb0),realValuationOrder_pow,hnorm i,mul_one]
    constructor <;> linarith [(hb i).1,(hb i).2]
  obtain ⟨s,hs,hcong⟩ := exists_localization_denominator_congr_one_pow M π hπ0 hπnu
    (4*c) (by omega)
  by_cases hs1 : (algebraMap D R s:K)=1
  · let y:Kˣ := Units.mk0 ((π:K)^(4*c)) (pow_ne_zero _ (Subtype.coe_ne_coe.mpr hπ0))
    refine ⟨x,y,s,hs,hx,?_,Or.inl hs1⟩
    intro i
    change 4*(c:ℝ)≤realValuationOrder (v i) ((π:K)^(4*c))
    rw [realValuationOrder_pow,hnorm i,mul_one,Nat.cast_mul,Nat.cast_ofNat]
  · have hy0 : ((algebraMap D R s:K)-1)≠0 := sub_ne_zero.mpr hs1
    let y:Kˣ := Units.mk0 ((algebraMap D R s:K)-1) hy0
    refine ⟨x,y,s,hs,hx,?_,Or.inr (by simp [y])⟩
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hcong
    have hr0:r≠0 := by
      intro hr0
      apply hy0
      have hh := congrArg (fun z:R => (z:K)) hr
      simpa [hr0] using hh
    intro i
    change 4*(c:ℝ)≤realValuationOrder (v i) ((algebraMap D R s:K)-1)
    have heq : ((algebraMap D R s:K)-1)=(π:K)^(4*c)*(r:K) :=
      congrArg (fun z:R => (z:K)) hr
    rw [heq,realValuationOrder_mul (v i) (pow_ne_zero _ (Subtype.coe_ne_coe.mpr hπ0))
      (Subtype.coe_ne_coe.mpr hr0),realValuationOrder_pow,hnorm i,mul_one,
      Nat.cast_mul,Nat.cast_ofNat]
    exact le_add_of_nonneg_right (hR r hr0 i)

/-- The actual normalization of any fraction-field overring of the original
semilocal HA domain is Prüfer. No HA assertion about the overring is used. -/
theorem normalization_isPruefer_over_semilocal_ha
    {D:Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    [Algebra D K] [IsFractionRing D K] (hD:Factorization.IsHereditarilyAtomic D)
    (R:Subring K) [IsFractionRing R K]
    (hDR:∀d:D,algebraMap D K d∈R) : IsPrueferDomain (integralClosure R K) := by
  let B := (integralClosure R K).toSubring
  let : IsFractionRing B K := normalization_isFractionRing R K
  let : IsIntegrallyClosed B := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mpr inferInstance
  exact (semilocal_integrallyClosed_overring_structure hD K B
    (fun d => (integralClosure R K).algebraMap_mem ⟨algebraMap D K d,hDR d⟩)).1

/-- Every actual maximal stalk of a nonfield domain is again a nonfield. -/
theorem maximal_localization_not_isField
    {D T:Type*} [CommRing D] [IsDomain D] [CommRing T] [Algebra D T]
    (M:Ideal D) [M.IsMaximal] [IsLocalization.AtPrime T M]
    (hDfield:¬IsField D) : ¬IsField T := by
  intro hT
  let : Field T := hT.toField
  obtain ⟨a,haM,ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ring.ne_bot_of_isMaximal_of_not_isField (inferInstance : M.IsMaximal) hDfield)
  have ha : algebraMap D T a≠0 :=
    (map_ne_zero_iff _ (IsLocalization.injective T M.primeCompl_le_nonZeroDivisors)).mpr ha0
  exact (IsLocalization.AtPrime.isUnit_to_map_iff T M a).mp (isUnit_iff_ne_zero.mpr ha) haM

/-- Dimension at most one at any actual maximal localization. -/
theorem maximal_localization_dimensionLE_one
    {D T:Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    [CommRing T] [Algebra D T] (hD:Factorization.IsHereditarilyAtomic D)
    (M:Ideal D) [M.IsMaximal] [IsLocalization.AtPrime T M] : Ring.KrullDimLE 1 T := by
  let : Ring.KrullDimLE 1 D := semilocal_dimensionLE_one hD
  apply Ring.krullDimLE_iff.mpr
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height M T]
  exact Ideal.height_le_ringKrullDim_of_isPrime.trans
    (Ring.krullDimLE_iff.mp inferInstance)

/-- The canonical local profile assigns order one to its source anchor. -/
theorem localNormalizationProfile_self
    (R:Subring K) [IsLocalRing R] [IsFractionRing R K] [Ring.KrullDimLE 1 R]
    (hfield:¬IsField R) (hB:IsPrueferDomain (integralClosure R K))
    (t:R) (ht0:t≠0) (htnu:¬IsUnit t) (P:MaximalSpectrum (integralClosure R K)) :
    localNormalizationProfile R K hfield hB t ht0 htnu (t:K) P=1 := by
  let B := (integralClosure R K).toSubring
  let : Algebra R B := inferInstanceAs (Algebra R (integralClosure R K))
  let : Algebra.IsIntegral R B := inferInstanceAs (Algebra.IsIntegral R (integralClosure R K))
  let : FaithfulSMul R B := inferInstanceAs (FaithfulSMul R (integralClosure R K))
  let : IsFractionRing B K := normalization_isFractionRing R K
  let : Ring.KrullDimLE 1 B := krullDimLE_one_of_integral R B
  have hBfield:¬IsField B := fun h => hfield
    (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective R B) h)
  exact branchProfile_self B hB hBfield (algebraMap R B t)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)).mpr ht0)
    (local_nonunit_mem_normalization_jacobson R K t htnu) P

end HereditaryAtomicity

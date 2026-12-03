import HereditaryAtomicity.DirectedSparseCut
import HereditaryAtomicity.SourceIdealCut
import HereditaryAtomicity.ConductorBranches
import HereditaryAtomicity.SeminormalBranches
import HereditaryAtomicity.CommonIdeal
import HereditaryAtomicity.SemilocalDimension

/-!
# Directed-principal idempotent ideals cannot occur at HA maximal stalks

The source cut uses an actual field or DVR coefficient ring. Its common ideal
is constructed inside the source. Atomicity is inherited only for that common-
ideal subring; hereditary atomicity of the localization is never asserted.
-/

noncomputable section
open scoped NNReal BigOperators
namespace HereditaryAtomicity

variable {K : Type*} [Field K]

/-- Coefficient data for the directed source construction are discharged by the
field and DVR adapters below. -/
theorem exists_nonatomic_directed_source_of_coefficients
    (v : Valuation K ℝ≥0) (B : Subring K) [IsLocalRing B] [IsFractionRing B K]
    (hB : ∀ b : B, b ≠ 0 → 0 ≤ realValuationOrder v b)
    (H : Ideal B) (hH : IsDirectedPrincipal H) (hH0 : H ≠ ⊥) (hHtop : H ≠ ⊤)
    (hidem : H*H=H) (hHpos : ∀ b ∈ H, b ≠ 0 → 0 < realValuationOrder v b)
    (A : Subring B) (χ : ℕ → B) (hχ : ∀ r, χ r ≠ 0)
    (hcoeff : ∀ z : A, z ≠ 0 → ∃ r : ℕ, realValuationOrder v ((z:B):K)=r)
    (hfactor : ∀ z : A, z ≠ 0 → ∃ u : B, IsUnit u ∧ ∃ r : ℕ, (z:B)=u*χ r)
    (c : ℝ) (hc : 0 ≤ c) (hscalar : ∀ r, c < realValuationOrder v (χ r) → χ r ∈ H)
    (x : B) (hxH : x ∈ H) (hx0 : x ≠ 0) (hxhigh : c < realValuationOrder v x)
    (hβ : ∀ r : ℕ, (r:ℝ) ≠ realValuationOrder v x) :
    ∃ S : Subring B, IsLocalRing S ∧ ¬ Factorization.IsAtomicDomain S ∧
      (∃ I : Ideal B, I ≠ ⊥ ∧ (I : Set B) ⊆ S) ∧ IsFractionRing S K := by
  obtain ⟨a,I,ha,_,hxI,_,hIhigh,hmon,hsplit,hsparse,havoid⟩ :=
    exists_directed_sparse_source_ideal v B hB H hH hH0 hHtop hidem hHpos
      χ hχ c hscalar x hxH hx0 hxhigh hβ
  have hhigh : ∀ z : A, ∀ d : ℕ →₀ ℕ,
      c < realValuationOrder v (((z:B)*∏ n∈d.support, a n^d n : B):K) →
        (z:B)*∏ n∈d.support, a n^d n ∈ I := by
    intro z d hz
    by_cases hz0 : z=0
    · simp [hz0]
    obtain ⟨u,hu,r,hr⟩ := hfactor z hz0
    let m : B := χ r * ∏ n∈d.support, a n^d n
    have hm0 : m ≠ 0 := mul_ne_zero (hχ r)
      (Finset.prod_ne_zero_iff.mpr fun n _ => pow_ne_zero _ (ha n).2.1)
    have heq : (z:B)*∏ n∈d.support, a n^d n = u*m := by rw [hr]; exact mul_assoc _ _ _
    have horder : realValuationOrder v ((u*m:B):K) = realValuationOrder v m := by
      rw [Subring.coe_mul,realValuationOrder_mul v (Subtype.coe_ne_coe.mpr hu.ne_zero)
        (Subtype.coe_ne_coe.mpr hm0),realValuationOrder_eq_zero_of_isUnit v B hB hu,zero_add]
    rw [heq,horder] at hz
    rw [heq]
    exact I.mul_mem_left u (hmon r d hz)
  have htie := fun r s d e hd he hde => (sparse_prefixes_low_injective
    (fun n => realValuationOrder v (a n)) c (realValuationOrder v x) hsparse r s d e hd he hde).2
  obtain ⟨S,hSloc,hSnot,hIS,hI0,hSfrac⟩ := exists_local_nonatomic_source_ideal_cut
    v B hB A a (fun n => (ha n).2.1) I c hcoeff hhigh htie hc
    (fun n => (ha n).2.2) hIhigh hsplit
    (sparseValueMonoid (fun n => realValuationOrder v (a n)))
    (one_mem_sparseValueMonoid _) (generator_mem_sparseValueMonoid _)
    x hx0 hxI havoid
  exact ⟨S,hSloc,hSnot,⟨I,hI0,hIS⟩,hSfrac⟩

/-- Directed principal idempotent ideals over a literal coefficient field, with no conductor assumption. -/
theorem exists_nonatomic_directed_source_of_field
    (v : Valuation K ℝ≥0) (B : Subring K) [IsLocalRing B] [IsFractionRing B K]
    (hB : ∀ b : B, b ≠ 0 → 0 ≤ realValuationOrder v b)
    (H : Ideal B) (hH : IsDirectedPrincipal H) (hH0 : H ≠ ⊥) (hHtop : H ≠ ⊤)
    (hidem : H*H=H) (hHpos : ∀ b ∈ H, b ≠ 0 → 0 < realValuationOrder v b)
    (A : Subring B) (hA : IsField A) :
    ∃ S : Subring B, IsLocalRing S ∧ ¬ Factorization.IsAtomicDomain S ∧
      (∃ I : Ideal B, I ≠ ⊥ ∧ (I : Set B) ⊆ S) ∧ IsFractionRing S K := by
  let : Field A := hA.toField
  let ν : B → ℝ := fun b => realValuationOrder v b
  have hmul : ∀ y z : B, y ≠ 0 → z ≠ 0 → ν (y*z)=ν y+ν z := by
    intro y z hy hz
    exact realValuationOrder_mul v (Subtype.coe_ne_coe.mpr hy) (Subtype.coe_ne_coe.mpr hz)
  obtain ⟨b,hb,hb0,hbpos,hbsmall⟩ := hH.exists_order_lt hH0 hHtop hidem ν hmul hB hHpos
    (1/2) (by norm_num)
  have hbpow : realValuationOrder v (b^2 : B) = 2*ν b := by
    simpa only [Subring.coe_pow, Nat.cast_ofNat] using realValuationOrder_pow v (b:K) 2
  apply exists_nonatomic_directed_source_of_coefficients v B hB H hH hH0 hHtop hidem hHpos
    A (fun _ => 1) (fun _ => one_ne_zero) _ _ (ν b) hbpos.le _ (b^2)
    (by simpa [pow_two] using H.mul_mem_right b hb) (pow_ne_zero _ hb0) _ _
  · intro z hz
    refine ⟨0,?_⟩
    simpa only [Nat.cast_zero, Subring.subtype_apply] using realValuationOrder_eq_zero_of_isUnit v B hB ((isUnit_iff_ne_zero.mpr hz).map A.subtype)
  · intro z hz
    exact ⟨z,(isUnit_iff_ne_zero.mpr hz).map A.subtype,0,(mul_one _).symm⟩
  · intro r hr
    have hzero : realValuationOrder v (1:K)=0 := by simp [realValuationOrder]
    exact (not_lt_of_ge hbpos.le (hzero ▸ hr)).elim
  · rw [hbpow]; linarith
  · intro r hr
    rw [hbpow] at hr
    have hlt : (r:ℝ)<1 := by linarith
    have hrn : r < 1 := by exact_mod_cast hlt
    have : r=0 := by omega
    subst r
    norm_num at hr
    linarith

/-- Directed principal idempotent ideals over a normalized literal DVR coefficient ring and its specified
uniformizer power in the actual source ideal. -/
theorem exists_nonatomic_directed_source_of_dvr
    (v : Valuation K ℝ≥0) (B : Subring K) [IsLocalRing B] [IsFractionRing B K]
    (hB : ∀ b : B, b ≠ 0 → 0 ≤ realValuationOrder v b)
    (H : Ideal B) (hH : IsDirectedPrincipal H) (hH0 : H ≠ ⊥) (hHtop : H ≠ ⊤)
    (hidem : H*H=H) (hHpos : ∀ b ∈ H, b ≠ 0 → 0 < realValuationOrder v b)
    (A : Subring B) [IsDiscreteValuationRing A] (π : A) (hπ : Irreducible π)
    (hnorm : realValuationOrder v ((π:B):K)=1)
    (e : ℕ) (he : 0<e) (heH : (π:B)^e ∈ H) :
    ∃ S : Subring B, IsLocalRing S ∧ ¬ Factorization.IsAtomicDomain S ∧
      (∃ I : Ideal B, I ≠ ⊥ ∧ (I : Set B) ⊆ S) ∧ IsFractionRing S K := by
  let ν : B → ℝ := fun b => realValuationOrder v b
  have hmul : ∀ y z : B, y ≠ 0 → z ≠ 0 → ν (y*z)=ν y+ν z := by
    intro y z hy hz
    exact realValuationOrder_mul v (Subtype.coe_ne_coe.mpr hy) (Subtype.coe_ne_coe.mpr hz)
  obtain ⟨b,hb,hb0,hbpos,hbsmall⟩ := hH.exists_order_lt hH0 hHtop hidem ν hmul hB hHpos 1 zero_lt_one
  have hπ0 : (π:B) ≠ 0 := Subtype.coe_ne_coe.mpr hπ.ne_zero
  have hπorder (n : ℕ) : ν ((π:B)^n) = n := by
    change realValuationOrder v (((π:B):K)^n)=n
    rw [realValuationOrder_pow,hnorm,mul_one]
  let x : B := (π:B)^e*b
  have hxorder : ν x = e+ν b := by rw [hmul _ _ (pow_ne_zero _ hπ0) hb0,hπorder]
  apply exists_nonatomic_directed_source_of_coefficients v B hB H hH hH0 hHtop hidem hHpos
    A (fun n => (π:B)^n) (fun n => pow_ne_zero _ hπ0) _ _ e (by exact_mod_cast he.le) _ x
    (H.mul_mem_right b heH) (mul_ne_zero (pow_ne_zero _ hπ0) hb0) _ _
  · intro z hz
    obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz hπ
    refine ⟨n,?_⟩
    change ν (((u:A):B)*(π:B)^n)=n
    have hu : IsUnit ((u:A):B) := u.isUnit.map A.subtype
    have huorder : ν ((u:A):B)=0 := realValuationOrder_eq_zero_of_isUnit v B hB hu
    rw [hmul _ _ hu.ne_zero (pow_ne_zero _ hπ0),huorder,hπorder,zero_add]
  · intro z hz
    obtain ⟨n,u,heq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz hπ
    exact ⟨u,u.isUnit.map A.subtype,n,by simpa using congrArg (fun z:A=>(z:B)) heq⟩
  · intro r hr
    change (e:ℝ)<ν ((π:B)^r) at hr
    rw [hπorder] at hr
    have her : e ≤ r := by exact_mod_cast (le_of_lt hr)
    exact H.mem_of_dvd (pow_dvd_pow _ her) heH
  · change (e:ℝ)<ν x
    rw [hxorder]; exact lt_add_of_pos_right _ hbpos
  · intro r hr
    change (r:ℝ)=ν x at hr
    have hbetween : (e:ℝ)<(r:ℝ) ∧ (r:ℝ)<e+1 := by rw [hr,hxorder]; constructor <;> linarith
    have hleft : e<r := by exact_mod_cast hbetween.1
    have hright : r<e+1 := by exact_mod_cast hbetween.2
    omega


/-- Exclusion for an unnormalized coefficient DVR: positive uniformizer order is
normalized internally, preserving the source ring and the specified ideal power. -/
theorem exists_nonatomic_directed_source_of_dvr_positive
    (v : Valuation K ℝ≥0) (B : Subring K) [IsLocalRing B] [IsFractionRing B K]
    (hB : ∀ b : B, b ≠ 0 → 0 ≤ realValuationOrder v b)
    (H : Ideal B) (hH : IsDirectedPrincipal H) (hH0 : H ≠ ⊥) (hHtop : H ≠ ⊤)
    (hidem : H*H=H) (hHpos : ∀ b ∈ H, b ≠ 0 → 0 < realValuationOrder v b)
    (A : Subring B) [IsDiscreteValuationRing A] (π : A) (hπ : Irreducible π)
    (hπpos : 0 < realValuationOrder v ((π:B):K))
    (e : ℕ) (he : 0<e) (heH : (π:B)^e ∈ H) :
    ∃ S : Subring B, IsLocalRing S ∧ ¬ Factorization.IsAtomicDomain S ∧
      (∃ I : Ideal B, I ≠ ⊥ ∧ (I : Set B) ⊆ S) ∧ IsFractionRing S K := by
  let w := normalizeRealValuation v ((π:B):K) hπpos
  have hwB : ∀ b : B, b ≠ 0 → 0 ≤ realValuationOrder w b := by
    intro b hb
    apply (realValuationOrder_nonneg_iff w (Subtype.coe_ne_coe.mpr hb)).mpr
    apply (normalizeRealValuation_le_one_iff _ _ _ _).mpr
    exact (realValuationOrder_nonneg_iff v (Subtype.coe_ne_coe.mpr hb)).mp (hB b hb)
  have hwH : ∀ b ∈ H, b ≠ 0 → 0 < realValuationOrder w b := by
    intro b hb hb0
    exact (realValuationOrder_normalize_pos_iff _ _ _ _).mpr (hHpos b hb hb0)
  exact exists_nonatomic_directed_source_of_dvr w B hwB H hH hH0 hHtop hidem hwH A π hπ
    (realValuationOrder_normalize_self _ _ _) e he heH

/-- A one-dimensional local source supplies the required field/DVR alternative
and the actual uniformizer power in every nonzero proper ideal. -/
theorem exists_nonatomic_directed_source_of_dimensionLE_one
    (v : Valuation K ℝ≥0) (B : Subring K) [IsLocalRing B] [IsFractionRing B K]
    [Ring.KrullDimLE 1 B]
    (hB : ∀ b : B, b ≠ 0 → 0 ≤ realValuationOrder v b)
    (hcenter : ∀ b : B, b ≠ 0 → ¬ IsUnit b → 0 < realValuationOrder v b)
    (H : Ideal B) (hH : IsDirectedPrincipal H) (hH0 : H ≠ ⊥) (hHtop : H ≠ ⊤)
    (hidem : H*H=H) :
    ∃ S : Subring B, IsLocalRing S ∧ ¬ Factorization.IsAtomicDomain S ∧
      (∃ I : Ideal B, I ≠ ⊥ ∧ (I : Set B) ⊆ S) ∧ IsFractionRing S K := by
  have hHpos : ∀ b ∈ H, b ≠ 0 → 0 < realValuationOrder v b := by
    intro b hb hb0
    exact hcenter b hb0 (fun hu => hHtop (H.eq_top_of_isUnit_mem hb hu))
  obtain ⟨A,hA | ⟨hA,hlocal⟩⟩ := exists_field_or_dvr_coefficients B
  · exact exists_nonatomic_directed_source_of_field v B hB H hH hH0 hHtop hidem hHpos A hA
  · let : IsDiscreteValuationRing A := hA
    let : IsLocalHom A.subtype := hlocal
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
    have hπ0 : (π:B) ≠ 0 := Subtype.coe_ne_coe.mpr hπ.ne_zero
    have hπnu : ¬ IsUnit (π:B) := fun hu => hπ.not_isUnit ((isUnit_map_iff A.subtype π).mp hu)
    have hπpos := hcenter π hπ0 hπnu
    have hπrad : (π:B) ∈ H.radical := by
      rw [radical_eq_maximalIdeal_of_nonzero H hH0 hHtop]
      exact hπnu
    obtain ⟨e,heH⟩ := hπrad
    have he : 0<e := by
      by_contra he
      have he0 : e=0 := by omega
      exact hHtop (H.eq_top_iff_one.mpr (by simpa [he0] using heH))
    exact exists_nonatomic_directed_source_of_dvr_positive v B hB H hH hH0 hHtop hidem hHpos
      A π hπ hπpos e he heH

/-- A local domain with one-dimensional Prüfer normalization has an actual
real valuation dominating it, with no finite branch-count hypothesis. -/
theorem exists_dominating_realValuation_of_pruefer_normalization
    (C : Subring K) [IsLocalRing C] [IsFractionRing C K]
    [Ring.KrullDimLE 1 (integralClosure C K)]
    (hpruefer : IsPrueferDomain (integralClosure C K)) (hfield : ¬ IsField C) :
    ∃ v : Valuation K ℝ≥0,
      (∀ b : C, b ≠ 0 → 0 ≤ realValuationOrder v b) ∧
      ∀ b : C, b ≠ 0 → ¬ IsUnit b → 0 < realValuationOrder v b := by
  classical
  let B := (integralClosure C K).toSubring
  let : Algebra C B := inferInstanceAs (Algebra C (integralClosure C K))
  let : IsScalarTower C B K := inferInstanceAs (IsScalarTower C (integralClosure C K) K)
  let : Algebra.IsIntegral C B := inferInstanceAs (Algebra.IsIntegral C (integralClosure C K))
  let : IsFractionRing B K := normalization_isFractionRing C K
  have hCB : C ≤ B := by
    intro x hx
    exact (integralClosure C K).algebraMap_mem ⟨x,hx⟩
  have hinj : Function.Injective (algebraMap C B) := by
    intro x y h
    apply IsFractionRing.injective C K
    rw [IsScalarTower.algebraMap_apply C B K x,IsScalarTower.algebraMap_apply C B K y,h]
  have hfieldB : ¬ IsField B := fun hb => hfield (isField_of_isIntegral_of_isField hinj hb)
  let P : MaximalSpectrum B := Classical.choice inferInstance
  let v := prueferMaximalRealValuation B hpruefer hfieldB P
  have hcenter : P.asIdeal.comap (Subring.inclusion hCB) = IsLocalRing.maximalIdeal C := by
    have hmax : (P.asIdeal.comap (algebraMap C B)).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal P.asIdeal
    exact IsLocalRing.eq_maximalIdeal hmax
  refine ⟨v,?_,?_⟩
  · intro b hb
    apply (realValuationOrder_nonneg_iff v (Subtype.coe_ne_coe.mpr hb)).mpr
    exact (mem_pruefer_iff_realValuations_le_one B hpruefer hfieldB b).mp (hCB b.property) P
  · intro b hb hnu
    apply (realValuationOrder_pos_iff v (Subtype.coe_ne_coe.mpr hb)).mpr
    apply (prueferMaximalRealValuation_lt_one_iff B hpruefer hfieldB P (Subring.inclusion hCB b)).mpr
    change b ∈ P.asIdeal.comap (Subring.inclusion hCB)
    rw [hcenter]
    exact hnu


/-- Common-ideal atomicity excludes directed-principal idempotent ideals in a
one-dimensional local source with actual Prüfer normalization. -/
theorem no_directedPrincipal_idempotent_of_commonIdeal_atomicity
    (C : Subring K) [IsLocalRing C] [IsFractionRing C K]
    [Ring.KrullDimLE 1 C] [Ring.KrullDimLE 1 (integralClosure C K)]
    (hpruefer : IsPrueferDomain (integralClosure C K))
    (hatomic : ∀ S : Subring C, (∃ I : Ideal C, I ≠ ⊥ ∧ (I : Set C) ⊆ S) →
      Factorization.IsAtomicDomain S)
    (H : Ideal C) (hH0 : H ≠ ⊥) (hHtop : H ≠ ⊤) (hH : IsDirectedPrincipal H) : H*H≠H := by
  intro hidem
  by_cases hfield : IsField C
  · let : Field C := hfield.toField
    obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH0
    exact hHtop (H.eq_top_of_isUnit_mem hx (isUnit_iff_ne_zero.mpr hx0))
  obtain ⟨v,hv,hcenter⟩ := exists_dominating_realValuation_of_pruefer_normalization C hpruefer hfield
  obtain ⟨S,_,hSnot,hI,_⟩ := exists_nonatomic_directed_source_of_dimensionLE_one
    v C hv hcenter H hH hH0 hHtop hidem
  exact hSnot (hatomic S hI)

/-- Exclusion of directed principal idempotent ideals at the literal embedded maximal localization.
No hereditary atomicity of the localization is used. -/
theorem semilocal_no_directedPrincipal_idempotent_embedded
    (D : Type*) [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    (K : Type*) [Field K] [Algebra D K] [IsFractionRing D K]
    (hD : Factorization.IsHereditarilyAtomic D) (M : MaximalSpectrum D) :
    let T := Localization.subalgebra.ofField K M.asIdeal.primeCompl
      M.asIdeal.primeCompl_le_nonZeroDivisors
    ∀ I : Ideal T, I ≠ ⊥ → I ≠ ⊤ → IsDirectedPrincipal I → I*I≠I := by
  let T := Localization.subalgebra.ofField K M.asIdeal.primeCompl
    M.asIdeal.primeCompl_le_nonZeroDivisors
  let C := T.toSubring
  let : Algebra D C := inferInstanceAs (Algebra D T)
  let : IsScalarTower D C K := inferInstanceAs (IsScalarTower D T K)
  let : IsLocalization M.asIdeal.primeCompl C := inferInstanceAs (IsLocalization M.asIdeal.primeCompl T)
  let : IsFractionRing C K := inferInstanceAs (IsFractionRing T K)
  let : IsLocalRing C := IsLocalization.AtPrime.isLocalRing C M.asIdeal
  let : Ring.KrullDimLE 1 D := semilocal_dimensionLE_one hD
  let : Ring.KrullDimLE 1 C := by
    apply Ring.krullDimLE_iff.mpr
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height M.asIdeal]
    exact Ideal.height_le_ringKrullDim_of_isPrime.trans
      (Ring.krullDimLE_iff.mp inferInstance)
  let U := (integralClosure C K).toSubring
  let : IsFractionRing U K := normalization_isFractionRing C K
  let : IsIntegrallyClosed U :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mpr inferInstance
  have hDU : ∀ d : D, algebraMap D K d ∈ U := by
    intro d
    change algebraMap D K d ∈ integralClosure C K
    have hd := (integralClosure C K).algebraMap_mem (algebraMap D C d)
    simpa only [← IsScalarTower.algebraMap_apply] using hd
  have hstructure := semilocal_integrallyClosed_overring_structure hD K U hDU
  let : Ring.KrullDimLE 1 (integralClosure C K) := hstructure.2
  apply no_directedPrincipal_idempotent_of_commonIdeal_atomicity C hstructure.1
  intro S hS
  obtain ⟨I,hI0,hIS⟩ := hS
  exact semilocal_atomic_of_commonIdeal_localization hD M.asIdeal.primeCompl K S I hI0 hIS

/-- The exact exclusion for any actual maximal-localization model. -/
theorem semilocal_no_directedPrincipal_idempotent_localization
    {D : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    (hD : Factorization.IsHereditarilyAtomic D) (M : MaximalSpectrum D)
    (T : Type*) [CommRing T] [IsDomain T] [Algebra D T]
    [IsLocalization M.asIdeal.primeCompl T]
    (I : Ideal T) (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) (hI : IsDirectedPrincipal I) : I*I≠I := by
  intro hidem
  let K := FractionRing D
  let U := Localization.subalgebra.ofField K M.asIdeal.primeCompl
    M.asIdeal.primeCompl_le_nonZeroDivisors
  let e : T ≃+* U := (IsLocalization.algEquiv M.asIdeal.primeCompl T U).toRingEquiv
  obtain ⟨a,ha,_⟩ := exists_squareDivisibleSequence_of_directedPrincipal_idempotent
    hI0 hItop hI hidem
  have hb : IsSquareDivisibleSequence (fun n => e (a n)) := by
    constructor
    · intro n hz
      exact ha.ne_zero n (e.injective (hz.trans e.map_zero.symm))
    · intro n hu
      exact ha.not_isUnit n ((MulEquiv.isUnit_map e.toMulEquiv).mp hu)
    · intro n
      change e.toRingHom (a (n+1))^2 ∣ e.toRingHom (a n)
      simpa only [map_pow] using map_dvd e.toRingHom (ha.square_dvd n)
  obtain ⟨hJ0,hJtop,hJ,hJidem⟩ := squareSequenceIdeal_properties (fun n => e (a n)) hb
  exact semilocal_no_directedPrincipal_idempotent_embedded D K hD M
    (squareSequenceIdeal (fun n => e (a n)) hb) hJ0 hJtop hJ hJidem

/-- The canonical prime-localization spelling for a maximal ideal. -/
theorem semilocal_no_directedPrincipal_idempotent_atPrime
    {D : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    (hD : Factorization.IsHereditarilyAtomic D) (M : MaximalSpectrum D)
    (I : Ideal (Localization.AtPrime M.asIdeal))
    (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) (hI : IsDirectedPrincipal I) : I*I≠I :=
  semilocal_no_directedPrincipal_idempotent_localization hD M _ I hI0 hItop hI

end HereditaryAtomicity

import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorPoint
import HereditaryAtomicity.AffinePerfection.AffineOrderDetection
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointProtectedChart
import HereditaryAtomicity.PrimeCounterexample.MixedNormality

/-! # Normality on the protected locus of the marked ordinary algebra

Every ratio-zero divisor contracts to a zero of the marked power
generator. A reduced pullback of its contracted prime implies that the
old uniformizer generates the upstairs maximal ideal. This proves the
height-one local ring is a DVR without assuming the successor is normal.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointNormal

open AffinePerfection Polynomial IdealEndpointGluing
open scoped Polynomial nonZeroDivisors

variable {A B : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]

/-- A reduced primed divisor under a height-one point in a finite domain
extension makes the upstairs localization a DVR. -/
theorem dvr_of_reduced_pullback (Q : HeightOnePoint B)
    (hred : ((Q.val.asIdeal.under A).map (algebraMap A B)).IsRadical) :
    IsDiscreteValuationRing (Localization.AtPrime Q.val.asIdeal) := by
  let : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  let P := IdealEndpointDivisorPoint.contraction A Q
  let V := Localization.AtPrime P.val.asIdeal
  let T := Localization.AtPrime Q.val.asIdeal
  let : IsDiscreteValuationRing V := heightOneLocalization_isDiscreteValuationRing P
  let f := algebraMap A B
  let g := algebraMap B T
  let j := Localization.localRingHom P.val.asIdeal Q.val.asIdeal f rfl
  let I := (P.val.asIdeal.map f).map g
  have hI : I.IsRadical := by
    rw [← Ideal.radical_eq_iff]
    change ((P.val.asIdeal.map f).map g).radical = _
    rw [← IsLocalization.map_radical Q.val.asIdeal.primeCompl T, show (P.val.asIdeal.map f).radical = _ from hred.radical]
    rfl
  have hI₀ : I ≠ ⊥ := by
    have hg : Function.Injective g := IsLocalization.injective T Q.val.asIdeal.primeCompl_le_nonZeroDivisors
    have hP₀ : P.val.asIdeal.map f ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective (f := f)
      (FaithfulSMul.algebraMap_injective A B)).not.mpr (Ideal.ne_bot_of_height_eq_one P.property)
    exact (Ideal.map_eq_bot_iff_of_injective (f := g) hg).not.mpr hP₀
  have hle : I ≤ IsLocalRing.maximalIdeal T := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr (le_refl (Q.val.asIdeal.under A)))
  have hdim : ringKrullDim T = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q.val.asIdeal T, Q.property]
    rfl
  let : Ring.KrullDimLE 1 T := Ring.krullDimLE_iff.mpr hdim.le
  have heq : I = IsLocalRing.maximalIdeal T := by
    apply le_antisymm hle
    rw [← hI.radical, Ideal.radical_eq_sInf]
    apply le_sInf
    rintro L ⟨hIL,hL⟩
    rw [IsLocalRing.eq_maximalIdeal (hL.isMaximal_of_ne_bot (fun h => hI₀ (le_bot_iff.mp (h ▸ hIL))))]
  have hmap : I = (IsLocalRing.maximalIdeal V).map j := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
    change (P.val.asIdeal.map f).map g = _
    rw [Ideal.map_map]
    congr 1
    exact RingHom.ext fun a => (Localization.localRingHom_to_map P.val.asIdeal Q.val.asIdeal f rfl a).symm
  have hnf : ¬ IsField T := fun h => one_ne_zero (hdim.symm.trans (ringKrullDim_eq_zero_of_isField h))
  apply ((IsDiscreteValuationRing.TFAE T hnf).out 1 5).mpr
  rw [← heq, hmap]
  exact Submodule.IsPrincipal.map_ringHom j inferInstance

/-- The defining equation forces every ratio zero to lie above a zero
of H, even on a common-zero chart. -/
theorem generator_mem_of_ratio_mem {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    (J : Ideal A) {y : E} {H W : A} {F : A[X]} {m n q : ℕ}
    (hm : 0 < m) (he : aeval y (eliminant H W F m n q) = 0)
    (Q : PrimeSpectrum (extension J y)) (hy : ratio J y ∈ Q.asIdeal) :
    H ∈ Q.asIdeal.under A := by
  let r := ratio J y
  have hB : aeval r (eliminant H W F m n q) = 0 := by
    apply Subtype.ext
    exact (aeval_algHom_apply (extension J y).val r _).symm.trans he
  let π := Ideal.Quotient.mk Q.asIdeal
  have hr : π r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  unfold eliminant at hB
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at hB
  have h := congrArg π hB
  simp only [map_add,map_mul,map_pow,hr,zero_pow hm.ne',zero_pow (by omega : m+n ≠ 0),
    zero_mul,zero_add,map_zero] at h
  change algebraMap A (extension J y) H ∈ Q.asIdeal
  exact Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero h)

/-- On a finite flat stage over a Noetherian UFD, only the height-one
localizations where the ratio is nonzero remain for the cubic choice. -/
theorem normal_of_protected_and_nonzero_ratio {E S : Type*} [Field E] [Algebra A E]
    [CommRing S] [IsDomain S] [IsNoetherianRing S] [UniqueFactorizationMonoid S]
    (J : Ideal A) {y : E} [Module.Finite A (extension J y)] [FaithfulSMul A (extension J y)]
    [Algebra S (extension J y)] [Algebra.IsIntegral S (extension J y)] [Module.Flat S (extension J y)]
    {H W : A} {F : A[X]} {m n q : ℕ} (hm : 0 < m) (he : aeval y (eliminant H W F m n q) = 0)
    (hred : ∀ P : HeightOnePoint A, H ∈ P.val.asIdeal →
      (P.val.asIdeal.map (algebraMap A (extension J y))).IsRadical)
    (hopen : ∀ Q : PrimeSpectrum (extension J y), Q.asIdeal.height = 1 → ratio J y ∉ Q.asIdeal →
      IsIntegrallyClosed (Localization.AtPrime Q.asIdeal)) :
    IsIntegrallyClosed (extension J y) := by
  apply MixedNormality.isIntegrallyClosed_of_integral_flat_over_ufd S (extension J y)
  intro Q hQ
  by_cases hy : ratio J y ∈ Q.asIdeal
  · let P := IdealEndpointDivisorPoint.contraction A ⟨Q,hQ⟩
    let := dvr_of_reduced_pullback (A := A) ⟨Q,hQ⟩ (hred P (generator_mem_of_ratio_mem J hm he Q hy))
    infer_instance
  · exact hopen Q hQ hy

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointNormal

import HereditaryAtomicity.PrimeCounterexample.NonnormalSaturationTransfer
import HereditaryAtomicity.PrimeCounterexample.NonnormalPoweredOrder

/-! # Marked local normality on the chosen ordinary coordinates -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial

/-- A normalized ordinary presentation on the same two field coordinates
is the entire affine normalization. Its input denominators are regular
at every marked prime of the raw successor. -/
theorem ordinary_marked_stalks_of_normalized_presentation {k K E : Type*} [Field k] [Field K] [Field E]
    [Algebra k[X] K] [Algebra k[X] E] [Algebra K E] [IsScalarTower k[X] K E]
    (A : Subalgebra k[X] K) [Module.Finite k[X] A] [IsFractionRing A K]
    (mark : ∀ M : MaximalSpectrum A,algebraMap k[X] A X ∈ M.asIdeal →
      IsIntegrallyClosed (LocalSubring.ofPrime A.toSubring M.asIdeal).toSubring)
    (B : Subalgebra k[X] K) [Module.Finite k[X] B] (x y : E)
    (R : Subalgebra A E) [Module.Finite A R] [IsFractionRing R E] (hx : x ∈ R) (hy : y ∈ R)
    [Module.Finite B (Algebra.adjoin B ({x,y} : Set E))]
    [IsIntegrallyClosed (Algebra.adjoin B ({x,y} : Set E))]
    [IsFractionRing (Algebra.adjoin B ({x,y} : Set E)) E] [FaithfulSMul k[X] E] :
    let W := R.restrictScalars k[X]
    (Algebra.adjoin B ({x,y} : Set E)).restrictScalars k[X] = integralClosure k[X] E ∧
      (∀ M : MaximalSpectrum W, algebraMap k[X] W X ∈ M.asIdeal →
        (integralClosure k[X] E).toSubring≤(LocalSubring.ofPrime W.toSubring M.asIdeal).toSubring) ∧
      ∀ M : MaximalSpectrum W, algebraMap k[X] W X ∈ M.asIdeal →
        IsIntegrallyClosed (LocalSubring.ofPrime W.toSubring M.asIdeal).toSubring := by
  let N := integralClosure k[X] E
  let C := Algebra.adjoin B ({x,y} : Set E)
  let W := R.restrictScalars k[X]
  let : Module.Finite k[X] C := Module.Finite.trans B C
  let : Module.Finite k[X] R := Module.Finite.trans A R
  have hc : C.restrictScalars k[X]=N := by
    ext a
    refine ⟨fun h => (Algebra.IsIntegral.isIntegral (⟨a,h⟩ : C)).map (C.val.restrictScalars k[X]),fun h => ?_⟩
    obtain ⟨b,hb⟩ := (isIntegrallyClosed_iff E).mp (inferInstance : IsIntegrallyClosed C)
      ((show IsIntegral k[X] a from h).tower_top (A := C))
    exact hb ▸ b.property
  have hreg (M : MaximalSpectrum W) (hz : algebraMap k[X] W X ∈ M.asIdeal) :
      N.toSubring≤(LocalSubring.ofPrime W.toSubring M.asIdeal).toSubring := by
    let i : A →+* W := algebraMap A R
    let P := M.asIdeal.comap i
    have hi : i.IsIntegral := (algebraMap_isIntegral_iff (R := A) (A := R)).mpr inferInstance
    let : P.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal i hi M.asIdeal
    have hzp : algebraMap k[X] A X ∈ P := by
      change (algebraMap A R) (algebraMap k[X] A X) ∈ M.asIdeal
      rw [← IsScalarTower.algebraMap_apply k[X] A R]
      exact hz
    let V := (LocalSubring.ofPrime A.toSubring P).toSubring
    let U := (LocalSubring.ofPrime W.toSubring M.asIdeal).toSubring
    let : IsIntegrallyClosed V := mark ⟨P,inferInstance⟩ hzp
    let : IsFractionRing A.toSubring K := (inferInstance : IsFractionRing A K)
    let : IsFractionRing V K := isFractionRing_of_subring_le A.toSubring V (LocalSubring.le_ofPrime ..)
    let : Algebra k[X] V := ((algebraMap A.toSubring V).comp (algebraMap k[X] A)).toAlgebra
    let : IsScalarTower k[X] V K := .of_algebraMap_eq fun _ => rfl
    have hB (b : B) : algebraMap B E b ∈ U := by
      have hi : IsIntegral k[X] (b:K) := (Algebra.IsIntegral.isIntegral b).map B.val
      obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed V) hi.tower_top
      change (a:K)=(b:K) at ha
      obtain ⟨s,hs,hsb⟩ := (mem_stalk_iff A.toSubring P).mp (ha ▸ a.property)
      apply (mem_stalk_iff W.toSubring M.asIdeal).mpr
      refine ⟨i s,hs,?_⟩
      change (algebraMap K E (s:K))*(algebraMap K E (b:K)) ∈ R
      rw [←map_mul]
      exact R.algebraMap_mem (⟨(s:K)*(b:K),hsb⟩ : A)
    let U' : Subalgebra B E := { U with algebraMap_mem' := hB }
    rw [← hc]
    change C≤U'
    exact Algebra.adjoin_le (by
      rintro _ (rfl|h)
      · exact LocalSubring.le_ofPrime W.toSubring M.asIdeal hx
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact LocalSubring.le_ofPrime W.toSubring M.asIdeal hy)
  let : IsFractionRing W.toSubring E := (inferInstance : IsFractionRing R E)
  let : IsFractionRing W E := (inferInstance : IsFractionRing R E)
  let : Module.Finite k[X] W := (inferInstance : Module.Finite k[X] R)
  let : FaithfulSMul k[X] W := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ h => FaithfulSMul.algebraMap_injective k[X] E (congrArg Subtype.val h))
  let : Module.Finite k[X] N := hc ▸ (inferInstance : Module.Finite k[X] C)
  let : IsIntegrallyClosed N := hc ▸ (inferInstance : IsIntegrallyClosed C)
  have hWN : W≤N := fun a ha => (Algebra.IsIntegral.isIntegral (⟨a,ha⟩ : W)).map W.val
  have hsat := partialOrder_eq_of_marked_local_normality W N hWN hreg
  refine ⟨hc,hreg,?_⟩
  have hnormal := partialOrder_normal_over_seed W N
  rw [hsat] at hnormal
  exact hnormal

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

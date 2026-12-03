import HereditaryAtomicity.PrimeCounterexample.CommonDivisorPartialNormalization
import HereditaryAtomicity.PrimeCounterexample.NonnormalPureCoordinate
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinarySeedRadical

/-! # Preparing a pure successor directly on a partially normalized cover -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial WithZero

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p)[X] K]
local notation "k" => ZMod p

/-- Every marked maximal ideal of the partially normalized order gives
a DVR in the ordinary localization model, without a distinguished choice
of prime in the full affine normalization. -/
theorem partialOrder_localization_dvr (A B : Subalgebra k[X] K)
    [FaithfulSMul k[X] A] [IsFractionRing A K] [Algebra.IsAlgebraic k[X] A]
    [Module.Finite k[X] B] [IsDedekindDomain B] (zB : algebraMap k[X] B X≠0)
    (P : Ideal (partialOrder A B)) [P.IsMaximal]
    (hz : algebraMap k[X] (partialOrder A B) X ∈ P) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  let C := partialOrder A B
  let inc := Subalgebra.inclusion (partialOrder_le_normalization A B)
  let : Algebra C B := inc.toRingHom.toAlgebra
  let : IsScalarTower k[X] C B := .of_algebraMap_eq fun _ => rfl
  let : Algebra.IsIntegral C B := Algebra.IsIntegral.tower_top (R := k[X])
  let : FaithfulSMul C B := (faithfulSMul_iff_algebraMap_injective C B).mpr
    (Subalgebra.inclusion_injective _)
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) P
  have hmem : algebraMap k[X] B X ∈ Q := by
    change algebraMap k[X] C X ∈ Q.under C
    rwa [← Q.over_def P]
  have hQ₀ : Q≠⊥ := fun h => zB (show algebraMap k[X] B X ∈ (⊥ : Ideal B) from h ▸ hmem)
  let : IsDiscreteValuationRing (LocalSubring.ofPrime C.toSubring P).toSubring :=
    partialOrder_dvr_over_seed A B Q hQ₀ P (Q.over_def P) hz
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (LocalSubring.ofPrimeEquiv C.toSubring P).symm

/-- The next pure step can prescribe simple jets at *every* branch above
the seed zero of the previous cover, as well as a high prime-to-p pole
and a high weight which is a unit simultaneously at all these branches. -/
theorem exists_pure_jets_after_partial_cover (A B : Subalgebra k[X] K) (hAB : A≤B)
    [FaithfulSMul k[X] A] [IsFractionRing A K] [Algebra.IsAlgebraic k[X] A]
    [Module.Finite k[X] B] [IsDedekindDomain B]
    (v : Valuation K ℤᵐ⁰) (hv : Function.Surjective v)
    (hpos : ∀ x : B, x≠0 → 0≤(v (x : K)).log) (hz : 0<(v (algebraMap k[X] K X)).log)
    (cutoff : ℤ) :
    let C := partialOrder A B
    ∃ w b : C, cutoff<(v (w : K)).log ∧ ¬(p : ℤ) ∣ (v (w : K)).log ∧
      cutoff<(v (b : K)).log ∧ algebraMap k[X] C X ∣ b-1 ∧
      ∀ (P : Ideal C) [P.IsMaximal], algebraMap k[X] C X ∈ P →
        Prime (algebraMap C (Localization.AtPrime P) w) ∧
        IsUnit (algebraMap C (Localization.AtPrime P) b) := by
  classical
  let C := partialOrder A B
  let z := algebraMap k[X] C X
  let : IsFractionRing A.toSubring K := (inferInstance : IsFractionRing A K)
  let : IsFractionRing C K := isFractionRing_of_subring_le A.toSubring C.toSubring (raw_le_partialOrder hAB)
  let : Module.Finite k[X] C := finite_partialOrder A B
  have hzC : 0<(v (algebraMap C K z)).log := hz
  have hz₀ : z≠0 := fun h => by simp [h] at hzC
  have hzB : algebraMap k[X] B X≠0 := fun h => hz.ne' (by
    rw [IsScalarTower.algebraMap_apply k[X] B K,h,map_zero,map_zero,WithZero.log_zero])
  let ι := {P : Ideal C // P.IsMaximal ∧ z ∈ P}
  have hfin : {P : Ideal C | P.IsMaximal ∧ z ∈ P}.Finite :=
    (CurveSeed.finite_pointsOverDegreeLE p C 1).subset fun P h => by
      let := h.1
      exact CurveSchedule.mem_pointsOverDegreeLE_of_seed_zero P h.2 0
  let : Finite ι := hfin
  let q : ι → Ideal C := Subtype.val
  let (i : ι) : (q i).IsMaximal := i.property.1
  let (i : ι) : IsDiscreteValuationRing (Localization.AtPrime (q i)) :=
    partialOrder_localization_dvr A B hzB (q i) i.property.2
  obtain ⟨w,hw,hcop,hsimple⟩ := exists_pure_coordinate_with_marked_jets (A := C) p (Fact.out : p.Prime) v hv
    (fun x hx => hpos (⟨_,partialOrder_le_normalization A B x.property⟩ : B) (fun h => hx (Subtype.ext (congrArg (fun b : B => (b:K)) h))))
    q Subtype.val_injective z hz₀ (fun i => i.property.2) cutoff
  obtain ⟨b,hb,hzb,hunit⟩ := exists_pure_weight v z hzC cutoff
  exact ⟨w,b,hw,hcop,hb,hzb,fun P hP hzP => ⟨hsimple ⟨P,hP,hzP⟩,hunit P hzP⟩⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

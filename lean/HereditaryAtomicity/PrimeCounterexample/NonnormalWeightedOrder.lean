import HereditaryAtomicity.PrimeCounterexample.NonnormalPureMarkedStalk
import HereditaryAtomicity.PrimeCounterexample.NonnormalPoweredOrder
import HereditaryAtomicity.PrimeCounterexample.NonnormalPureGap

/-! # The single weighted coordinate as a finite marked-normal affine ring -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField

/-- Globally only the weighted root is adjoined. Above the seed zero
its actual stalks are already normal. -/
theorem weighted_order_of_marked_root {k K Ω : Type*} [Field k] [Field K] [Field Ω]
    [Algebra k[X] K] [Algebra k[X] Ω] [Algebra K Ω] [IsScalarTower k[X] K Ω]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (d : ℕ) (A : Subalgebra k[X] K)
    [Module.Finite k[X] A] [IsFractionRing A K] (w b : A) (hb : b≠0)
    (u : Ω) (hu : u^(p^d)=algebraMap K Ω (w:K))
    [FaithfulSMul k[X] K⟮u⟯] [Module.Finite k[X] (integralClosure k[X] K⟮u⟯)]
    (hjets : ∀ (P : Ideal A) [P.IsMaximal],algebraMap k[X] A X ∈ P →
      IsDiscreteValuationRing (LocalSubring.ofPrime A.toSubring P).toSubring ∧
        Prime (algebraMap A (Localization.AtPrime P) w) ∧ IsUnit (algebraMap A (Localization.AtPrime P) b)) :
    let E := K⟮u⟯
    let U := algebraMap K E (b:K)*AdjoinSimple.gen K u
    let W := (Algebra.adjoin A {U}).restrictScalars k[X]
    Module.Finite k[X] W ∧ IsFractionRing W E ∧
      ∀ M : MaximalSpectrum W, algebraMap k[X] W X ∈ M.asIdeal →
        IsIntegrallyClosed (LocalSubring.ofPrime W.toSubring M.asIdeal).toSubring := by
  let E := K⟮u⟯
  let x := AdjoinSimple.gen K u
  let U := algebraMap K E (b:K)*x
  let R := Algebra.adjoin A {U}
  let W := R.restrictScalars k[X]
  let N := integralClosure k[X] E
  have hx : x^(p^d)=algebraMap K E (w:K) := Subtype.ext hu
  have hU : U^(p^d)=algebraMap A E (b^(p^d)*w) := by
    rw [show U=algebraMap K E (b:K)*x from rfl,mul_pow,hx,map_mul,map_pow]
    rfl
  let : Module.Finite A R := Algebra.finite_adjoin_simple_of_isIntegral
    ((hU.symm ▸ isIntegral_algebraMap).of_pow (pow_pos hp.out.pos _))
  let : Module.Finite k[X] R := Module.Finite.trans A R
  let : Module.Finite k[X] W := (inferInstance : Module.Finite k[X] R)
  have hgen : K⟮U,U⟯=⊤ := by
    rw [Set.pair_eq_singleton,show U=x*algebraMap K E (b:K) from mul_comm ..,
      IntermediateField.adjoin_simple_mul_algebraMap (F := K) x (b:K) (fun h => hb (Subtype.ext h))]
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map,Set.image_singleton,← AlgHom.fieldRange_eq_map,fieldRange_val]
    rfl
  have hr := fractionRing_of_two_coordinates (A := A) (K := K) U U hgen
  rw [Set.pair_eq_singleton] at hr
  let : IsFractionRing W E := hr
  let : IsFractionRing W.toSubring E := hr
  have hWN : W≤N := fun t ht => (Algebra.IsIntegral.isIntegral (⟨t,ht⟩ : W)).map W.val
  let : IsFractionRing N E := isFractionRing_of_subring_le W.toSubring N.toSubring hWN
  let : IsIntegrallyClosed N := (isIntegrallyClosed_iff E).mpr fun {x} hx =>
    ⟨⟨x,isIntegral_trans (R := k[X]) _ hx⟩,rfl⟩
  let : FaithfulSMul k[X] W := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ eq => FaithfulSMul.algebraMap_injective k[X] E (congrArg Subtype.val eq))
  have hW : partialOrder W N=W := by
    apply partialOrder_eq_of_marked_local_normality W N hWN
    intro M hz q hq
    let i : A →+* W := algebraMap A R
    let P := M.asIdeal.comap i
    have hi : i.IsIntegral := (algebraMap_isIntegral_iff (R := A) (A := R)).mpr inferInstance
    let : P.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal i hi M.asIdeal
    have hzP : algebraMap k[X] A X ∈ P := by
      change (algebraMap A R) (algebraMap k[X] A X) ∈ M.asIdeal
      rw [← IsScalarTower.algebraMap_apply k[X] A R]
      exact hz
    obtain ⟨dvr,hw,hb'⟩ := hjets P hzP
    let : IsDiscreteValuationRing (LocalSubring.ofPrime A.toSubring P).toSubring := dvr
    let l := LocalSubring.ofPrimeEquiv A.toSubring P
    have hw' : Prime (algebraMap A.toSubring (LocalSubring.ofPrime A.toSubring P).toSubring w) :=
      (congrArg Prime (l.commutes (w : A.toSubring))).mp ((MulEquiv.prime_iff l).mpr hw)
    have hb'' : IsUnit (algebraMap A.toSubring (LocalSubring.ofPrime A.toSubring P).toSubring b) :=
      (congrArg IsUnit (l.commutes (b : A.toSubring))).mp (hb'.map l)
    let : IsFractionRing A.toSubring K := (inferInstance : IsFractionRing A K)
    let : Algebra k[X] A.toSubring := (inferInstance : Algebra k[X] A)
    let : IsScalarTower k[X] A.toSubring E := (inferInstance : IsScalarTower k[X] A E)
    exact normalized_elements_in_weighted_pure_stalk p d A.toSubring w b u hu W.toSubring i (fun _ => rfl)
      P M.asIdeal rfl hw' hb'' (Algebra.subset_adjoin (Set.mem_singleton U)) q
      ((show IsIntegral k[X] q from hq).tower_top)
  refine ⟨inferInstance,hr,?_⟩
  have hnormal := partialOrder_normal_over_seed W N
  rw [hW] at hnormal
  exact hnormal

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

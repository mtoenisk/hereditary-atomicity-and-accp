import HereditaryAtomicity.PrimeCounterexample.NonnormalChosenOrdinary
import HereditaryAtomicity.PrimeCounterexample.NonnormalOrdinaryMarkedOrder
import HereditaryAtomicity.PrimeCounterexample.SmoothCurve

/-! # The raw and normalized ordinary rings on the very same chosen pair -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation
open scoped Polynomial IntermediateField

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two-coordinate models on the raw and normalized inputs both
embed in the chosen field, their marked stalks agree, and the latter
model is its actual affine normalization. -/
theorem realized_ordinary_orders {p : ℕ} [Fact p.Prime] {K E : Type*} [Field K] [Field E]
    [Algebra (ZMod p)[X] K] [Algebra (ZMod p)[X] E] [Algebra K E] [IsScalarTower (ZMod p)[X] K E]
    [FaithfulSMul (ZMod p)[X] E]
    (A B : Subalgebra (ZMod p)[X] K) [Module.Finite (ZMod p)[X] A] [IsFractionRing A K]
    [Algebra A B] [IsScalarTower A B K] [Module.Finite (ZMod p)[X] B] [IsFractionRing B K]
    [Algebra (ZMod p) B]
    (mark : ∀ M : MaximalSpectrum A,algebraMap (ZMod p)[X] A X ∈ M.asIdeal →
      IsIntegrallyClosed (LocalSubring.ofPrime A.toSubring M.asIdeal).toSubring)
    (e : A) (F : A[X]) {m n : ℕ} (he : e≠0) (hm : 0<m) (hF : F.natDegree<n)
    (smooth : Algebra.Smooth (ZMod p) (Ring (algebraMap A B e) 0 (F.map (algebraMap A B)) m n))
    (hir : Irreducible ((ratioEliminant e 0 F m n).map (algebraMap A K)))
    (x y : E) (hxy : x*y=algebraMap A E e) (hrel : x^m+y^n+aeval y F=0) (hgen : K⟮x,y⟯=⊤) :
    let R := Algebra.adjoin A ({x,y} : Set E)
    let W := R.restrictScalars (ZMod p)[X]
    let C := Algebra.adjoin B ({x,y} : Set E)
    ∃ j : Ring e 0 F m n ≃ₐ[A] R,
      (j (endpoint e 0 F m n):E)=x ∧ (j (ratio e 0 F m n):E)=y ∧
      Module.Finite (ZMod p)[X] W ∧ IsFractionRing W E ∧
      (∀ t : K,algebraMap K E t ∈ W ↔ t ∈ A) ∧
      (∀ M : MaximalSpectrum W,algebraMap (ZMod p)[X] W X ∈ M.asIdeal →
        IsIntegrallyClosed (LocalSubring.ofPrime W.toSubring M.asIdeal).toSubring) ∧
      C.restrictScalars (ZMod p)[X]=integralClosure (ZMod p)[X] E ∧
      ∃ J : Ring (algebraMap A B e) 0 (F.map (algebraMap A B)) m n ≃ₐ[B] C,
        (J (endpoint (algebraMap A B e) 0 (F.map (algebraMap A B)) m n):E)=x ∧
        (J (ratio (algebraMap A B e) 0 (F.map (algebraMap A B)) m n):E)=y := by
  let k := ZMod p
  let R := Algebra.adjoin A ({x,y} : Set E)
  let C := Algebra.adjoin B ({x,y} : Set E)
  let j := algebraMap A B
  let S := Ring (j e) 0 (F.map j) m n
  let : IsScalarTower A B E := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A K E,IsScalarTower.algebraMap_apply B K E,← IsScalarTower.algebraMap_apply A B K]
  have heB : j e≠0 := fun h => he ((IsFractionRing.injective A K) (by
    calc
      algebraMap A K e = algebraMap B K (j e) := IsScalarTower.algebraMap_apply A B K e
      _ = 0 := by rw [h,map_zero]
      _ = algebraMap A K 0 := (map_zero _).symm))
  have hF' : (F.map j).natDegree<n := natDegree_map_le.trans_lt hF
  have hirB : Irreducible ((ratioEliminant (j e) 0 (F.map j) m n).map (algebraMap B K)) := by
    have eq : ratioEliminant (j e) 0 (F.map j) m n=(ratioEliminant e 0 F m n).map j := by
      rw [CurveFirstStep.map_ratioEliminant,map_zero]
    rwa [eq,Polynomial.map_map,← IsScalarTower.algebraMap_eq A B K]
  let : IsDomain S := CurveFirstStep.isDomain_of_irreducible_generic (K := K) (j e) 0 (F.map j) heB hm hF' hirB
  let : Module.Finite B S := finite (j e) 0 (F.map j) hm hF'
  let : Ring.DimensionLEOne B := Ring.DimensionLEOne.of_isIntegral k[X] B
  let : Ring.DimensionLEOne S := Ring.DimensionLEOne.of_isIntegral B S
  let : Algebra.Smooth k S := smooth
  let : IsDedekindDomain S := isDedekindDomain_of_smooth_curve k S
  obtain ⟨φ,hφx,hφy,Rfin,Rfrac,hR⟩ := ordinary_order_of_chosen_pair e 0 F he hm hF hir x y hxy
    (hrel.trans (map_zero _).symm) hgen
  obtain ⟨ψ,hψx,hψy,Cfin,Cfrac,_⟩ := ordinary_order_of_chosen_pair (j e) 0 (F.map j) heB hm hF' hirB x y
    (hxy.trans (IsScalarTower.algebraMap_apply A B E e)) (by rw [aeval_map_algebraMap,map_zero,hrel]) hgen
  let : Module.Finite A R := Rfin
  let : IsFractionRing R E := Rfrac
  let : Module.Finite B C := Cfin
  let : IsFractionRing C E := Cfrac
  let : IsIntegrallyClosed C := IsIntegrallyClosed.of_equiv ψ.toRingEquiv
  obtain ⟨H,_,hmark⟩ := ordinary_marked_stalks_of_normalized_presentation A mark B x y R
    (Algebra.subset_adjoin (Set.mem_insert ..)) (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact ⟨φ,hφx,hφy,Module.Finite.trans A R,Rfrac,fun t => (hR t).trans (by
    constructor
    · rintro ⟨a,rfl⟩
      exact a.property
    · exact fun h => ⟨⟨t,h⟩,rfl⟩),
    hmark,H,ψ,hψx,hψy⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

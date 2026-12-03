import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverModel
import HereditaryAtomicity.CharTwoCounterexample.EndpointFibres
import HereditaryAtomicity.PrimeCounterexample.NonnormalSaturationTransfer

/-! # The actual partially normalized order of a firing request -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField

/-- Two generators of the field over the old fractions give the new
fraction ring on their literal affine order. -/
theorem fractionRing_of_two_coordinates {A K E : Type*} [CommRing A] [IsDomain A]
    [Field K] [Field E] [Algebra A K] [IsFractionRing A K] [Algebra K E]
    [Algebra A E] [IsScalarTower A K E] (x y : E) (hg : K⟮x,y⟯=⊤) :
    IsFractionRing (Algebra.adjoin A ({x,y} : Set E)) E := by
  let W := Algebra.adjoin A ({x,y} : Set E)
  let i : W →ₐ[W] E := Algebra.ofId W E
  have hi : Function.Injective i := Subtype.val_injective
  let j : FractionRing W →ₐ[W] E := IsFractionRing.liftAlgHom hi
  have hw (a : W) : (a:E) ∈ j.toRingHom.fieldRange :=
    ⟨algebraMap W (FractionRing W) a,j.commutes a⟩
  let L : IntermediateField K E := { j.toRingHom.fieldRange with
    algebraMap_mem' := fun t => by
      obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A t
      rw [map_div₀,← IsScalarTower.algebraMap_apply A K E,
        ← IsScalarTower.algebraMap_apply A K E]
      exact div_mem (hw ⟨_,W.algebraMap_mem a⟩) (hw ⟨_,W.algebraMap_mem b⟩) }
  have hL : ⊤ ≤ L := hg ▸ IntermediateField.adjoin_le_iff.mpr (fun z hz =>
    hw ⟨z,Algebra.subset_adjoin hz⟩)
  apply IsFractionRing.of_algEquiv (K := FractionRing W)
  exact AlgEquiv.ofBijective j ⟨j.injective,fun t => hL (show t ∈ (⊤ : IntermediateField K E) from trivial)⟩

/-- The two marked sheets of the powered raw cover extend to any of
its integral curve orders. The base point is preserved, and the other
coordinate has residue one on both sheets. -/
theorem both_sheets_of_firing_cover {A D κ : Type*} [CommRing A] [CommRing D] [Field κ] [IsAlgClosed κ]
    (a H : A) {m n : ℕ} (hm : 0<m) (hn : 0<n)
    (j : OrdinaryPresentation.Ring a H 0 m n →+* D) (hj : Function.Injective j) (hi : j.IsIntegral)
    (φ : A →+* κ) (ha : φ a=0) (hH : φ H=1) :
    ∃ α β : D →+* κ,α.comp (j.comp (algebraMap A _))=φ ∧ β.comp (j.comp (algebraMap A _))=φ ∧
      α (j (OrdinaryPresentation.endpoint a H 0 m n))=0 ∧ α (j (OrdinaryPresentation.ratio a H 0 m n))=1 ∧
      β (j (OrdinaryPresentation.endpoint a H 0 m n))=1 ∧ β (j (OrdinaryPresentation.ratio a H 0 m n))=0 := by
  let := φ.toAlgebra
  have h₁ : algebraMap A κ a=0 := ha
  have h₂ : algebraMap A κ H=1 := hH
  let left := OrdinaryPresentation.lift a H 0 m n (0:κ) 1 (by simp [h₁]) (by simp [h₂,zero_pow hm.ne'])
  let right := OrdinaryPresentation.lift a H 0 m n (1:κ) 0 (by simp [h₁]) (by simp [h₂,zero_pow hn.ne'])
  obtain ⟨α,hα⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral j hj hi left.toRingHom
  obtain ⟨β,hβ⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral j hj hi right.toRingHom
  refine ⟨α,β,(congrArg (fun f : OrdinaryPresentation.Ring a H 0 m n →+* κ => f.comp (algebraMap A _)) hα).trans
      left.comp_algebraMap,
    (congrArg (fun f : OrdinaryPresentation.Ring a H 0 m n →+* κ => f.comp (algebraMap A _)) hβ).trans
      right.comp_algebraMap,?_,?_,?_,?_⟩
  · exact (DFunLike.congr_fun hα _).trans (OrdinaryPresentation.lift_endpoint ..)
  · exact (DFunLike.congr_fun hα _).trans (OrdinaryPresentation.lift_ratio ..)
  · exact (DFunLike.congr_fun hβ _).trans (OrdinaryPresentation.lift_endpoint ..)
  · exact (DFunLike.congr_fun hβ _).trans (OrdinaryPresentation.lift_ratio ..)

set_option maxHeartbeats 1600000 in
/-- Powering the two separable coordinates and then normalizing at the
marked fibre yields a finite affine order in the actual new field.
It retains the powered equations and the old order contracts exactly. -/
theorem powered_partial_order {k K E : Type*} [Field k] [Field K] [Field E]
    [Algebra k[X] K] [Algebra k[X] E] [Algebra K E] [IsScalarTower k[X] K E]
    [Algebra.IsSeparable K E] [FiniteDimensional K E] (p : ℕ) [Fact p.Prime] [CharP K p] [CharP E p]
    (A : Subalgebra k[X] K) [IsFractionRing A K] [Module.Finite k[X] A]
    [FaithfulSMul k[X] E] [Module.Finite k[X] (integralClosure k[X] E)] (a h : A) {T g x y : E}
    (d s m n : ℕ) (ha : a≠0) (hm : 0<m) (hn : 0<n) (hT : T^(p^d)=algebraMap A E a)
    (hh : g^(p^d)=algebraMap A E h) (hxy : x*y=T) (hs : x^m+y^n=1+g^(p^s)-g)
    (hg : K⟮x,y⟯=⊤) (hdeg : Module.finrank K E=m+n)
    (hold : partialOrder A (integralClosure k[X] K)≤A) :
    let B := x^(p^d)
    let C := y^(p^d)
    let W := (Algebra.adjoin A ({B,C} : Set E)).restrictScalars k[X]
    let D := partialOrder W (integralClosure k[X] E)
    B ∈ D ∧ C ∈ D ∧ B*C=algebraMap A E a ∧
      B^(m+n)=(1+(algebraMap A E h)^(p^s)-algebraMap A E h)*B^n-(algebraMap A E a)^n ∧
      Module.Finite k[X] D ∧ IsFractionRing D E ∧
      (∀ M : MaximalSpectrum D,algebraMap k[X] D X ∈ M.asIdeal →
        IsIntegrallyClosed (LocalSubring.ofPrime D.toSubring M.asIdeal).toSubring) ∧
      (∀ t : K,algebraMap K E t ∈ D ↔ t ∈ A) := by
  let B := x^(p^d)
  let C := y^(p^d)
  let U := Algebra.adjoin A ({B,C} : Set E)
  let W := U.restrictScalars k[X]
  let D := partialOrder W (integralClosure k[X] E)
  let H : A := 1+h^(p^s)-h
  obtain ⟨hBC,hadd,helim⟩ := powered_coordinate_equations p d s m n hT hh hxy hs
  have hgen : K⟮B,C⟯=⊤ := (field_powered_coordinates K p d x y).trans hg
  obtain ⟨e,_,_⟩ := exists_raw_presentation (K := K) a H B C ha hm hn hBC
    (by simpa only [H,map_one,map_pow,map_add,map_sub] using hadd) hgen hdeg
  let : Module.Finite A U := Module.Finite.of_basis
    ((OrdinaryPresentation.signedBasis a H 0 ha hm (by simpa using hn)).map e.toLinearEquiv)
  let : Module.Finite k[X] U := Module.Finite.trans A U
  have hWU : W ≤ integralClosure k[X] E := fun z hz =>
    (Algebra.IsIntegral.isIntegral (⟨z,hz⟩ : U)).map (U.val.restrictScalars k[X])
  have hWD := raw_le_partialOrder hWU
  have hW : IsFractionRing W E := fractionRing_of_two_coordinates B C hgen
  let : IsFractionRing W E := hW
  let : IsFractionRing W.toSubring E := hW
  let : FaithfulSMul k[X] W := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ hh => FaithfulSMul.algebraMap_injective k[X] E (congrArg Subtype.val hh))
  let : Module.Finite k[X] W := (inferInstance : Module.Finite k[X] U)
  let N := integralClosure k[X] E
  let : IsFractionRing N E := isFractionRing_of_subring_le W.toSubring N.toSubring hWU
  let : IsIntegrallyClosed N := (isIntegrallyClosed_iff E).mpr fun {x} hx =>
    ⟨⟨x,isIntegral_trans (R := k[X]) _ hx⟩,rfl⟩
  refine ⟨hWD (Algebra.subset_adjoin (Set.mem_insert ..)),
    hWD (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))),hBC,helim,
    finite_partialOrder _ _,isFractionRing_of_subring_le W.toSubring D.toSubring hWD,
    partialOrder_normal_over_seed W (integralClosure k[X] E),fun t => ⟨?_,?_⟩⟩
  · exact partialOrder_contracts (IsScalarTower.toAlgHom k[X] K E) A W
      (fun z hz => by
        obtain ⟨b,hb⟩ := (raw_order_contracts ha hm hn e z).mp hz
        exact hb ▸ b.property) hold
  · intro ht
    have h := U.algebraMap_mem (⟨t,ht⟩ : A)
    exact hWD ((IsScalarTower.algebraMap_apply A K E ⟨t,ht⟩) ▸ h)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

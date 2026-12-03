import HereditaryAtomicity.PrimeCounterexample.NonnormalPoweredOrder

/-! # Both sheets of the realized cover on its full affine normalization -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open OrdinaryPresentation
open scoped IntermediateField

/-- The two sheets of a prescribed firing are points of the new
normalization itself over the same point of the old normalization.
Thus they may be prolonged independently, even after another cover
fires in the same ordinary interval. -/
theorem sheets_on_chosen_normalization {R A K E κ : Type*} [CommRing R] [CommRing A] [IsDomain A]
    [Algebra R A] [Field K] [Algebra A K] [IsFractionRing A K] [Field E] [Algebra K E]
    [Algebra A E] [Algebra R E] [IsScalarTower A K E] [IsScalarTower R A E]
    [FiniteDimensional K E] [Field κ] [IsAlgClosed κ]
    (a H : A) (x y : E) {m n : ℕ} (ha : a≠0) (hm : 0<m) (hn : 0<n)
    (hprod : x*y=algebraMap A E a) (hsum : x^m+y^n=algebraMap A E H)
    (hgen : K⟮x,y⟯=⊤) (hdeg : Module.finrank K E=m+n)
    (B : Subalgebra A E) (hB : ∀ b : B, IsIntegral R (b:E))
    (hx : x ∈ B) (hy : y ∈ B) (φ : A →+* κ) (hφ : φ a=0) (hH : φ H=1) :
    ∃ α β : B →+* κ, α.comp (algebraMap A B)=φ ∧ β.comp (algebraMap A B)=φ ∧
      α ⟨x,hx⟩=0 ∧ α ⟨y,hy⟩=1 ∧ β ⟨x,hx⟩=1 ∧ β ⟨y,hy⟩=0 := by
  let W := Algebra.adjoin A ({x,y} : Set E)
  have i : W≤B := Algebra.adjoin_le (by
    rintro a (rfl|h)
    · exact hx
    · exact (Set.mem_singleton_iff.mp h).symm ▸ hy)
  obtain ⟨e,hex,hey⟩ := exists_raw_presentation (K := K) a H x y ha hm hn hprod hsum hgen hdeg
  let j := (Subalgebra.inclusion i).comp e.toAlgHom
  have hj : Function.Injective j := (Subalgebra.inclusion_injective i).comp e.injective
  have hInt : j.toRingHom.IsIntegral := by
    let := j.toRingHom.toAlgebra
    let : IsScalarTower A (Ring a H 0 m n) B := .of_algebraMap_eq' j.comp_algebraMap.symm
    intro b
    have hb : IsIntegral R b := (isIntegral_algHom_iff (B.val.restrictScalars R) Subtype.val_injective).mp (hB b)
    exact (hb.tower_top (A := A)).tower_top
  obtain ⟨α,β,hα,hβ,hαx,hαy,hβx,hβy⟩ := both_sheets_of_firing_cover a H hm hn j.toRingHom hj hInt φ hφ hH
  have hX : j (endpoint a H 0 m n)=⟨x,hx⟩ := Subtype.ext hex
  have hY : j (ratio a H 0 m n)=⟨y,hy⟩ := Subtype.ext hey
  exact ⟨α,β,j.comp_algebraMap ▸ hα,j.comp_algebraMap ▸ hβ,hX ▸ hαx,hY ▸ hαy,hX ▸ hβx,hY ▸ hβy⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

import HereditaryAtomicity.PrimeCounterexample.IdealEndpointArithmeticGeometry
import HereditaryAtomicity.PrimeCounterexample.MixedCommonImage

/-! # The two radical ideals on the literal final-constant stage

The algebraic constant field may be infinite. The canonical equivalence fixes
old functions, so geometric reducedness gives reducedness for the actual
extensions of the fixed and evolving ideals inside the common ambient field.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open MixedCommonImage
open scoped TensorProduct

universe u

private theorem radical_transfer_along_equiv {R S V : Type*} [CommRing R] [CommRing S] [CommRing V]
    (i : R →+* S) (j : R →+* V) (e : S ≃+* V) (he : e.toRingHom.comp i = j)
    (I : Ideal R) (hI : (I.map i).IsRadical) : (I.map j).IsRadical := by
  rw [← he, ← Ideal.map_map]
  change ((I.map i).map (e : S →+* V)).IsRadical
  rw [Ideal.map_comap_of_equiv e]
  exact hI.comap _

set_option maxHeartbeats 750000 in
/-- Normality and both radical ideals in the actual final stage. -/
theorem ArithmeticGeometry.final_stage {U k A : Type*} {Ω T : Type u} [Field U] [Field k]
    [Field Ω] [Field T] [Algebra k Ω] [Algebra k T] [Algebra.IsAlgebraic k T]
    [Algebra k U] [Algebra T U] [IsScalarTower k T U] [CommRing A] (B : Subring U)
    [Algebra A B] [Algebra k B] [IsScalarTower k B U] (I J : Ideal B) {M : ℕ}
    (h : ArithmeticGeometry (k := k) (Ω := Ω) (A := A) I J M) :
    IsIntegrallyClosed (Stage T B) ∧ (I.map (oldMap T B)).IsRadical ∧ (J.map (oldMap T B)).IsRadical := by
  obtain ⟨hd, hn, hI, hJ⟩ := h.after_constants T
  let e := stageEquiv T k B
  let i := (Algebra.TensorProduct.includeRight : B →ₐ[k] T ⊗[k] B).toRingHom
  have hh : e.toRingHom.comp i = oldMap T B := by
    apply RingHom.ext
    intro b
    apply Subtype.ext
    exact stageEquiv_one_tmul T k B b
  exact ⟨IsIntegrallyClosed.of_equiv e.toRingEquiv,
    radical_transfer_along_equiv i (oldMap T B) e.toRingEquiv hh I hI,
    radical_transfer_along_equiv i (oldMap T B) e.toRingEquiv hh J hJ⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

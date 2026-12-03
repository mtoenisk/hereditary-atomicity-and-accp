import HereditaryAtomicity.PrimeCounterexample.IdealEndpointArithmeticGeometry
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointLiteralChart

/-! # Arithmetic geometry on the literal selected subring

Transport across the coefficient-preserving chart equivalence retains the
fixed arithmetic pullback and the selected residual ideal, including after
every later algebraic extension of the constants.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open scoped TensorProduct
open MixedCommonImage

/-- Transport an arithmetic stage together with both of its geometric ideals. -/
theorem ArithmeticGeometry.of_equiv {k Ω A B C : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C]
    [Algebra A B] [Algebra A C] [IsScalarTower k A B] [IsScalarTower k A C]
    (e : B ≃ₐ[A] C) (I J : Ideal B) {M : ℕ}
    (h : ArithmeticGeometry (k := k) (Ω := Ω) (A := A) (I.map e.toRingHom) (J.map e.toRingHom) M) :
    ArithmeticGeometry (k := k) (Ω := Ω) (A := A) I J M := by
  let := h.finite
  let := h.projective
  let := h.normal
  let eG := Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω) (e.restrictScalars k)
  refine ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    Module.Projective.of_equiv' e.symm.toLinearEquiv, e.toLinearEquiv.finrank_eq.trans h.rank_eq,
    IsIntegrallyClosed.of_equiv e.symm.toRingEquiv, radical_of_equiv_map e.toRingEquiv I h.fixed_radical,
    radical_of_equiv_map e.toRingEquiv J h.next_radical,
    MixedOrdinarySuccessor.Data.smooth_height_one_of_equiv eG.symm h.geometric_smooth, ?_⟩
  intro T _ _ _
  obtain ⟨hd, hn, hI, hJ⟩ := h.after_constants T
  let eT := Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) (e.restrictScalars k)
  let iB := (Algebra.TensorProduct.includeRight : B →ₐ[k] T ⊗[k] B).toRingHom
  let iC := (Algebra.TensorProduct.includeRight : C →ₐ[k] T ⊗[k] C).toRingHom
  have hh : eT.toRingHom.comp iB = iC.comp e.toRingHom := by
    apply RingHom.ext
    intro x
    change eT (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] (e x)
    rfl
  have transport (L : Ideal B) (hL : ((L.map e.toRingHom).map iC).IsRadical) :
      (L.map iB).IsRadical := by
    apply radical_of_equiv_map eT.toRingEquiv
    change ((L.map iB).map eT.toRingHom).IsRadical
    rwa [Ideal.map_map, hh, ← Ideal.map_map]
  exact ⟨eT.injective.isDomain _, IsIntegrallyClosed.of_equiv eT.symm.toRingEquiv,
    transport I hI, transport J hJ⟩

/-- The result on the chosen arithmetic subring uses its literal inclusion
and the residual ideal from the selected product relation. -/
theorem selectedArithmeticGeometry {U : Type*} [Field U] (l Ω : Type*) [Field l] [Field Ω]
    [Algebra l Ω] [Algebra l U] (A B : Subring U) [Algebra l B] [IsScalarTower l B U]
    [Algebra (Stage l A) B] [IsScalarTower (Stage l A) B U] [IsScalarTower l (Stage l A) B]
    (I J : Ideal A) (y : B) (hy : (y : U) ≠ 0)
    (hB : B = componentRing A (algebraMap l U) J (y : U)) (i : A ≤ B) (K : Ideal B)
    (hK : J.map (Subring.inclusion i) = Ideal.span {y} * K) {M : ℕ}
    (geom : let J' := J.map (oldMap l A)
      ArithmeticGeometry (k := l) (Ω := Ω) (A := Stage l A)
        ((I.map (oldMap l A)).map (algebraMap (Stage l A) (extension J' (y : U))))
        (nextIdeal J' (y : U)) M) :
    ArithmeticGeometry (k := l) (Ω := Ω) (A := Stage l A) (I.map (Subring.inclusion i)) K M := by
  let e := selectedLiteralChartEquiv l A B J y hB
  apply ArithmeticGeometry.of_equiv e
  rw [selectedLiteralChartEquiv_nextIdeal l A B J y hy hB i K hK]
  have hi : e.toRingHom.comp (Subring.inclusion i) =
      (algebraMap (Stage l A) (extension (J.map (oldMap l A)) (y : U))).comp (oldMap l A) := rfl
  rwa [Ideal.map_map, hi, ← Ideal.map_map]

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

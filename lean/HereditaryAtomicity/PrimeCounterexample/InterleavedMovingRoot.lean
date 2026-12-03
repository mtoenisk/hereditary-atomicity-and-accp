import HereditaryAtomicity.PrimeCounterexample.InterleavedMovingChart

/-! # Boundary values in the separating chart of a full root field -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial RatFunc WithZero

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ) [Fact p.Prime]
    [CharP Ω p] [PerfectRing Ω p] (F : IntermediateField k Ω) (d : ℕ)
    (hc : ∀ x : k, x^(p^d)=x) (C : MovingPoleChart (k := k) F)
local notation "G" => F.comap (constantFixingFrobenius p d hc)

/-- The normalized boundary of the new separating chart on the entire
root field agrees exactly with the pullback along the field power map. -/
theorem MovingPoleChart.root_valuation (a : G) :
    (C.root p F d hc).valuation a = C.valuation (rootCoordinateFieldEquiv p F d hc a) := by
  let e := rootCoordinateFieldEquiv p F d hc
  let z := e.symm C.coordinate
  have hx : e z=C.coordinate := e.apply_symm_apply _
  have hz : Transcendental k z := fun h => C.transcendental (hx ▸ h.algHom e.toAlgHom)
  let := (rationalParameter C.coordinate C.transcendental).toRingHom.toAlgebra
  let := (rationalParameter z hz).toRingHom.toAlgebra
  let u := rationalParameterEquiv e z C.coordinate hx hz C.transcendental
  let := C.finite
  let := C.separable
  let : _root_.FunctionField k G :=
    Module.finite_of_finrank_pos (by rw [u.toLinearEquiv.finrank_eq]; exact Module.finrank_pos)
  let : Algebra.IsSeparable k⟮X⟯ G :=
    (Algebra.IsSeparable.iff_of_equiv_equiv (RingEquiv.refl k⟮X⟯) u.toRingEquiv
      (RingHom.ext fun c => (u.commutes c).symm)).mpr inferInstance
  let := (aeval C.coordinate : k[X] →ₐ[k] F).toRingHom.toAlgebra
  let := (aeval z : k[X] →ₐ[k] G).toRingHom.toAlgebra
  let : IsScalarTower k[X] k⟮X⟯ F := IsScalarTower.of_algebraMap_eq
    (fun q => (rationalParameter_polynomial C.coordinate C.transcendental q).symm)
  let : IsScalarTower k[X] k⟮X⟯ G := IsScalarTower.of_algebraMap_eq
    (fun q => (rationalParameter_polynomial z hz q).symm)
  have h := rationalInfinityEquiv_value u.symm C.infinity (u a)
  rw [u.symm_apply_apply] at h
  exact h

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

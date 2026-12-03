import HereditaryAtomicity.PrimeCounterexample.InterleavedPureInfinity
import HereditaryAtomicity.PrimeCounterexample.NonnormalPureNormalization
import HereditaryAtomicity.PrimeCounterexample.NonnormalPureBoundary

/-! # A rational one-pole chart for the entire pure successor -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open FunctionField CharTwoCounterexample Polynomial
open scoped Polynomial RatFunc

section Field
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ) [Fact p.Prime]
    [CharP Ω p] [PerfectRing Ω p] (F : IntermediateField k Ω) (d : ℕ)
    (hc : ∀ c : k, c^(p^d)=c)
local notation "G" => F.comap (constantFixingFrobenius p d hc)

/-- On a depth fixing the constants the power map is a coefficient-field
equivalence from the entire pure successor to the old field. -/
def rootCoordinateFieldEquiv : G ≃ₐ[k] F :=
  { RingEquiv.ofBijective (rootFieldPowerMap p F.toSubfield d) (rootFieldPowerMap_bijective p F.toSubfield d) with
    commutes' := fun c => Subtype.ext ((constantFixingFrobenius (Ω := Ω) p d hc).commutes c) }

theorem rootCoordinateFieldEquiv_apply (x : G) :
    ((rootCoordinateFieldEquiv p F d hc x : F) : Ω) = (x : Ω)^(p^d) := rfl

end Field

variable {k : Type*} [Field k]

/-- A separating rational coordinate with a unique rational place at infinity. -/
structure MovingPoleChart (F : Type*) [Field F] [Algebra k F] where
  coordinate : F
  transcendental : Transcendental k coordinate
  finite : letI := (rationalParameter coordinate transcendental).toRingHom.toAlgebra
           _root_.FunctionField k F
  separable : letI := (rationalParameter coordinate transcendental).toRingHom.toAlgebra
              Algebra.IsSeparable k⟮X⟯ F
  infinity :
    letI := (aeval coordinate : k[X] →ₐ[k] F).toRingHom.toAlgebra
    letI := (rationalParameter coordinate transcendental).toRingHom.toAlgebra
    letI : IsScalarTower k[X] k⟮X⟯ F := IsScalarTower.of_algebraMap_eq
      (fun q => (rationalParameter_polynomial coordinate transcendental q).symm)
    letI := finite
    letI := separable
    OnePole.RationalInfinity k F

/-- Under a full pure step the new separating coordinate is the actual
root of the old coordinate. Its infinity remains unique with residue degree one. -/
def MovingPoleChart.root {Ω : Type*} [Field Ω] [Algebra k Ω] (p : ℕ) [Fact p.Prime]
    [CharP Ω p] [PerfectRing Ω p] (F : IntermediateField k Ω) (d : ℕ)
    (hc : ∀ c : k, c^(p^d)=c) (C : MovingPoleChart (k := k) F) :
    MovingPoleChart (k := k) (F.comap (constantFixingFrobenius p d hc)) := by
  let G := F.comap (constantFixingFrobenius p d hc)
  let e := rootCoordinateFieldEquiv p F d hc
  let z := e.symm C.coordinate
  have hx : e z=C.coordinate := e.apply_symm_apply _
  have hz : Transcendental k z := fun h => C.transcendental (hx ▸ h.algHom e.toAlgHom)
  letI := (rationalParameter C.coordinate C.transcendental).toRingHom.toAlgebra
  letI := (rationalParameter z hz).toRingHom.toAlgebra
  let u := rationalParameterEquiv e z C.coordinate hx hz C.transcendental
  letI := C.finite
  letI := C.separable
  letI : _root_.FunctionField k G :=
    Module.finite_of_finrank_pos (by rw [u.toLinearEquiv.finrank_eq]; exact Module.finrank_pos)
  letI : Algebra.IsSeparable k⟮X⟯ G :=
    (Algebra.IsSeparable.iff_of_equiv_equiv (RingEquiv.refl k⟮X⟯) u.toRingEquiv
      (RingHom.ext fun a => (u.commutes a).symm)).mpr inferInstance
  letI := (aeval C.coordinate : k[X] →ₐ[k] F).toRingHom.toAlgebra
  letI := (aeval z : k[X] →ₐ[k] G).toRingHom.toAlgebra
  letI : IsScalarTower k[X] k⟮X⟯ F := IsScalarTower.of_algebraMap_eq
    (fun q => (rationalParameter_polynomial C.coordinate C.transcendental q).symm)
  letI : IsScalarTower k[X] k⟮X⟯ G := IsScalarTower.of_algebraMap_eq
    (fun q => (rationalParameter_polynomial z hz q).symm)
  exact ⟨z,hz,inferInstance,inferInstance,rationalInfinityEquiv u.symm C.infinity⟩

theorem MovingPoleChart.root_coordinate {Ω : Type*} [Field Ω] [Algebra k Ω] (p : ℕ) [Fact p.Prime]
    [CharP Ω p] [PerfectRing Ω p] (F : IntermediateField k Ω) (d : ℕ)
    (hc : ∀ c : k,c^(p^d)=c) (C : MovingPoleChart (k := k) F) :
    ((C.root p F d hc).coordinate : Ω)^(p^d)=(C.coordinate : Ω) :=
  congrArg Subtype.val ((rootCoordinateFieldEquiv p F d hc).apply_symm_apply C.coordinate)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

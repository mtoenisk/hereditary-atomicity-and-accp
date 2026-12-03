import HereditaryAtomicity.PrimeCounterexample.NonnormalPureBoundary

/-! # Relative separability through simultaneous full Frobenius root fields -/

namespace HereditaryAtomicity.PrimeCounterexample

open scoped IntermediateField

/-- The full root field over possibly infinite constants is a field over
the same constants. Its defining Frobenius need only preserve that field
setwise, as happens for the algebraic closure of the prime field. -/
def geometricRootField {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (F : IntermediateField k Ω) (d : ℕ) :
    IntermediateField k Ω where
  __ := F.toSubfield.comap (iterateFrobenius Ω p d)
  algebraMap_mem' c := by
    change (algebraMap k Ω c)^(p^d) ∈ F
    exact F.toSubfield.pow_mem (F.algebraMap_mem c) (p^d)

/-- Relative separability of the geometric function field over the
arithmetic one survives a full pure step on the pair. The two power
isomorphisms commute with the actual inclusion in the common closure. -/
theorem separable_between_full_root_fields {Ω : Type*} [Field Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing Ω p]
    (K F : Subfield Ω) (h : K≤F) (d : ℕ) :
    let f := iterateFrobenius Ω p d
    letI := (Subfield.inclusion h).toAlgebra
    letI := (Subfield.inclusion (show K.comap f ≤ F.comap f from fun _ hx => h hx)).toAlgebra
    Algebra.IsSeparable K F → Algebra.IsSeparable (K.comap f) (F.comap f) := by
  dsimp only
  let f := iterateFrobenius Ω p d
  let := (Subfield.inclusion h).toAlgebra
  let := (Subfield.inclusion (show K.comap f ≤ F.comap f from fun _ hx => h hx)).toAlgebra
  let eK := RingEquiv.ofBijective (rootFieldPowerMap p K d) (rootFieldPowerMap_bijective p K d)
  let eF := RingEquiv.ofBijective (rootFieldPowerMap p F d) (rootFieldPowerMap_bijective p F d)
  exact (Algebra.IsSeparable.iff_of_equiv_equiv eK eF (RingHom.ext (fun _ => rfl))).mpr

end HereditaryAtomicity.PrimeCounterexample

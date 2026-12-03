import Mathlib.Algebra.CharP.Subring
import HereditaryAtomicity.AffinePerfection.CurveSupport
import HereditaryAtomicity.AffinePerfection.HereditaryDegree

/-!
# The affine perfection theorem in absolute transcendence degree at most one

This proves hereditary ACCP for the affine perfection in degree one. The fraction field of the ordinary
affine model supplies a finite-type field envelope for every Frobenius power.
Applying the finite-character theorem separately to the degree-one subrings
of the given HA domain yields hereditary ACCP.
-/

noncomputable section

namespace HereditaryAtomicity.AffinePerfection

variable (p : ℕ) [Fact p.Prime]

local instance curveSubalgebraChar (A Ω : Type*) [CommRing A] [Field Ω] [Algebra A Ω]
    [CharP Ω p] (B : Subalgebra A Ω) : CharP B p :=
  B.val.toRingHom.charP Subtype.val_injective p

local instance curvePrimeAlgebra (R : Type*) [CommRing R] [CharP R p] :
    Algebra (ZMod p) R := ZMod.algebra R p

/-- Every HA subring of absolute transcendence degree at most one in an affine
perfection over algebraic finite-field constants is hereditarily ACCP. -/
theorem hereditarilyACCP_of_affinePerfection_of_trdeg_le_one
    (k A Ω : Type*) [Field k] [CharP k p] [Algebra.IsAlgebraic (ZMod p) k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Field Ω] [CharP Ω p] [Algebra (FractionRing A) Ω] [Algebra A Ω]
    [IsScalarTower A (FractionRing A) Ω]
    (D : Subring (Subalgebra.perfectClosure A Ω p))
    (htr : Algebra.trdeg (ZMod p) (FractionRing D) ≤ 1)
    (hHA : Factorization.IsHereditarilyAtomic D) : Factorization.IsHereditarilyACCP D := by
  let : Algebra.EssFiniteType A (FractionRing A) :=
    Algebra.EssFiniteType.of_isLocalization (FractionRing A) (nonZeroDivisors A)
  let : Algebra.EssFiniteType k (FractionRing A) :=
    Algebra.EssFiniteType.comp k A (FractionRing A)
  apply hereditarilyACCP_of_trdeg_le_one_of_subring_finite_character p htr hHA
  intro S hS a ha
  let j : S →+* Ω :=
    ((Subalgebra.perfectClosure A Ω p).val.toRingHom.comp D.subtype).comp S.subtype
  have hj : Function.Injective j :=
    (Subtype.val_injective.comp Subtype.val_injective).comp Subtype.val_injective
  apply finite_maximal_support_of_trdeg_one_in_perfection p k (FractionRing A) Ω j hj _ hS a ha
  intro x
  obtain ⟨m, y, hy⟩ := Subalgebra.mem_perfectClosure_iff.mp x.val.val.property
  exact ⟨m, algebraMap A (FractionRing A) y,
    (IsScalarTower.algebraMap_apply A (FractionRing A) Ω y).symm.trans hy⟩

end HereditaryAtomicity.AffinePerfection

import HereditaryAtomicity.PrimeCounterexample.RootDepth
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Compatible realizations of finite curve covers

All successor rings can be placed in the same separable closure of the
rational function field. An embedding of the new fraction field over the
old one fixes the entire old affine ring.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

/-- The fixed common field for the prime-field curve. -/
abbrev CommonField (p : ℕ) [Fact p.Prime] := SeparableClosure (RatFunc (ZMod p))

section Realization

variable {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω]
variable (A : Subalgebra R Ω)
variable (B : Type*) [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B]

attribute [local instance] FractionRing.liftAlgebra

/-- Realize the affine ring of a separable cover inside the fixed field.
The algebra homomorphism extends the given inclusion of the previous stage. -/
def realize [IsSepClosed Ω] [Algebra.IsSeparable (FractionRing A) (FractionRing B)] :
    B →ₐ[A] Ω :=
  ((IsSepClosed.lift : FractionRing B →ₐ[FractionRing A] Ω).restrictScalars A).comp
    (Algebra.ofId B (FractionRing B) |>.restrictScalars A)

theorem realize_injective [IsSepClosed Ω] [Algebra.IsSeparable (FractionRing A) (FractionRing B)] :
    Function.Injective (realize A B) :=
  (IsSepClosed.lift : FractionRing B →ₐ[FractionRing A] Ω).injective.comp
    (IsFractionRing.injective B _)

variable [Algebra R B] [IsScalarTower R A B]
variable [IsSepClosed Ω] [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

/-- The realized stage is a literal subalgebra of the fixed common field. -/
def realizedRing : Subalgebra R Ω := ((realize A B).restrictScalars R).range

/-- The abstract and realized affine rings are isomorphic over the base. -/
def realizedEquiv : B ≃ₐ[R] realizedRing A B :=
  AlgEquiv.ofInjective _ (realize_injective A B)

theorem le_realizedRing : A ≤ realizedRing A B := by
  intro x hx
  exact ⟨algebraMap A B ⟨x, hx⟩, (realize A B).commutes ⟨x, hx⟩⟩

/-- A finite affine cover of a finite stage is finite over the original base. -/
theorem finite_realizedRing [Module.Finite R A] [Module.Finite A B] :
    Module.Finite R (realizedRing A B) := by
  let : Module.Finite R B := Module.Finite.trans A B
  exact Module.Finite.equiv (realizedEquiv A B).toLinearEquiv

/-- Normality passes from the abstract cover to its embedded copy. -/
theorem normal_realizedRing [IsIntegrallyClosed B] : IsIntegrallyClosed (realizedRing A B) :=
  IsIntegrallyClosed.of_equiv (realizedEquiv A B).toRingEquiv

end Realization

section Primitive

variable {R Ω : Type*} [CommRing R] [IsDomain R] [Field Ω] [Algebra R Ω] [FaithfulSMul R Ω]
attribute [local instance] FractionRing.liftAlgebra

/-- A finite embedded stage has a finite separable fraction field over the
fraction field of the seed. For the fixed-field curve the latter is the
rational function field of the polynomial seed. -/
theorem finite_separable_stage_field [Algebra.IsSeparable (FractionRing R) Ω]
    (A : Subalgebra R Ω) [Module.Finite R A] :
    Module.Finite (FractionRing R) (FractionRing A) ∧
      Algebra.IsSeparable (FractionRing R) (FractionRing A) :=
  ⟨Module.Finite.of_isLocalization R A (nonZeroDivisors R),
    Algebra.isSeparable_tower_bot_of_isSeparable (FractionRing R) (FractionRing A) Ω⟩

/-- In a separable ambient extension of the seed field, testing for a pth
root in the fixed field is equivalent to testing in the actual stage field. -/
theorem primitive_iff_stage (p : ℕ) [Fact p.Prime] [CharP Ω p]
    [Algebra.IsSeparable (FractionRing R) Ω] (A : Subalgebra R Ω) (w : A) :
    (∀ z : Ω, z ^ p ≠ (w : Ω)) ↔
      ∀ z : FractionRing A, z ^ p ≠ algebraMap A (FractionRing A) w := by
  have : CharP A p := A.val.toRingHom.charP Subtype.val_injective p
  have : CharP (FractionRing A) p := IsFractionRing.charP_of_isFractionRing A p
  have : Algebra.IsSeparable (FractionRing A) Ω :=
    Algebra.isSeparable_tower_top_of_isSeparable (FractionRing R) (FractionRing A) Ω
  have heq : algebraMap (FractionRing A) Ω (algebraMap A (FractionRing A) w) = w :=
    (IsScalarTower.algebraMap_apply A (FractionRing A) Ω w).symm
  constructor
  · intro h z hz
    apply h (algebraMap (FractionRing A) Ω z)
    rw [← map_pow, hz, heq]
  · intro h
    rw [← heq]
    exact primitive_algebraMap_of_isSeparable p (FractionRing A) Ω h

end Primitive

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

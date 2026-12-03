import Mathlib.RingTheory.FiniteType

/-! # Points over finite targets of finitely generated algebras -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedFiniteAlgebraPoints

/-- Restriction to any finite generating set embeds the algebra maps into a
finite function space, for arbitrary finite semiring targets. -/
theorem finite_algHom_of_finite_target (R A E : Type*) [CommSemiring R] [Semiring A] [Semiring E]
    [Algebra R A] [Algebra R E] [Algebra.FiniteType R A] [Finite E] : Finite (A →ₐ[R] E) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  apply Finite.of_injective (fun (f : A →ₐ[R] E) (a : s) => f a)
  intro f g h
  exact AlgHom.ext_of_adjoin_eq_top hs fun a ha => congrFun h ⟨a, ha⟩

end HereditaryAtomicity.PrimeCounterexample.MixedFiniteAlgebraPoints

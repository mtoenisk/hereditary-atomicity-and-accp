import HereditaryAtomicity.PrimeCounterexample.NonnormalPoweredOrder
import HereditaryAtomicity.PrimeCounterexample.NonnormalOrdinaryDivisor
import HereditaryAtomicity.PrimeCounterexample.CurveFirstStep
import Mathlib.RingTheory.Ideal.GoingUp

/-! # The raw ordinary order on the chosen geometric component -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial OrdinaryPresentation
open scoped Polynomial IntermediateField

/-- For coordinates already chosen in a boundary field, the signed
presentation embeds with precisely those coordinates. Its image has the
prescribed fraction field and contracts to the original raw order. -/
theorem ordinary_order_of_chosen_pair {A K E : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field E] [Algebra A E] [Algebra K E]
    [IsScalarTower A K E] (e w : A) (F : A[X]) {m n : ℕ} (he : e≠0) (hm : 0<m)
    (hF : F.natDegree<n) (hir : Irreducible ((ratioEliminant e w F m n).map (algebraMap A K)))
    (x y : E) (hxy : x*y=algebraMap A E e)
    (hrel : x^m+y^n+aeval y F=algebraMap A E w) (hgen : K⟮x,y⟯=⊤) :
    let D := Algebra.adjoin A ({x,y} : Set E)
    ∃ φ : Ring e w F m n ≃ₐ[A] D, (φ (endpoint e w F m n):E)=x ∧
      (φ (ratio e w F m n):E)=y ∧ Module.Finite A D ∧ IsFractionRing D E ∧
        ∀ z : K, algebraMap K E z ∈ D ↔ z ∈ (algebraMap A K).range := by
  let B := Ring e w F m n
  let D := Algebra.adjoin A ({x,y} : Set E)
  let j := lift e w F m n x y hxy hrel
  let : IsDomain B := CurveFirstStep.isDomain_of_irreducible_generic (K := K) e w F he hm hF hir
  let : Module.Finite A B := finite e w F hm hF
  have hj : Function.Injective j := by
    apply (RingHom.injective_iff_ker_eq_bot j.toRingHom).mpr
    apply Ideal.eq_bot_of_under_eq_bot (R := A)
    change RingHom.ker (j.toRingHom.comp (algebraMap A B))=⊥
    have H : j.toRingHom.comp (algebraMap A B)=algebraMap A E := RingHom.ext j.commutes
    rw [H,IsScalarTower.algebraMap_eq A K E]
    exact (RingHom.injective_iff_ker_eq_bot _).mp ((algebraMap K E).injective.comp (IsFractionRing.injective A K))
  have hD : j.range=D := by
    rw [← Algebra.map_top,← adjoin_coordinates e w F m n,AlgHom.map_adjoin]
    simp [D,j]
  let φ := (AlgEquiv.ofInjective j hj).trans (Subalgebra.equivOfEq _ _ hD)
  refine ⟨φ,?_,?_,Module.Finite.of_surjective φ.toLinearMap φ.surjective,
    CommonDivisorCover.fractionRing_of_two_coordinates x y hgen,signed_ordinary_contracts e w F he hm hF D φ⟩
  · change j (endpoint e w F m n)=x
    exact lift_endpoint ..
  · change j (ratio e w F m n)=y
    exact lift_ratio ..

end HereditaryAtomicity.PrimeCounterexample

import HereditaryAtomicity.PrimeCounterexample.MixedRootPairsAction

/-! # Testing the residual polynomial in a marked-root field

A coefficient embedding and any chosen root induce a map out of the universal
root algebra. The residual maps to the quotient by the chosen linear factor.
Irreducibility over that marked-root field reflects back along the embedding.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedRootPairsAction

open Polynomial
open scoped Polynomial

variable {F L : Type*} [Field F] [Field L] {f : F[X]} (φ : F →+* L) {x : L}

/-- Specializing the universal root to `x` commutes with division by its monic
linear factor, including for a nonmonic input polynomial. -/
theorem map_residual_lift (hx : f.eval₂ φ x = 0) :
    (residual f).map (AdjoinRoot.lift φ x hx) = f.map φ /ₘ (X - C x) := by
  rw [residual, map_divByMonic _ (monic_X_sub_C _), map_map, AdjoinRoot.lift_comp_of,
    Polynomial.map_sub, map_X, map_C, AdjoinRoot.lift_root]

/-- Irreducibility can be checked in any extension field carrying a chosen root. -/
theorem irreducible_residual_of_eval₂ (hf : Irreducible f) (hx : f.eval₂ φ x = 0)
    (hr : Irreducible (f.map φ /ₘ (X - C x))) : Irreducible (residual f) := by
  let : Fact (Irreducible f) := ⟨hf⟩
  let j := AdjoinRoot.lift φ x hx
  have h : Irreducible ((residual f).map j) := map_residual_lift φ hx ▸ hr
  refine ⟨fun hu => h.not_isUnit (hu.map (mapRingHom j)), ?_⟩
  intro a b hab
  exact (h.isUnit_or_isUnit (by rw [hab, Polynomial.map_mul])).imp
    (Polynomial.isUnit_map j).mp (Polynomial.isUnit_map j).mp

/-- A coefficient-field embedding and irreducible quotient in a marked-root
field prove double transitivity over the original coefficients. -/
theorem isMultiplyPretransitive_of_eval₂ (hf : Irreducible f) (hx : f.eval₂ φ x = 0)
    (hr : Irreducible (f.map φ / (X - C x))) :
    MulAction.IsMultiplyPretransitive f.Gal (f.rootSet f.SplittingField) 2 := by
  apply isMultiplyPretransitive_of_residual hf (irreducible_residual_of_eval₂ φ hf hx ?_)
  rwa [divByMonic_eq_div _ (monic_X_sub_C x)]

end HereditaryAtomicity.PrimeCounterexample.MixedRootPairsAction

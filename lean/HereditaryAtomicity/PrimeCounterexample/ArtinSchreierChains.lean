import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Data.Fin.Tuple.Basic

/-! # The two coordinate chains for the affine Lang equations -/

namespace HereditaryAtomicity.PrimeCounterexample

/-- The entry immediately before `u i` is one when `i = 0`. -/
def HayesArtinSchreierChain {F : Type*} [CommRing F] {n : ℕ} (q : ℕ) (c : F) (u : Fin n → F) : Prop :=
  ∀ i : Fin n, u i ^ q - u i = c * Fin.cons (α := fun _ => F) 1 u i.castSucc

/-- The nonzero finite constant and the two chains with reciprocal coefficients. -/
def HayesArtinSchreierPoints (F : Type*) [CommRing F] (q l r : ℕ) :=
  {c : Fˣ × (Fin l → F) × (Fin r → F) //
    HayesArtinSchreierChain q ((c.1 : F) ^ (q-1)) c.2.1 ∧
      HayesArtinSchreierChain q (((c.1⁻¹ : Fˣ) : F) ^ (q-1)) c.2.2}

end HereditaryAtomicity.PrimeCounterexample

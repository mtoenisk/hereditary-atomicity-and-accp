import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Subring
import Mathlib.RingTheory.Localization.FractionRing

/-! # Prime-field algebra structures on arithmetic subrings and their fractions -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedPrimeAlgebra

noncomputable section

scoped instance subring {p : ℕ} {D : Type*} [CommRing D] [CharP D p] (A : Subring D) :
    Algebra (ZMod p) A := ZMod.algebra A p

scoped instance fraction {p : ℕ} (A : Type*) [CommRing A] [IsDomain A] [CharP A p] :
    Algebra (ZMod p) (FractionRing A) := by
  let : CharP (FractionRing A) p := IsFractionRing.charP_of_isFractionRing A p
  exact ZMod.algebra (FractionRing A) p

end

end HereditaryAtomicity.PrimeCounterexample.MixedPrimeAlgebra

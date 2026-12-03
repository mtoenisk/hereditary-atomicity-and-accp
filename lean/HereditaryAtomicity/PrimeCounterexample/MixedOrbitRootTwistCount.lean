import HereditaryAtomicity.PrimeCounterexample.MixedOrbitRootLabels
import HereditaryAtomicity.PrimeCounterexample.MixedIrreducibleTwistCount

/-! # Exact cyclic twist count on a specialized orbit product -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrbitRootLabels

open Polynomial MixedChebotarevTwists
open scoped Polynomial

variable {K L E : Type*} [Field K] [Fintype K] [Field L] [Field E] [Fintype E]
  [Algebra K L] [FiniteDimensional K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]

/-- For the genuine orbit product and its factor labels, the cyclic twist has
d frames above an irreducible specialization, and zero above a reducible one. -/
theorem card_cyclic_orbit_rootFrames {P : K[X]} {Q : L[X]} (hprod : IsOrbitProduct P Q)
    (hsep : P.Separable) (hsp : (P.map (algebraMap K E)).Splits) (hm : Q.Monic) {d r : ℕ}
    (hr : Module.finrank K L = r+1) (hdeg : Q.natDegree = d) (hd : 0 < d) :
    Nat.card (TwistedRootFrame P Prod.fst (numberedLabel hprod hsep (E := E) hr)
      (cyclicRotation d r).val 1) =
        @ite ℕ (Irreducible P) (Classical.propDecidable _) d 0 := by
  have hQpos : 0 < Q.natDegree := hdeg.symm ▸ hd
  exact card_cyclic_rootFrames P (monic_of_orbit hprod hm)
    (hQpos.trans_le (natDegree_le_of_orbit hprod hsep)) hsep hsp hd _
    (numberedRootFrameOfDegree hprod hsep hsp hr hdeg) (numberedLabel_frobenius hprod hsep hr)
    (cyclicRotation d r) (cyclicRotation_full _ _)

end HereditaryAtomicity.PrimeCounterexample.MixedOrbitRootLabels

import HereditaryAtomicity.PrimeCounterexample.MixedTaggedSheetTransport

/-! # A common constant-field period for all lifts of the residue rotation -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedTaggedSheetTransport

open MixedFrobeniusDensity

variable {I : Type*} (r d : I → ℕ)

/-- The order of the group of all sheet permutations controls every
arithmetic twist simultaneously. -/
def uniformPeriod := Nat.card (Equiv.Perm (Numbers r d))

theorem uniformPeriod_pos [Finite I] : 0 < uniformPeriod r d := Nat.card_pos

/-- Every lift of the label rotation has period dividing any chosen
constant-field degree divisible by the same positive integer. -/
theorem nextNumber_pow_of_uniformPeriod_dvd {M : ℕ} (hm : uniformPeriod r d ∣ M)
    (v : (i : I) → Coset (d i) (r i)) : nextNumber r d v ^ M = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard (nextNumber r d v)).trans hm)

end HereditaryAtomicity.PrimeCounterexample.MixedTaggedSheetTransport

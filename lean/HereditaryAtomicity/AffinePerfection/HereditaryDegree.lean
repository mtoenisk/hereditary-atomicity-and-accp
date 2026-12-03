import Mathlib.Algebra.CharP.Subring
import HereditaryAtomicity.AffinePerfection.Basic
import HereditaryAtomicity.CharP.FiniteCharacterACCP

/-!
# Hereditary ACCP in absolute transcendence degree at most one

Transcendence degree decreases on passing to the fraction field of a unital
subring. Thus finite character only needs to be verified for subrings whose
fraction fields have degree exactly one.
-/

noncomputable section

namespace HereditaryAtomicity.AffinePerfection

variable {R : Type*} [CommRing R] [IsDomain R] (p : ℕ) [CharP R p]

local instance degreeFractionChar (A : Type*) [CommRing A] [IsDomain A] [CharP A p] :
    CharP (FractionRing A) p := IsFractionRing.charP_of_isFractionRing A p

local instance degreePrimeAlgebra (A : Type*) [CommRing A] [CharP A p] :
    Algebra (ZMod p) A := ZMod.algebra A p

/-- The inclusion of any unital subring extends to an embedding of its
fraction field over the prime ring. -/
theorem subring_fractionRing_trdeg_le (S : Subring R) :
    Algebra.trdeg (ZMod p) (FractionRing S) ≤ Algebra.trdeg (ZMod p) (FractionRing R) := by
  let f : FractionRing S →+* FractionRing R :=
    IsFractionRing.map (j := S.subtype) Subtype.val_injective
  let g : FractionRing S →ₐ[ZMod p] FractionRing R :=
    { f with
      commutes' := fun c => RingHom.congr_fun
        (Subsingleton.elim (f.comp (algebraMap (ZMod p) (FractionRing S)))
          (algebraMap (ZMod p) (FractionRing R))) c }
  exact trdeg_le_of_injective g g.injective

/-- For a hereditarily atomic domain of absolute transcendence degree at most
one, finite character in every degree-one subring gives hereditary ACCP. -/
theorem hereditarilyACCP_of_trdeg_le_one_of_subring_finite_character [Fact p.Prime]
    (htr : Algebra.trdeg (ZMod p) (FractionRing R) ≤ 1)
    (hHA : Factorization.IsHereditarilyAtomic R)
    (hfinite : ∀ S : Subring R, Algebra.trdeg (ZMod p) (FractionRing S) = 1 →
      ∀ a : S, a ≠ 0 → Set.Finite {M : MaximalSpectrum S | a ∈ M.asIdeal}) :
    Factorization.IsHereditarilyACCP R := by
  intro S
  rcases lt_or_eq_of_le ((subring_fractionRing_trdeg_le p S).trans htr) with h | h
  · exact (hereditarilyACCP_of_trdeg_zero (R := S) p (Cardinal.lt_one_iff.mp h)).wfDvdMonoid
  · exact CharP.wfDvdMonoid_of_finite_character_of_trdeg_one p h (hHA.subring S) (hfinite S h)

end HereditaryAtomicity.AffinePerfection

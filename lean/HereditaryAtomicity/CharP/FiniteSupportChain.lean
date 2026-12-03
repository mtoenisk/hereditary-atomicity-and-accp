import HereditaryAtomicity.DVRBase.PrimeFieldCommonSupport
import HereditaryAtomicity.DVRBase.CoefficientClientsGALL

/-!
# Strict chains with a top of finite maximal support

The finite-support chain assertion follows by blocking the original chain beyond all transient
centres, so that every new ratio has exactly the nonempty recurrent support.
The characteristic-p common-support theorem then applies to this actual
source chain. Only the top of the given chain needs finite support.
-/

namespace HereditaryAtomicity.CharP

open DVRBase

variable {R : Type*} [CommRing R] [IsDomain R]
variable (p : ℕ) [Fact p.Prime] [CharP R p]

local instance finiteSupportFractionChar : CharP (FractionRing R) p :=
  IsFractionRing.charP_of_isFractionRing R p

/-- A strict nonzero source chain with a top of finite maximal
support contradicts hereditary atomicity in characteristic p and
transcendence degree one. The recurrent centres, the blocking, and the
arithmetic base are constructed; no hypotheses on dimension, Picard classes,
finite character, or the perfection of the fraction field are needed. -/
theorem finite_support_chain_not_hereditarilyAtomic_of_trdeg_one
    (htr : letI := ZMod.algebra (FractionRing R) p;
      Algebra.trdeg (ZMod p) (FractionRing R) = 1)
    (x t : ℕ → R) (hx : ∀ n, x n ≠ 0) (ht : ∀ n, ¬ IsUnit (t n))
    (hstep : ∀ n, x n = x (n + 1) * t n)
    (hfinite : Set.Finite {M : MaximalSpectrum R | x 0 ∈ M.asIdeal}) :
    ¬ Factorization.IsHereditarilyAtomic R := by
  obtain ⟨f, r, _, _, hblocked, hsupport⟩ :=
    exists_sourceChain_recurrent_blocking x t hstep hfinite Set.univ Set.infinite_univ
  exact common_support_not_hereditarilyAtomic_of_trdeg_one p htr
    {M | Set.Infinite {n | t n ∈ M.asIdeal}}
    (recurrent_support_nonempty_of_finite_top x t hstep ht hfinite)
    (fun n => x (f n)) r (fun n => hx (f n)) hblocked hsupport

end HereditaryAtomicity.CharP

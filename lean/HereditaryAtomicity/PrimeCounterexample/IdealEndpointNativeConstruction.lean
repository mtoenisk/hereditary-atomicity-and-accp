import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeRun
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedRegistration
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedReservation

/-! # An actual countable arithmetic run for every prime and dimension -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedGeometricSeed
open scoped MixedPrimeAlgebra Classical

variable (p d : ℕ) [Fact p.Prime] {ℓ b : ℕ} (hl : 0 < ℓ) (hb : 1 < b)
local notation "S₀" => ring p d ℓ b hl
local notation "Ω₀" => ConstantClosure p
local notation "u₀" => retained p d ℓ b hl hb
local instance nativeConstructionInstance1 : Algebra Ω₀ (U p d) := (ambientConstants (Option (Fin d)) Ω₀).toAlgebra

def seedTags : Finset S₀ :=
  (finite_type p d ℓ b hl hb).out.choose

theorem seedTags_generate :
    Algebra.adjoin ℤ (Set.range (Subtype.val : seedTags p d hl hb → S₀)) = ⊤ := by
  rw [Subtype.range_val]
  exact (finite_type p d ℓ b hl hb).out.choose_spec

def onlineRequests (i : ℕ) (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i) :
    Finset (Z.base.A →+* (ConstantClosure p)) := by
  let := finite_type p d ℓ b hl hb
  exact finalResidueRequests Z u₀ (registeredEquations hl hb Z)

/-- The marked exponent, Frobenius degree, raw states, original geometric
projection and all residue requests are chosen together in the same ambient
field. No finite-field selection or affine-stage assumption is an input. -/
theorem exists_registered_run :
    ∃ (ℓ a : ℕ) (hprime : ℓ.Prime) (_large : 101 < ℓ) (_tame : ¬p∣ℓ) (ha : 0 < a)
      (hlb : ℓ ≤ p^a),
      let hb := one_lt_pow₀ (Fact.out : p.Prime).one_lt ha.ne'
      Nonempty (FairRun hprime.pos hb hlb
        (Subtype.val : seedTags p d hprime.pos hb → ring p d ℓ (p^a) hprime.pos)
        (seedTags_generate p d hprime.pos hb) (onlineRequests p d hprime.pos hb)) := by
  obtain ⟨ℓ,a,hprime,hlarge,hne,ha,hlt,hcop⟩ :=
    IdealEndpointSeed.Embedded.exists_parameters p (Fact.out : p.Prime)
  have tame : ¬ p ∣ ℓ := (Fact.out : p.Prime).coprime_iff_not_dvd.mp
    ((Nat.coprime_primes (Fact.out : p.Prime) hprime).mpr hne.symm)
  have hb : 1 < p^a := one_lt_pow₀ (Fact.out : p.Prime).one_lt ha.ne'
  obtain ⟨start⟩ := initial_geometry (p := p) (d := d) hprime.pos ha hlt.le hcop tame
  exact ⟨ℓ,a,hprime,hlarge,tame,ha,hlt.le,
    exists_fair_marked_run hprime.pos hb hlt.le _ (seedTags_generate p d hprime.pos hb)
      (onlineRequests p d hprime.pos hb) tame start⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

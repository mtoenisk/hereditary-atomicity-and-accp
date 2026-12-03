import HereditaryAtomicity.PrimeCounterexample.InterleavedSimpleChart
import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryRounds
import HereditaryAtomicity.PrimeCounterexample.NonnormalEndpointBudget

/-! # The divisor inequalities for the coordinates of the actual signed ordinary stage -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero
variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [CharP Ω p]
local notation "k" => ZMod p

variable {S T : PhysicalStage p C Ω} {i : ℕ} {H : PhysicalHistory S i} {H' : PhysicalHistory T (i+1)}
    (s : ChronologicalRound i S T H H')
private local instance registeredConstants : Fintype s.constants := s.finite

local notation "A" => s.before.raw
local notation "K" => s.before.fields.arithmetic
local notation "e" => PhysicalHistory.e (H.map s.pure.inclusion) (Fin.last i)
local notation "y" => ((s.y:s.ordinary.fields.arithmetic):Ω)
local notation "E" => K⟮y⟯
local notation "v" => s.before.arithmeticValuation
local notation "w" => simpleBoundary s.ordinaryInclusion.arithmetic y s.arithmetic_field

/-- The size gap after the pure step proves positivity on the same
arithmetic field that supplies the registered multiplicity estimates. -/
theorem ChronologicalRound.old_pole (positive : 0<S.rawSize (H.e (Fin.last i))) :
    0 < (v (e:K)).log := by
  have hv : 0<s.before.rawSize e := (s.pure.rawSize_map _).symm ▸ positive
  exact_mod_cast (pos_of_mul_pos_right hv s.before.scale_pos.le)

theorem ChronologicalRound.measured_newton :
    s.protectedChoice.choice.m*(v (e:K)).log.natAbs < s.protectedChoice.choice.m+s.protectedChoice.choice.n := by
  let := s.before.fractionRaw
  have eq : s.protectedChoice.v (algebraMap A (FractionRing A) e)=v (e:K) := by
    rw [s.comparison_valuation]
    change v ((FractionRing.algEquiv A K) (algebraMap A (FractionRing A) e))=v (e:K)
    rw [(FractionRing.algEquiv A K).commutes]
    rfl
  rw [←eq]
  exact s.protectedChoice.choice.newtonDegree

theorem ChronologicalRound.measured_restriction (a : K) :
    w (algebraMap K E a)=(v a)^(s.protectedChoice.choice.m+s.protectedChoice.choice.n) :=
  s.ordinary_ramification (Subfield.inclusion s.before.fields.contains a)
    (Subfield.inclusion s.ordinary.fields.contains (Subfield.inclusion s.ordinaryInclusion.arithmetic a)) rfl

theorem ChronologicalRound.measured_ratio (t : E) (ht : (t:Ω)=y) :
    (w t).log=s.protectedChoice.choice.m*(v (e:K)).log := by
  rw [simpleBoundary_value _ _ _ t (s.y:s.ordinary.fields.arithmetic) ht]
  exact s.ratio_pole (Subfield.inclusion s.ordinary.fields.contains (s.y:s.ordinary.fields.arithmetic)) rfl

/-- The new endpoint has the very same weighted pole at the end of the
finite firing list. This is the uniform lower bound used to descend a
divisor whose ambient size is less than one. -/
theorem ChronologicalRound.measured_endpoint (large : 1≤T.rawSize (H'.e (Fin.last (i+1))))
    (t : E) (ht : (t:Ω)=((s.x:s.ordinary.fields.arithmetic):Ω)) :
    1≤s.ordinary.scale*(w t).log := by
  rw [simpleBoundary_value _ _ _ t (s.x:s.ordinary.fields.arithmetic) ht]
  have post := s.path.extension.size
    (Subfield.inclusion s.ordinary.fields.contains (s.x:s.ordinary.fields.arithmetic))
    (Subfield.inclusion T.fields.contains (H'.e (Fin.last (i+1)):T.fields.arithmetic)) s.stored_last_e.symm
  exact post ▸ large

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

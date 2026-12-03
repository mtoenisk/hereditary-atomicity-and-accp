import HereditaryAtomicity.PrimeCounterexample.MixedScheduledEntin
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveRun
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

/-! # Choosing actual successor cubics without an external counting assumption -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample

namespace MixedAdaptiveTower

open MixedConstantChoice MixedRoundPreparation

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
  {S : Subring U} {i s : ℕ} {Z : State p S i} {u : Fin s → S}

/-- Applies to all three normal constructions because their ordinary selections
use the same prepared list, bounds, and sequential choice of constant fields. -/
theorem Prepared.uniformEntin (B : Prepared Z u) :
    UniformEntin B.P Z.k B.weights.m B.weights.n := by
  have hm := B.weights.m_large
  exact MixedConstantChoice.uniformEntin B.P p (by omega) B.six
    (fun j hj => ⟨B.T.positive j hj,B.bound j hj⟩)

variable {ρ : Type*} [Fintype ρ] {a : ρ → S} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
  {Q : (i : ℕ) → State p S i → Type*}

/-- Every geometric policy has the required uniform arithmetic count at
each prepared round, including policies that depend on earlier choices. -/
theorem policy_count (G : Policy u a ha Q) : Count u a ha Q G :=
  fun _ _ _ B _ _ _ => B.uniformEntin

/-- For a geometric policy and an initial witness the adaptive arithmetic run
can be built with its seed equality, successful cubics and geometric invariants. -/
def certifiedRun [IsAlgClosed U] (G : Policy u a ha Q) (Z₀ : State p S 0) (v₀ : Q 0 Z₀) :
    {V : CertifiedRun G // V.state 0 = Z₀} :=
  chooseCertified G (policy_count G) Z₀ v₀

end MixedAdaptiveTower

namespace IdealEndpointAdaptiveTower

open MixedAdaptiveTower IdealEndpointTaggedSpecialization

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
  [IsAlgClosed U] {S : Subring U} {i ℓ s : ℕ} (Z : Stage p S ℓ i) {u : Fin s → S}

/-- A marked ordinary step chooses its cubic and field on the actual list,
with the same selected component carrying the prescribed ideal power. -/
theorem select_prepared (B : Prepared Z.base u) (q : ℕ)
    (H : MvPolynomial (Fin 4) (ConstantClosure p)) (hℓ : 0 < ℓ)
    (hm : B.weights.m = ℓ*q) (ht : labelPeriod B.P Z.base.k ∣ q) (hH : H ≠ 0) :
    Nonempty (Selected Z B q H) :=
  select Z B q H hℓ hm ht hH B.uniformEntin

end IdealEndpointAdaptiveTower
end HereditaryAtomicity.PrimeCounterexample

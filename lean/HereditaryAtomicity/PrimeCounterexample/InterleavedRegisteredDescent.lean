import HereditaryAtomicity.PrimeCounterexample.InterleavedOrdinaryBudget
import HereditaryAtomicity.PrimeCounterexample.InterleavedProtectedRadical
import HereditaryAtomicity.PrimeCounterexample.InterleavedNormalOrdinary

/-! # Ordinary descent for a registered dividend after a pure extension -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation OrdinaryBasisSize FunctionField FunctionField.Chart CharTwoCounterexample
open scoped Polynomial RatFunc TensorProduct WithZero

variable {p : ℕ} [Fact p.Prime]
variable {A B D K : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A]
    [seedAlg : Algebra (ZMod p)[X] A] [IsScalarTower (ZMod p) (ZMod p)[X] A] [CharP B p]
    [CommRing D] [Field K] [Algebra A K]
    {ι : Type*} [Fintype ι] {j : A →+* D} {e : A} {x y : D}
    {I : ι ↪ Ideal A} {c : Subfield (AlgebraicClosure (ZMod p))} [Fintype c] {i : ℕ}
    (q : InterleavedBlockReturn.Round p j (algebraMap (ZMod p)[X] A X) e x y I c i)

local notation "π" => algebraMap A B
local notation "C" => Ring (π e) (π 0) (q.lower.map π) q.choice.m q.choice.n
local notation "X₁" => endpoint (π e) (π 0) (q.lower.map π) q.choice.m q.choice.n
local notation "Y₁" => ratio (π e) (π 0) (q.lower.map π) q.choice.m q.choice.n

include seedAlg in
set_option maxHeartbeats 800000 in
/-- On a registered function the chosen round supplies radical fibres and
both ordinary degree budgets. The power restriction compares its pole order
with that of the old endpoint, including when earlier pure steps ramified. -/
theorem ordinary_registered_descent
    {A₀ : Type*} [CommRing A₀] [Algebra (ZMod p)[X] A₀] (lift : A₀ →ₐ[(ZMod p)[X]] A)
    (f : A₀) {b : (ZMod p)[X]} (hb : b≠0) (multiple : f ∣ algebraMap (ZMod p)[X] A₀ b) (served : b.natDegree ≤ i)
    (T : Finset A) (registered : lift f ∈ T) (inj : Function.Injective π) (hf : lift f ≠ 0)
    (he : e≠0) (hu : ¬ IsUnit (π e)) (hF : q.lower.natDegree < q.choice.n)
    (v : Valuation K ℤᵐ⁰) (hp : 0 < (v (algebraMap A K e)).log)
    (first : ℕ) (cut : postPureRoundCut π T first v ≤ q.round)
    (k : Type*) [Field k] [Algebra k[X] B] [Module.Finite k[X] B] [FaithfulSMul k[X] B]
    {E : Type*} [Field E] [Algebra k[X] E] [Algebra k⟮X⟯ E] [IsScalarTower k[X] k⟮X⟯ E]
    [_root_.FunctionField k E] [Algebra.IsSeparable k⟮X⟯ E]
    [IsDedekindDomain C] [Algebra C E] [IsFractionRing C E] [IsScalarTower k[X] C E]
    (P : OnePole.RationalInfinity k E)
    (g : Ring e 0 q.lower q.choice.m q.choice.n) (hg : g ∣ algebraMap A _ (lift f)) :
    let w := placeValuation k E (.inr P.point)
    let u := w.comap (algebraMap C E)
    let β := baseChangeEquiv B e 0 q.lower q.choice.m q.choice.n
    PoleClasses (A := B) u X₁ Y₁ q.choice.m q.choice.n →
    ((q.choice.m+q.choice.n : ℕ) : ℝ)*(u Y₁).log = q.choice.m*((u (algebraMap B C (π e))).log : ℝ) →
    (u (β (1 ⊗ₜ[A] g))).log < (u X₁).log →
    (∃ r > 0, ∀ a : A, u (algebraMap B C (π a))=(v (algebraMap A K a))^r) →
    ∃ (d : A) (a : ℕ), d ∣ lift f ∧ g = algebraMap A _ d * ratio e 0 q.lower q.choice.m q.choice.n ^ a := by
  intro w u β classes balance small res
  obtain ⟨r,hr,hres⟩ := res
  obtain ⟨_,hRn,room,growth⟩ := postPureRoundCut_spec π T first v hp q.choice cut
  apply ordinary_raw_descent_from_curve inj e 0 q.lower k q.choice.m_pos he hu hF P (lift f) hf g hg
    (postPureOrderBound π T) hRn classes balance small room
  · exact ordinary_growth_on_successor v w hr (hres (lift f)) (hres e) (growth _ registered)
  · intro J hJ
    have eq := congrArg (fun z : B => (J.asIdeal.map (algebraMap B
      (Ring (π e) z (q.lower.map π) q.choice.m q.choice.n))).IsRadical) (map_zero π)
    exact eq.mpr (q.normalized_radical_of_seed_multiple rfl lift f hb multiple served hF J.asIdeal hJ)
  · exact ord_le_postPureOrderBound π T _ registered ((map_ne_zero_iff _ inj).mpr hf)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

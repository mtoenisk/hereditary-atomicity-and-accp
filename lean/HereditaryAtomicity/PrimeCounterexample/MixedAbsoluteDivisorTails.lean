import HereditaryAtomicity.PrimeCounterexample.MixedRoundDivisorProperties
import HereditaryAtomicity.PrimeCounterexample.MixedHalfDivisorTails
import HereditaryAtomicity.PrimeCounterexample.MixedAbsoluteRunHalves

/-! # Divisor tails on the literal ordinary and refinement rings of an adaptive run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

open AffinePerfection MixedDivisorDegree MixedDivisorMarking MixedPrincipalSize MixedAffineFormula MixedZeroOrders

variable {ι T U : Type*} [CommRing T] [Nontrivial T] [Field U]

variable {p : ℕ} [Fact p.Prime] [Algebra (ConstantClosure p) U]
    {S : Subring U} {s : ℕ} {u : Fin s → S} {ρ : Type*} [Fintype ρ] {a : ρ → S}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))
local notation "k₀" => ConstantClosure p
variable [Algebra (Seed ι (ConstantClosure p)) U]
    (hs : ∀ i (s : Seed ι (ConstantClosure p)), algebraMap (Seed ι (ConstantClosure p)) U s ∈ Algebra.adjoin (ConstantClosure p) (V.ring i : Set U))
local notation "G" => V.absoluteHalves hs
variable [∀ i, IsIntegrallyClosed (V.absoluteHalves hs i)] [∀ i, IsNoetherianRing (V.absoluteHalves hs i)]
    [∀ i, Module.Finite (Seed ι (ConstantClosure p)) (V.absoluteHalves hs i)] [∀ i, FaithfulSMul (Seed ι (ConstantClosure p)) (V.absoluteHalves hs i)]
    [Algebra T (Seed ι (ConstantClosure p))] [∀ i, Algebra T (V.absoluteHalves hs i)] [∀ i, IsScalarTower T (Seed ι (ConstantClosure p)) (V.absoluteHalves hs i)]
    [∀ i, FaithfulSMul T (V.absoluteHalves hs i)] [∀ i, Algebra.IsIntegral T (V.absoluteHalves hs i)]

/-- The local geometric results on the named old, ordinary, and repaired
stages of this run give tails for its actual ratios and its actual half stages. -/
theorem absolute_divisor_tails (L : NonnegativeAdditiveLength V.unionRing)
    (hseed : L.degree (V.e 0) = 8)
    (hsize : ∀ i, (((V.round i).prep.weights.m + (V.round i).prep.weights.n : ℕ) : ℝ) * L.degree (V.y i) =
      (V.round i).prep.weights.m * L.degree (V.e i))
    (enum : ℕ → T) (surj : Function.Surjective enum)
    (ordinary : ∀ i, OrdinaryDivisorRound (V.absoluteRings hs i) (V.absoluteOrdinaryRing hs i)
      (V.y i : U) enum i (V.round i).prep.weights.m (V.round i).prep.weights.n (L.degree (V.e i)))
    (refinement : ∀ i, RefinementDivisorRound (V.absoluteOrdinaryRing hs i) (V.absoluteRings hs (i+1))) :
    MixedUnionSize.DivisorTails G (fun j => j%2=0) (V.absoluteHalfCoordinate hs) := by
  let incl (j : ℕ) := (G).monotone (Nat.le_succ j)
  have even (j : ℕ) (hj : j%2=0) :
      OrdinaryDivisorRound (G j) (G (j+1)) (V.y (j/2) : U) enum (j/2)
        (V.round (j/2)).prep.weights.m (V.round (j/2)).prep.weights.n (L.degree (V.e (j/2))) := by
    have h : j = 2*(j/2) := by omega
    rw [show G j = V.absoluteRings hs (j/2) from (congrArg G h).trans (V.absoluteHalf_even hs (j/2)),
      show G (j+1) = V.absoluteOrdinaryRing hs (j/2) by
        exact congrArg (fun n => G (n+1)) h |>.trans (V.absoluteHalf_odd hs (j/2))]
    exact ordinary _
  have odd (j : ℕ) (hj : j%2≠0) : RefinementDivisorRound (G j) (G (j+1)) := by
    have ho : j=2*(j/2)+1 := by omega
    have he : j+1=2*(j/2+1) := by omega
    rw [show G j = V.absoluteOrdinaryRing hs (j/2) from (congrArg G ho).trans (V.absoluteHalf_odd hs (j/2)),
      show G (j+1) = V.absoluteRings hs (j/2+1) from (congrArg G he).trans (V.absoluteHalf_even hs (j/2+1))]
    exact refinement _
  exact V.half_divisor_tails G L hseed hsize enum surj (V.absoluteHalfCoordinate hs)
    (fun j hj => (even j hj (incl j)).1)
    (fun j hj => ⟨(odd j hj (incl j)).1,(odd j hj (incl j)).2.1⟩)
    (fun j hj => (odd j hj (incl j)).2.2)
    (fun j hj => (even j hj (incl j)).2)

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

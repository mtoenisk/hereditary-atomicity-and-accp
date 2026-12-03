import HereditaryAtomicity.PrimeCounterexample.MixedAbsoluteRunBlocks
import HereditaryAtomicity.PrimeCounterexample.MixedFairFactorization
import HereditaryAtomicity.PrimeCounterexample.MixedEndpointSize
import HereditaryAtomicity.PrimeCounterexample.MixedSeedHyperplane

/-! # Fair arithmetic factorization using sizes at absolute geometric stages -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open MixedDivisorDegree MixedPrincipalSize MixedEndpoints MixedPoints CharTwoCounterexample
open scoped MixedPrimeAlgebra WithZero
variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [CharP U p]
  [Algebra (ZMod p) U] [Algebra (ConstantClosure p) U]
  {S : Subring U} [Algebra.FiniteType ℤ S] {u : Fin s → S} {ρ : Type*} [Fintype ρ]
  {a : ρ → S} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
  {Q : (i : ℕ) → State p S i → Type*} {policy : Policy u a ha Q}
  {eligible : ∀ i, State p S i → U → Prop}
  (T : FairRun policy eligible (fun _ _ r => RefinedChildren r))
local notation "Ω" => ConstantClosure p
local notation "R" => Seed (Fin (s+1)) Ω
variable [Algebra (Seed (Fin (s+1)) (ConstantClosure p)) U] [IsScalarTower (ConstantClosure p) (Seed (Fin (s+1)) (ConstantClosure p)) U] (G : ℕ →o Subalgebra (Seed (Fin (s+1)) (ConstantClosure p)) U)
  (hG : T.unionRing ≤ (StageUnion.ring G).toSubring)
  [∀ i, IsIntegrallyClosed (G i)] [∀ i, Module.Finite (Seed (Fin (s+1)) (ConstantClosure p)) (G i)] [∀ i, FaithfulSMul (Seed (Fin (s+1)) (ConstantClosure p)) (G i)]
private local instance (i : ℕ) : Algebra (FractionRing R) (FractionRing (G i)) :=
  FractionRing.liftAlgebra R (FractionRing (G i))
variable [∀ i, Algebra (ConstantClosure p) (G i)] [∀ i, IsScalarTower (ConstantClosure p) (Seed (Fin (s+1)) (ConstantClosure p)) (G i)]
  [∀ i, Algebra.IsSeparable (FractionRing (Seed (Fin (s+1)) (ConstantClosure p))) (FractionRing (G i))]
  [Algebra (ConstantClosure p) (StageUnion.ring G)] [IsScalarTower (ConstantClosure p) (Seed (Fin (s+1)) (ConstantClosure p)) (StageUnion.ring G)]
local notation "L" => T.absoluteLength G hG

/-- The boundary at infinity, ratio orders and all norm sizes may be
computed after the single absolute extension of constants. Only the
coefficient in a small divisor block is taken in the arithmetic constants. -/
theorem FairRun.conclusion_of_absolute
    (source : MvPolynomial (Fin (s+1)) (ZMod p) ≃+* S)
    (start : Run.EndpointProjection (T.state 0) u) (tags : ∀ i, T.BoundedTags i)
    (normal : ∀ i, IsIntegrallyClosed (T.ring i)) (radical : ∀ i, IsRadical (T.state i).endpoint)
    (fibres : T.OrdinaryFibres) (old : ∀ i, T.ring i ≤ (G (2*i)).toSubring)
    (ratio : ∀ i, (T.y i : U) ∈ G (2*i+1))
    (seed : ∃ j : Fin (s+1), (T.e 0 : U) = algebraMap R U (MvPolynomial.X j))
    (balance : ∀ i, (((T.round i).prep.weights.m+(T.round i).prep.weights.n : ℕ) : ℝ) *
      size (ι := Fin (s+1)) (k := Ω) (G (2*i+1)) ⟨(T.y i : U),ratio i⟩ =
      (T.round i).prep.weights.m * size (ι := Fin (s+1)) (k := Ω) (G (2*i))
        ⟨(T.e i : U),old i (T.state i).endpoint.property⟩)
    (qualifies : ∀ i (z : T.ring i), 5 ≤ (L).degree (T.intoUnion i z) →
      (∀ b : FractionRing (T.ring i), b^p ≠ algebraMap _ _ z) → eligible i (T.state i) z)
    (sep : ∀ i, letI := (T.fractionStep i).toAlgebra
      Algebra.IsSeparable (FractionRing (T.ring i)) (FractionRing (T.ring (i+1))))
    (unique : ∀ i, ∃ q : BoundaryFibre (ι := Fin (s+1)) (k := Ω) (G i), ∀ t, t = q)
    (tensor : ∀ i, (T.state i).geometricallyIntegral)
    (coord : ∀ j, G (j+1)) (hcval : ∀ j, j%2 = 0 → (T.y (j/2) : U) = (coord j : U))
    (tails : MixedUnionSize.DivisorTails G (fun j => j%2 = 0) coord) :
    Conclusion p (s+1) T.unionRing T.e := by
  have hc := T.toRun.absoluteLength_zero_integral G hG unique
  have inject : Set.InjOn (fun j : ℕ => j/2) {j | j%2 = 0} := by
    intro i hi j hj h
    change i%2 = 0 at hi
    change j%2 = 0 at hj
    change i/2 = j/2 at h
    omega
  have small := T.toRun.absolute_small_blocks_of_tails G hG tensor unique _ coord _ inject hcval tails
  obtain ⟨j,hj⟩ := seed
  have init := (T.toRun.absoluteLength_stage G hG 0 (T.e 0)
    (algebraMap R (G 0) (MvPolynomial.X j)) hj).trans
    (size_seed_coordinate (ι := Fin (s+1)) (k := Ω) (G 0) j)
  have eq (i : ℕ) : (L).degree (T.y i) = (L).degree (T.e i) * ((T.round i).prep.weights.m : ℝ) /
      ((T.round i).prep.weights.m+(T.round i).prep.weights.n : ℕ) := by
    have hn : 0 < (T.round i).prep.weights.m := Nat.zero_lt_of_lt (T.round i).prep.weights.m_large
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.add_pos_left hn _)))).mpr
    rw [T.toRun.absoluteLength_stage G hG (2*i+1) (T.y i) ⟨(T.y i : U), ratio i⟩ rfl,
      T.toRun.absoluteLength_stage G hG (2*i) (T.e i) ⟨(T.e i : U),old i (T.state i).endpoint.property⟩ rfl]
    simpa only [mul_comm] using balance i
  have poles (i : ℕ) : ∃ v : Valuation (FractionRing (T.stage i)) ℤᵐ⁰,
      ∀ z : T.stage i, ¬ IsIntegral (ZMod p) (z : T.unionRing) →
        0 < (v (algebraMap (T.stage i) _ z)).log := by
    let f := (Subring.inclusion (old i)).comp (T.stageEquiv i).symm.toRingHom
    have hf : Function.Injective f := (Subring.inclusion_injective (old i)).comp (T.stageEquiv i).symm.injective
    obtain ⟨q,hq⟩ := unique (2*i)
    obtain ⟨v,hv⟩ := exists_arithmetic_pole (G (2*i)) f hf q hq
    refine ⟨v,fun z hz => ?_⟩
    have hn : (z : T.unionRing) ≠ 0 := fun h => hz (h ▸ isIntegral_zero)
    apply hv z (fun h => hn (congrArg Subtype.val h))
    have hpos := lt_of_le_of_ne ((L).nonneg _ hn) (fun h => hz (hc _ hn h.symm))
    exact (T.toRun.absoluteLength_stage G hG (2*i) (z : T.unionRing) (f z) rfl) ▸ hpos
  choose v hv using poles
  exact T.conclusion source start tags normal radical fibres L init eq qualifies sep hc
    (fun z hz _ => small z hz) v hv

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

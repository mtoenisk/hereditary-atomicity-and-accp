import HereditaryAtomicity.PrimeCounterexample.TwoEndpointPolynomialObstruction
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointTowerExample

/-! # Factorization on the actual alternating history from a polynomial seed -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed

open MixedAdaptiveTower MixedPoints MixedRoundPreparation MixedGeometricSeed MixedAdaptiveTower.PolynomialSeed
open CharTwoCounterexample Factorization
open scoped Classical WithZero MixedPrimeAlgebra

variable {p s : ℕ} [Fact p.Prime]
private local instance : Algebra (ConstantClosure p) (Ambient (Fin (s+1)) (ConstantClosure p)) :=
  (constantsMap p s).toAlgebra

private local instance : CharP (Ambient (Fin (s+1)) (ConstantClosure p)) p :=
  charP_of_injective_algebraMap (algebraMap (ConstantClosure p) _).injective p

local notation "U" => Ambient (Fin (s+1)) (ConstantClosure p)

variable {eligible : (i : ℕ) → State p (ring p s) i → Ambient (Fin (s+1)) (ConstantClosure p) → Prop}
    (V : History (retained p s) eligible) (h₀ : V.stage 0 = initialState p s)
local notation "D" => V.run.domain
local notation "k" => FinalConstants p V.C

attribute [local instance] ZMod.algebra

include h₀ in
/-- On the selected arithmetic history, the actual cubic list and the actual
preselection degree bound suffice for Frobenius return. The remaining
geometric tests concern the affine normal rings, the endpoint divisors,
the normalized pole and fixed-dividend descent on these rings. -/
theorem factorization_of_local_geometry
    [normal : ∀ i, IsIntegrallyClosed (V.stage i).A]
    (list : V.IncludesSeedMarks (generators p s) (generate p s))
    (bound : ∀ i, V.BoundedTags i) (L : NonnegativeAdditiveLength D)
    (size : ∀ i (Z : State p (ring p s) i), Z.A → ℝ)
    (hel : ∀ i w, eligible i (V.stage i) w ↔ Eligible p (V.stage i).marked (size i (V.stage i)) w)
    (hs : ∀ i b, size i (V.stage i) b = L.degree (V.run.inc i b))
    (hprotect : ∀ i c, IsRadical (Subring.inclusion (V.run.mono (Nat.zero_le i)) ((V.run.atStage 0).endpoint c)))
    (h8 : ∀ c, L.degree (V.run.ep 0 c) = 8)
    (hratio : ∀ i, let W := (V.choice i).data.weights
      L.degree (V.run.y i) = L.degree (V.run.ep i (colour i)) * W.m / ((W.m+W.n : ℕ) : ℝ))
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (pole : (i : ℕ) → Valuation (FractionRing (V.stage i).A) ℤᵐ⁰)
    (hpos : ∀ i (b : (V.stage i).A), ¬ IsIntegral (ZMod p) (V.run.inc i b) →
      0 < (pole i (algebraMap (V.stage i).A _ b)).log)
    (hsep : ∀ i, letI := (V.run.nextFractionMap i).toAlgebra
      Algebra.IsSeparable (FractionRing (V.run.atStage i).ring) (FractionRing (V.run.atStage (i+1)).ring))
    (small : ∀ x : D, x ≠ 0 → 0 < L.degree x → HasSmallBlockDivisors L k V.run.y x) :
    (ringKrullDim D = (s+1 : ℕ) ∧ Algebra.trdeg (ZMod p) (FractionRing D) = (s+1 : ℕ)) ∧
     IsIntegrallyClosed D ∧ IsHereditarilyAtomic D ∧
     (∀ E : Finset D, E.Nonempty → (∀ x ∈ E, x ≠ 0) → ∃ d : D, IsMaximalCommonDivisor E d) ∧
     IsStronglyAtomicDomain D ∧ ¬ IsWeakACCP D := by
  obtain ⟨hpoint,hdiff⟩ := points_and_shift_of_polynomial_start p s V h₀
  let m i := (V.choice i).data.weights.m
  let M i := m i + (V.choice i).data.weights.n
  have hm i : 0 < m i := Nat.zero_lt_of_lt (V.choice i).data.weights.m_large
  have hM i : 2^(i+4)*m i < M i := (V.choice i).data.weights.loss
  have budget := V.run.pole_budget L (fun c => (hpoint c).1) m M hm hM h8 hratio
  let (i : ℕ) : Algebra.FiniteType ℤ (V.stage i).A :=
    finiteType_of_inclusion (V.stage i).inc (V.stage i).finiteA
  let (i : ℕ) : Algebra.FiniteType (ZMod p) (V.stage i).A := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
    rw [Subsingleton.elim ((algebraMap (ZMod p) (V.stage i).A).comp (algebraMap ℤ (ZMod p)))
      (algebraMap ℤ (V.stage i).A)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let (i : ℕ) : IsIntegrallyClosed (V.run.atStage i).ring := normal i
  let (i : ℕ) : Algebra.FiniteType (ZMod p) (V.run.atStage i).ring :=
    (inferInstance : Algebra.FiniteType (ZMod p) (V.stage i).A)
  refine ⟨dimensions V h₀,V.run.example_of_geometric_inputs (k₀ := ZMod p) L
    (fun z => size z.1 z.2) hel hs hpoint hdiff hprotect m M hm hM h8 hratio hconst pole hpos hsep small ?_⟩
  exact V.elementwise_return list hdiff (initial_projections V h₀) bound L hconst (fun i => (budget i).2.1) small

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed

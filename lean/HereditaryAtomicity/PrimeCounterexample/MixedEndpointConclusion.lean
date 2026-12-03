import HereditaryAtomicity.PrimeCounterexample.MixedEndpointReturn
import HereditaryAtomicity.PrimeCounterexample.MixedEndpointLifts
import HereditaryAtomicity.PrimeCounterexample.MixedDimension
import Mathlib.Algebra.CharP.Subring
import HereditaryAtomicity.PrimeCounterexample.MixedPrimeAlgebra

/-! # Mixed one-endpoint factorization and invariants of all bad subrings -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedEndpoints

open MixedPoints MixedProjection CharTwoCounterexample Factorization
open scoped WithZero
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra

variable {p s : ℕ} [Fact p.Prime] {D : Type} [CommRing D] [IsDomain D] [CharP D p] [Algebra (ZMod p) D]
variable {C : ℕ → IntermediateField (ZMod p) (Geometry p)} [Algebra (FinalConstants p C) D]
variable {A : ℕ → Subring D} {e : (i : ℕ) → A i} {y : (i : ℕ) → A (i+1)}
  {u : Fin s → D} {θ : ℕ → FinalConstants p C} {N : ℕ → ℕ}
variable (T : OrdinaryRounds A (fun i => (e i : D)) (fun i => (y i : D)) u θ N)

/-- Projection margins of the prepared rounds in one fixed overfield. -/
structure ProjectionData {K : Type*} [Field K] [Algebra (FinalConstants p C) K]
    (f : D →ₐ[FinalConstants p C] K) where
  faithful : Function.Injective f
  distinct : Function.Injective θ
  endpoint : ∀ i, Algebra.IsIntegral
    (Algebra.adjoin (FinalConstants p C) (insert (e i : D) (Set.range u))) D
  degree : ℕ → ℕ
  transverse : ∀ i, degree i < N i
  coefficient : ∀ i, 4*degree i ≤ (T.round i).m
  slot : ∀ i, 2*(T.round i).H < (T.round i).m
  exponent : ∀ i, N i ≤ (T.round i).m
  ratio : ∀ i, (T.round i).m ≤ (T.round i).n
  bounded : ∀ (W : ValuationSubring K), (∀ c : FinalConstants p C, algebraMap (FinalConstants p C) K c ∈ W) →
    ∀ i j, j ∈ (T.round i).slots → W.valuation (f ((T.round i).a j : D)) ≤ max
      (W.valuation (f (e i : D))) (transverseMaximum W.valuation (fun j => f (u j))) ^ degree i
  slope : ∀ i, (T.round i).m * N (i+1) * 4 ≤ N i * (T.round (i+1)).m

/-- The arithmetic consequences on the same one-endpoint domain and the
fraction fields and spectra of all its non-ACCP subrings. -/
structure Conclusion (p r : ℕ) [Fact p.Prime] (D : Type) [CommRing D] [IsDomain D] [CharP D p]
    (e : ℕ → D) : Prop where
  hereditary : IsHereditarilyAtomic D
  weakACCP : IsWeakACCP D
  strong : IsStronglyAtomicDomain D
  chain : StrictMono (fun i => Ideal.span {e i})
  nonACCP : ¬ WfDvdMonoid D
  dimension : ringKrullDim D = r
  trdeg : Algebra.trdeg (ZMod p) (FractionRing D) = r
  powers : ∀ S : Subring D, ¬ WfDvdMonoid S → ∀ z : D, ∃ n : ℕ, z ^ (p^n) ∈ S
  subrings : ∀ S : Subring D, ¬ WfDvdMonoid S →
    ringKrullDim S = r ∧ Algebra.trdeg (ZMod p) (FractionRing S) = r ∧
    Algebra.IsIntegral S D ∧ IsPurelyInseparable (FractionRing S) (FractionRing D) ∧
      IsHomeomorph (PrimeSpectrum.comap S.subtype)

theorem conclusion_of_mixed_rounds [∀ i, Algebra.FiniteType (ZMod p) (A i)]
    [∀ i, IsIntegrallyClosed (A i)] {K : Type*} [Field K] [Algebra (FinalConstants p C) K]
    (f : D →ₐ[FinalConstants p C] K) (P : ProjectionData T f)
    (seed : MvPolynomial (Fin (s+1)) (ZMod p) →+* D) (hsi : Function.Injective seed)
    (hse : seed.IsIntegral) (hint : ∀ i, (A i).subtype.IsIntegral)
    (mono : Monotone A) (cover : ∀ z : D, ∃ i, z ∈ A i)
    (sep : ∀ {r : ℕ} (b : ℕ → BoundedRatioBlock (FinalConstants p C) r), BoundedRatioBlock.Ordered b →
      ∀ f g : D →+* Geometry p, (∀ n, f ((b n).value (fun i => (y i : D))) =
        g ((b n).value (fun i => (y i : D)))) → f = g)
    (lifts : Lifts A e y p mono) (rad : ∀ i, IsRadical (e i)) (he : ∀ i, (e i : D) ≠ 0)
    (L : NonnegativeAdditiveLength D) (hy : ∀ i, 0 < L.degree (y i : D))
    (hc : ∀ z : D, z ≠ 0 → L.degree z = 0 → IsIntegral (ZMod p) z)
    (small : ∀ z : D, z ≠ 0 → 0 < L.degree z →
      HasSmallBlockDivisors L (FinalConstants p C) (fun i => (y i : D)) z)
    (v : (i : ℕ) → Valuation (FractionRing (A i)) ℤᵐ⁰)
    (hpole : ∀ i (x : A i), ¬ IsIntegral (ZMod p) (x : D) →
      0 < ((v i) (algebraMap (A i) _ x)).log)
    (split : ∀ i (z : A i), (∀ w : FractionRing (A i), w^p ≠ algebraMap (A i) _ z) → e i ∣ z →
      ∃ (b c : D) (m n : ℕ), b*c = z ∧ ¬ p ∣ m ∧ p ∣ m+n ∧ b^m+c^n=1 ∧
        Survives A e p b ∧ Survives A e p c) :
    Conclusion p (s+1) D (fun i => (e i : D)) := by
  have ret := T.elementwise_return_of_separates f P.faithful P.distinct P.endpoint P.degree P.transverse
    P.coefficient P.slot P.exponent P.ratio P.bounded P.slope L hy hc small sep
  obtain ⟨ha,hw,hs,hchain,hbad⟩ := factorization_of_endpoint_splits mono cover hint lifts
    rad he T.recurrence L hy hc small v hpole split ret
  obtain ⟨hd,ht⟩ := dimensions_of_mvPolynomial_seed (p := p) (s+1) seed hsi hse
  refine ⟨ha,hw,hs,hchain,hbad,hd,ht,ret,fun S hS => ?_⟩
  obtain ⟨hdS,htS⟩ := dimensions_nonACCP_subring_of_mvPolynomial_seed (s+1) seed hsi hse ret S hS
  exact ⟨hdS,htS,isIntegral_of_elementwise_return S (ret S hS),
    isPurelyInseparable_fractionRing_of_elementwise_return S (ret S hS),
    isHomeomorph_comap_of_elementwise_return S (ret S hS)⟩

end HereditaryAtomicity.PrimeCounterexample.MixedEndpoints

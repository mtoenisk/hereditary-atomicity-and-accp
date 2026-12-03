import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSurvival
import HereditaryAtomicity.CharTwoCounterexample.PoleLength

/-! # Strong atomicity of the alternating tower from its local geometric inputs -/

namespace HereditaryAtomicity.PrimeCounterexample

open Factorization CharTwoCounterexample

variable {D : Type*} [CommRing D] [IsDomain D]

/-- Sampling at even stages gives both strict chains. The retained colour
remains unchanged in the intermediate step and the two ordinary ratios
carry the positive sizes of their own steps. -/
theorem strict_chains_of_alternating_steps
    (L : NonnegativeAdditiveLength D) (e : ℕ → Bool → D) (y : ℕ → D)
    (he : ∀ i b, e i b ≠ 0) (hy : ∀ i, 0 < L.degree (y i))
    (hretain : ∀ i b, b ≠ decide (i % 2 = 1) → e (i+1) b = e i b)
    (hsplit : ∀ i, let b := decide (i % 2 = 1)
      e i b = e (i+1) b * y i) (b : Bool) :
    HasStrictPrincipalIdealChainAt (e 0 b) := by
  let ep := fun j => e (2*j) b
  let t := fun j => y (2*j + b.toNat)
  have hrec (j : ℕ) : ep j = ep (j+1) * t j := by
    have h0 : decide (2*j % 2 = 1) = false := by simp
    have h1 : decide ((2*j+1) % 2 = 1) = true := by simp
    have heq : 2*(j+1) = 2*j+1+1 := by omega
    cases b
    · have h := hsplit (2*j)
      simp only [h0] at h
      dsimp only [ep, t]
      rw [heq, hretain _ false (by rw [h1]; decide)]
      exact h
    · have h := hsplit (2*j+1)
      simp only [h1] at h
      dsimp only [ep, t]
      rw [heq, ← hretain (2*j) true (by rw [h0]; decide)]
      exact h
  refine ⟨ep, rfl, fun i => he _ _, (endpoint_chain L ep t (fun i => he _ _)
    (fun i => hy _) hrec).1⟩

/-- A hereditarily atomic alternating tower with the two ordinary lifts and
the bounded block description of its small divisors has maximal common
divisors of nonempty finite tuples and fails weak ACCP. The surviving
entries of the two colours can be different. -/
theorem two_endpoint_properties_of_geometric_lifts
    {k k₀ F : Type*} [Field k] [Algebra k D] [Field k₀] [Field F] [IsAlgClosed F] [Algebra k₀ F]
    (hHA : IsHereditarilyAtomic D) (L : NonnegativeAdditiveLength D)
    (hsize : ∀ x : D, x ≠ 0 → ¬ IsUnit x → 0 < L.degree x)
    (A : ℕ → Subring D) (hA : Monotone A)
    [∀ i, Algebra k₀ (A i)] [∀ i, Algebra.FiniteType k₀ (A i)]
    (hint : ∀ i, (A i).subtype.IsIntegral)
    (hstage : ∀ s : Finset D, s.Nonempty → ∃ i, ∀ x ∈ s, x ∈ A i)
    (e : (i : ℕ) → Bool → A i) (y : ∀ i, A (i+1))
    (he : ∀ i b, (e i b : D) ≠ 0) (hpos : ∀ i b, 0 < L.degree (e i b : D))
    (hy : ∀ i, 0 < L.degree (y i : D))
    (hred : ∀ i b, IsRadical (e i b))
    (hseed : (e 0 true : D) = (e 0 false : D) - 1)
    (hretain : ∀ i b, b ≠ decide (i % 2 = 1) → (e (i+1) b : D) = e i b)
    (hsplit : ∀ i, let b := decide (i % 2 = 1)
      (e i b : D) = (e (i+1) b : D) * (y i : D))
    (hactive : ∀ i (P : A i →+* F), let b := decide (i % 2 = 1)
      P (e i b) = 0 → ∃ Q : A (i+1) →+* F,
        Q.comp (Subring.inclusion (hA (Nat.le_succ i))) = P ∧ Q (e (i+1) b) = 0)
    (hzero : ∀ i (P : A i →+* F), P (e i (decide (i % 2 = 1))) = 0 →
      ∃ Q : A (i+1) →+* F, Q.comp (Subring.inclusion (hA (Nat.le_succ i))) = P ∧ Q (y i) = 0)
    (hsmall : ∀ w : D, w ≠ 0 → 0 < L.degree w →
      HasSmallBlockDivisors L k (fun i => (y i : D)) w) :
    (∀ s : Finset D, s.Nonempty → (∀ q ∈ s, q ≠ 0) → ∃ d : D, IsMaximalCommonDivisor s d) ∧
      IsStronglyAtomicDomain D ∧ ¬ IsWeakACCP D := by
  have hchain := strict_chains_of_alternating_steps L (fun i b => (e i b : D))
    (fun i => (y i : D)) he hy hretain hsplit
  apply two_endpoint_factorization_properties hHA L A (fun i => e i false)
    (fun i => e i true) hstage (fun i => he _ _) (fun i => he _ _)
    (fun i => hpos _ _) (fun i => hpos _ _) _ (e 0 false) (hchain false) (hseed ▸ hchain true)
  intro j s hfalse htrue hn
  apply residual_floor_of_surviving_colours A e y (fun i => decide (i % 2 = 1))
    L hsize hy hsmall _ j s (fun b => by cases b <;> assumption) hn
  intro j i hji q hq
  exact not_dvd_of_surviving_colour (k₀ := k₀) A hA e y _ hint hretain hactive hzero
    hji q (hred _ _) hq

end HereditaryAtomicity.PrimeCounterexample

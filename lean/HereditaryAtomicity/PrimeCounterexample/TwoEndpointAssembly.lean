import HereditaryAtomicity.PrimeCounterexample.TwoEndpoints

/-! # Factorization in the alternating two-endpoint domain -/

namespace HereditaryAtomicity.PrimeCounterexample

open Factorization

/-- The surviving tuple member may depend on the colour. A lower bound for
common factors of such a tuple gives maximal common divisors of all finite
nonempty tuples and strong atomicity. The two seed chains obstruct weak ACCP. -/
theorem two_endpoint_factorization_properties {D : Type*} [CommRing D] [IsDomain D]
    (hHA : IsHereditarilyAtomic D) (L : NonnegativeAdditiveLength D) {ι : Type*}
    (A : ι → Subring D) (a b : (i : ι) → A i)
    (hstage : ∀ s : Finset D, s.Nonempty → ∃ i, ∀ z ∈ s, z ∈ A i)
    (ha : ∀ i, (a i : D) ≠ 0) (hb : ∀ i, (b i : D) ≠ 0)
    (hposA : ∀ i, 0 < L.degree (a i : D)) (hposB : ∀ i, 0 < L.degree (b i : D))
    (hfloor : ∀ i (t : Finset (A i)), (∃ u ∈ t, ¬ a i ∣ u) → (∃ v ∈ t, ¬ b i ∣ v) →
      (∀ q ∈ t, q ≠ 0) → ∃ δ : ℝ, 0 < δ ∧ ∀ d : D, (∀ q ∈ t, d ∣ (q : D)) →
        ¬ IsUnit d → L.degree d < 1 → δ ≤ L.degree d)
    (z : D) (hz : HasStrictPrincipalIdealChainAt z) (ht : HasStrictPrincipalIdealChainAt (z-1)) :
    (∀ s : Finset D, s.Nonempty → (∀ q ∈ s, q ≠ 0) → ∃ d : D, IsMaximalCommonDivisor s d) ∧
      IsStronglyAtomicDomain D ∧ ¬ IsWeakACCP D := by
  classical
  have hM (s : Finset D) (hs : s.Nonempty) (hn : ∀ q ∈ s, q ≠ 0) :
      ∃ d : D, IsMaximalCommonDivisor s d := by
    obtain ⟨i, hi⟩ := hstage s hs
    exact exists_maximalCommonDivisor_of_two_endpoints L (A i) (a i) (b i) (ha i) (hb i)
      (hposA i) (hposB i) s hs hn hi (hfloor i)
  refine ⟨hM, ⟨hHA.isAtomicDomain, ?_⟩, not_weakACCP_of_two_endpoints z hz ht⟩
  intro x y hx hy
  obtain ⟨d, hd⟩ := hM {x,y} (by simp) (by simpa using And.intro hx hy)
  obtain ⟨q, hq⟩ := hd.1 x (by simp)
  obtain ⟨r, hr⟩ := hd.1 y (by simp)
  have hd0 := left_ne_zero_of_mul (hq ▸ hx)
  exact ⟨d, q, r, hq, hr, (isMaximalCommonDivisor_pair_iff hd0).mp (hq ▸ hr ▸ hd)⟩

end HereditaryAtomicity.PrimeCounterexample

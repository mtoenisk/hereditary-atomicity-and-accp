import HereditaryAtomicity.PrimeCounterexample.CommonDivisorFloor
import HereditaryAtomicity.PrimeCounterexample.EndpointWeakACCP

/-! # Removing the two endpoint powers from a common-stage tuple

In the alternating tower the entry surviving at the first endpoint can differ
from the one surviving at the other. Both are retained by common division.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Factorization

variable {D : Type*} [CommRing D] [IsDomain D]

/-- Remove simultaneous powers of the two endpoints in the stage itself.
The resulting tuple has a (possibly different) indivisible entry for each
endpoint. -/
theorem exists_two_endpoint_residuals (L : NonnegativeAdditiveLength D)
    (A : Subring D) (a b : A) (ha : (a : D) ≠ 0) (hb : (b : D) ≠ 0)
    (hposA : 0 < L.degree (a : D)) (hposB : 0 < L.degree (b : D))
    (s : Finset D) (hs : s.Nonempty) (hn : ∀ x ∈ s, x ≠ 0) (hm : ∀ x ∈ s, x ∈ A) :
    ∃ (i j : ℕ) (q : (x : s) → A),
      (∀ x : s, (x : D) = (a : D) ^ i * (b : D) ^ j * (q x : D)) ∧
      (∃ x : s, ¬ a ∣ q x) ∧ ∃ y : s, ¬ b ∣ q y := by
  classical
  obtain ⟨i, hall, x, hx, qx, hqx, hax⟩ := exists_common_endpoint_power L A a ha hposA s hs hn hm
  choose t ht using fun x : s => hall x x.property
  let r := s.attach.image fun x => (t x : D)
  have htr (x : s) : (t x : D) ∈ r := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
  have hr : r.Nonempty := ⟨_, htr ⟨x, hx⟩⟩
  have hrm (v : D) (hv : v ∈ r) : v ∈ A := by
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
    exact (t w).property
  have hrn (v : D) (hv : v ∈ r) : v ≠ 0 := by
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
    exact right_ne_zero_of_mul (show (a : D) ^ i * (t w : D) ≠ 0 from ht w ▸ hn w w.property)
  obtain ⟨j, hsecond, y, hy, qy, hqy, hby⟩ :=
    exists_common_endpoint_power L A b hb hposB r hr hrn hrm
  choose q hq using fun w : s => hsecond _ (htr w)
  refine ⟨i, j, q, fun w => ?_, ⟨⟨x, hx⟩, ?_⟩, ?_⟩
  · rw [ht w, hq w, mul_assoc]
  · intro hdiv
    have hte : t ⟨x, hx⟩ = qx := by
      apply Subtype.ext
      exact mul_left_cancel₀ (pow_ne_zero i ha) ((ht ⟨x, hx⟩).symm.trans hqx)
    have heq : qx = b ^ j * q ⟨x, hx⟩ := by
      apply Subtype.ext
      simpa only [← hte, Subring.coe_mul, Subring.coe_pow] using hq ⟨x, hx⟩
    exact hax (heq ▸ dvd_mul_of_dvd_right hdiv _)
  · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hy
    refine ⟨w, ?_⟩
    have heq : q w = qy := by
      apply Subtype.ext
      exact mul_left_cancel₀ (pow_ne_zero j hb) ((hq w).symm.trans (hw.trans hqy))
    exact heq ▸ hby

/-- After removing the endpoint powers, geometric survival at each colour
supplies a floor on simultaneous small nonunit divisors. It can use a
different member of the tuple for each of the two survival conditions. -/
theorem exists_maximalCommonDivisor_of_two_endpoints (L : NonnegativeAdditiveLength D)
    (A : Subring D) (a b : A) (ha : (a : D) ≠ 0) (hb : (b : D) ≠ 0)
    (hposA : 0 < L.degree (a : D)) (hposB : 0 < L.degree (b : D))
    (s : Finset D) (hs : s.Nonempty) (hn : ∀ x ∈ s, x ≠ 0) (hm : ∀ x ∈ s, x ∈ A)
    (hfloor : ∀ t : Finset A, (∃ u ∈ t, ¬ a ∣ u) → (∃ v ∈ t, ¬ b ∣ v) →
      (∀ q ∈ t, q ≠ 0) → ∃ δ : ℝ, 0 < δ ∧ ∀ d : D, (∀ q ∈ t, d ∣ (q : D)) →
        ¬ IsUnit d → L.degree d < 1 → δ ≤ L.degree d) :
    ∃ d : D, IsMaximalCommonDivisor s d := by
  classical
  obtain ⟨i, j, q, hq, ⟨u, hu⟩, ⟨v, hv⟩⟩ := exists_two_endpoint_residuals L A a b
    ha hb hposA hposB s hs hn hm
  let t := s.attach.image q
  let c := (a : D)^i * (b : D)^j
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero i ha) (pow_ne_zero j hb)
  have hmem (x : s) : q x ∈ t := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
  have hqn (x : s) : (q x : D) ≠ 0 := right_ne_zero_of_mul (hq x ▸ hn x x.property)
  obtain ⟨δ, hδ, hcost⟩ := hfloor t ⟨q u, hmem u, hu⟩ ⟨q v, hmem v, hv⟩ (by
    intro z hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
    exact fun h => hqn w (congrArg Subtype.val h))
  let r := t.image ((↑) : A → D)
  have hrs : s = r.image (c * ·) := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ (hmem ⟨x,hx⟩), (hq ⟨x,hx⟩).symm⟩
    · intro hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
      exact (hq v).symm ▸ v.property
  have hr : (q u : D) ∈ r := Finset.mem_image_of_mem _ (hmem u)
  obtain ⟨d, hd⟩ := exists_maximalCommonDivisor_of_residual_floor L r c hc hr (hqn u) hδ
    (fun w hw => hcost w fun z hz => hw z (Finset.mem_image_of_mem _ hz))
  exact ⟨c*d, hrs.symm ▸ hd⟩

/-- Once both endpoints of the alternating tower start strict chains, their
being translates by one gives the explicit weak-ACCP obstruction. -/
theorem not_weakACCP_of_two_endpoints (z : D) (hz : HasStrictPrincipalIdealChainAt z)
    (ht : HasStrictPrincipalIdealChainAt (z-1)) : ¬ IsWeakACCP D := by
  apply not_isWeakACCP_of_isCoprime_of_strictChains (x := z) (y := z-1) _ hz ht
  exact ⟨1, -1, by ring⟩

end HereditaryAtomicity.PrimeCounterexample

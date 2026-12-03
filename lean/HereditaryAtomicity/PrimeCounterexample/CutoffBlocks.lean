import HereditaryAtomicity.PrimeCounterexample.DivisorCutoff
import HereditaryAtomicity.PrimeCounterexample.ChainBlocks

/-! # Bounded ratio blocks from cutoff descent

The cutoff coefficient of a sufficiently small nonzero divisor has pole
size strictly below the cutoff lattice spacing. It therefore comes from the
constant field of the union. Only ordinary steps in the descent contribute
to the support. They can be numbered separately from the balanced steps.
-/

namespace HereditaryAtomicity.PrimeCounterexample.DivisorCutoff

open CharTwoCounterexample SmallDivisorDescent StageUnion

variable {R K k : Type*} [CommRing R] [Field K] [Algebra R K] [Field k]
variable {A : ℕ →o Subalgebra R K} [Algebra k (ring A)]

/-- Transfer the cutoff normal form to the ordinary ratios used for block
separation. The scalar may lie in the final constant field. The indexing
map need only be injective on ordinary steps. -/
theorem hasSmallBlockDivisors_of_cutoff
    (L : NonnegativeAdditiveLength (ring A)) (size : K → ℝ)
    (hsize : ∀ x : ring A, L.degree x = size x)
    (ordinary : ℕ → Prop) (u : ∀ i, A (i+1))
    (index : ℕ → ℕ) (hinj : Set.InjOn index {i | ordinary i})
    (t : ℕ → ring A) (ht : ∀ i, ordinary i → t (index i) = inclusion A (i+1) (u i))
    (c N : ℕ) (f : A c) (hf : f ≠ 0)
    (steps : InterleavedDivisorSteps (afterCutoff A c) f (fun i => ordinary (c+i))
      (fun i => u (c+i)) size N)
    {δ : ℝ} (hδ : 0 < δ)
    (hlattice : ∀ b : A c, b ≠ 0 → ∃ n : ℤ, L.degree (inclusion A c b) = δ * n)
    (hconst : ∀ b : A c, b ≠ 0 → L.degree (inclusion A c b) = 0 →
      ∃ α : k, inclusion A c b = algebraMap k (ring A) α) :
    HasSmallBlockDivisors L k t (inclusion A c f) := by
  classical
  refine ⟨N, min 1 δ, lt_min zero_lt_one hδ, ?_⟩
  intro g hg _ hsmall
  obtain ⟨b, s, a, hb, hbsize, hs, _, hprod⟩ :=
    small_divisor_form_after_cutoff A c f hf ordinary u size N steps g hg
      (hsize g ▸ (lt_min_iff.mp hsmall).1)
  have hb0 := ne_zero_of_dvd_ne_zero hf hb
  have him : inclusion A c b ≠ 0 := fun h =>
    hb0 (Subtype.ext (congrArg (fun x : ring A => (x : K)) h))
  have hdeg : L.degree (inclusion A c b) = 0 := by
    apply le_antisymm _ (L.nonneg _ him)
    by_contra! hpos
    have hlo := stage_quantum_le L hδ hlattice him hpos b.property
    have hhi : L.degree (inclusion A c b) ≤ L.degree g := by
      rw [hsize, hsize]
      exact hbsize
    exact (lt_min_iff.mp hsmall).2.not_ge (hlo.trans hhi)
  obtain ⟨α, hα⟩ := hconst b hb0 hdeg
  have hα0 : α ≠ 0 := fun h => him (by simpa [h] using hα)
  let a' := a ∘ Function.invFunOn index {i | ordinary i}
  have hval (i) (hi : i ∈ s) : a' (index i) = a i :=
    congrArg a (hinj.leftInvOn_invFunOn (hs i hi).2.1)
  refine ⟨s.image index, a', α, hα0, ?_, ?_⟩
  · have hform : g = inclusion A c b * ∏ i ∈ s, inclusion A (i+1) (u i) ^ a i := by
      apply Subtype.ext
      change (ring A).val g = (ring A).val (inclusion A c b * ∏ i ∈ s, inclusion A (i+1) (u i) ^ a i)
      simp only [map_mul, map_prod, map_pow]
      exact hprod
    rw [hform, hα, ratioBlock, Finset.prod_image (hinj.mono (fun i hi => (hs i hi).2.1))]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [ht i (hs i hi).2.1, hval i hi]
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [hval i hi]
    exact (hs i hi).2.2

/-- A balanced preparation followed by an ordinary step can be descended
as one round. The ordinary coefficient divides the old dividend in the
prepared ring. Its size is at most the size of the divisor, so the gap
puts it back in the old ring, where integral descent gives divisibility. -/
theorem descend_prepared_round {U V W : Subalgebra R K} (hUV : U ≤ V) (hVW : V ≤ W)
    [IsIntegrallyClosed U] (hint : (Subalgebra.inclusion hUV).toRingHom.IsIntegral)
    (f : U) (hf : f ≠ 0) (t g : W) (size : K → ℝ) (N : ℕ)
    (hmono : ∀ b d : W, d ≠ 0 → b ∣ d → size b ≤ size d)
    (hgap : ∀ b : V, (b : K) ∉ U → 1 ≤ size b)
    (hsmall : size g < 1)
    (hd : ∃ (b : V) (a : ℕ), b ∣ Subalgebra.inclusion hUV f ∧ a ≤ N ∧
      (g : K) = b * (t : K)^a)
    (hg : g ∣ Subalgebra.inclusion (hUV.trans hVW) f) :
    ∃ (b : U) (a : ℕ), b ∣ f ∧ a ≤ N ∧ (g : K) = b * (t : K)^a := by
  obtain ⟨b, a, hb, ha, hform⟩ := hd
  have hfW : Subalgebra.inclusion (hUV.trans hVW) f ≠ 0 :=
    (map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr hf
  have hg0 := ne_zero_of_dvd_ne_zero hfW hg
  have hbg : Subalgebra.inclusion hVW b ∣ g := ⟨t^a, Subtype.ext hform⟩
  have hbU : (b : K) ∈ U := by
    by_contra h
    exact hsmall.not_ge ((hgap b h).trans (hmono _ _ hg0 hbg))
  exact ⟨⟨b, hbU⟩, a, dvd_of_integral_inclusion hUV hint hb, ha, hform⟩

end HereditaryAtomicity.PrimeCounterexample.DivisorCutoff

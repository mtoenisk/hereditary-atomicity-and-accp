import HereditaryAtomicity.CharTwoCounterexample.SmallDivisorDescent
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointPair
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBoundary
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointUnion

/-! # The marked seed pair on the union of the ideal-endpoint tower

The only descent needed for the pair is for divisors of `t` of size less
than one, down to an arbitrary coefficient in the seed. Its weighted pole
order makes that coefficient a scalar. The chart equations are imposed on the
actual finite stages, and reducedness of the extended seed ideal is cofinal.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointPair

open CharTwoCounterexample.StageUnion CharTwoCounterexample.SmallDivisorDescent IdealEndpointSeed Factorization
open scoped nonZeroDivisors

/-- Starting the local divisor estimates at round zero leaves an actual seed
coefficient in the factorization. Stage divisibility is intrinsic, and the
bound is used only on a divisor of the marked element. -/
theorem monomial_from_seed_cutoff {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (A : ℕ →o Subalgebra R K) (hzero : A 0 = ⊥) (z : R) (hz : algebraMap R K z ≠ 0)
    (y : ∀ i, A (i+1)) (size : K → ℝ) (bound : ℕ)
    (steps : InterleavedDivisorSteps A (algebraMap R (A 0) z) (fun _ => True) y size bound)
    (d : ring A) (hdiv : d ∣ algebraMap R (ring A) z) (hsmall : size d < 1) :
    ∃ c : R, ∃ I : Finset ℕ, ∃ a : ℕ → ℕ,
      d = algebraMap R (ring A) c * ∏ i ∈ I, inclusion A (i+1) (y i) ^ a i := by
  have hz' : algebraMap R (A 0) z ≠ 0 := fun h => hz (congrArg Subtype.val h)
  obtain ⟨b,I,a,_,_,_,he⟩ := steps.union_divisor_form hz' d hdiv hsmall
  obtain ⟨c,hc⟩ := Algebra.mem_bot.mp (hzero.le b.property)
  refine ⟨c,I,a,Subtype.ext ?_⟩
  rw [he]
  change _ = algebraMap R K c * (ring A).val (∏ i ∈ I, inclusion A (i+1) (y i) ^ a i)
  rw [hc, map_prod]
  simp only [map_pow]
  rfl

variable {σ k K : Type*} [Field k] [Field K] {ℓ b : ℕ} [Algebra (Coordinates σ k ℓ b) K]

open Classical in
/-- Under the marked geometric descent and pole estimates, the pair in the
actual union is the image of the two named seed elements. -/
theorem bad_pair_of_marked_stages (hℓ : 1 < ℓ) (hℓb : ℓ ≤ b) (hcop : b.Coprime ℓ)
    (A : ℕ →o Subalgebra (Coordinates σ k ℓ b) K)
    (hinj : Function.Injective (algebraMap (Coordinates σ k ℓ b) K))
    (J : ∀ i, Ideal (A i)) (y : ∀ i, A (i+1))
    (hzero : J 0 = (markedIdeal (Parameters σ k) ℓ b).map (algebraMap _ (A 0)))
    (hred : ∀ i, ∃ j ≥ i, ((markedIdeal (Parameters σ k) ℓ b).map (algebraMap _ (A j))).IsRadical)
    (hstep : ∀ i, (J i).map (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom =
      Ideal.span {y i} * J (i+1))
    (L : NonnegativeAdditiveLength (ring A))
    (hy : ∀ i, 0 < L.degree (inclusion A (i+1) (y i)))
    (hsize : ∀ c : Coordinates σ k ℓ b, c ≠ 0 →
      L.degree (algebraMap _ (ring A) c) = (poleOrder (by omega : 0 < ℓ) c : ℝ)/2)
    (hbase : A 0 = ⊥) (size : K → ℝ) (hcompat : ∀ d : ring A, size d = L.degree d)
    (bound : ℕ) (steps : InterleavedDivisorSteps A (algebraMap _ (A 0) (t (Parameters σ k) ℓ b))
      (fun _ => True) y size bound) :
    let t' := algebraMap _ (ring A) (t (Parameters σ k) ℓ b)
    let s' := algebraMap _ (ring A) (s (Parameters σ k) ℓ b)
    BadResidualPair t' s' ∧ (∀ d, ¬ IsMaximalCommonDivisor ({t',s'} : Finset (ring A)) d) ∧
      ¬ IsStronglyAtomicDomain (ring A) ∧ ¬ IsWeakACCP (ring A) := by
  classical
  let R := Coordinates σ k ℓ b
  let D := ring A
  let f : R →+* D := algebraMap R D
  let T := t (Parameters σ k) ℓ b
  let S := s (Parameters σ k) ℓ b
  let E := markedIdeal (Parameters σ k) ℓ b
  let U (i : ℕ) := (J i).map (inclusion A i).toRingHom
  let u (i : ℕ) := inclusion A (i+1) (y i)
  have hℓ0 : 0 < ℓ := by omega
  have hb : 1 < b := hℓ.trans_le hℓb
  have hf : Function.Injective f := fun _ _ h => hinj (congrArg Subtype.val h)
  have ht : T ≠ 0 := t_ne_zero _ hℓ0
  have ht' : f T ≠ 0 := (map_ne_zero_iff _ hf).mpr ht
  have hv := weightedValuation_isBoundary (σ := σ) (k := k) hℓ0 hb hcop
  have hs : S ≠ 0 := by
    intro hz
    have h := hv.root_value hb
    rw [show s (Parameters σ k) ℓ b = 0 from hz, map_zero, zero_pow hℓ0.ne'] at h
    exact pow_ne_zero _ (zero_lt_one.trans hv.outside).ne' h.symm
  have hU : U 0 = E.map f := by
    dsimp only [U]
    rw [hzero, Ideal.map_map]
    rfl
  have hgens : E.map f = Ideal.span {f T,f S} := by
    simp only [E, markedIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, T, S]
  have hp : (Ideal.span ({f T, f S} : Set D)) ^ ℓ = Ideal.span {f T} := by
    rw [← hgens, ← Ideal.map_pow, show E ^ ℓ = _ from markedIdeal_pow (Parameters σ k) hℓ0 hℓb,
      Ideal.map_span, Set.image_singleton]
  have hTsize : L.degree (f T) / (ℓ : ℝ) < 1 := by
    rw [show L.degree (f T) = _ from hsize T ht, hv.order_t hℓ0 hb hcop]
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hℓ0)).mpr
    linarith [show (0 : ℝ) < ℓ from Nat.cast_pos.mpr hℓ0]
  obtain ⟨hErad,hEinv⟩ := IdealEndpointUnion.marked_union A hℓ0 hℓb hinj hred
  have hmon : ∀ d : D, d ∣ f T → d ∣ f S → ∃ I : Finset ℕ, ∃ a : ℕ → ℕ,
      Associated d (∏ i ∈ I, u i ^ a i) := by
    intro d hdt hds
    apply monomial_of_marked_descent L hℓ0 ht' hp hTsize u f.range _ ht' _ hdt hds
    · rintro ⟨z, c, rfl⟩ hz hnon
      change f c ≠ 0 at hz
      change ¬ IsUnit (f c) at hnon
      change 1 ≤ L.degree (f c)
      have hc : c ≠ 0 := fun he => hz (by rw [he, map_zero])
      by_contra! hsmall
      have hpo : poleOrder hℓ0 c < ℓ := by
        rw [show L.degree (f c) = _ from hsize c hc] at hsmall
        have htwo : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
        exact_mod_cast (by linarith : (poleOrder hℓ0 c : ℝ) < ℓ)
      obtain ⟨a, ha⟩ := eq_scalar_of_order_lt hℓ0 hℓb hpo
      have ha0 : a ≠ 0 := by rintro rfl; exact hc (by simpa using ha)
      exact hnon (ha ▸ (((isUnit_iff_ne_zero.mpr ha0).map MvPolynomial.C).map (scalars _ ℓ b)).map f)
    · intro x hxt hx
      obtain ⟨c,I,a,he⟩ := monomial_from_seed_cutoff A hbase T
        ((map_ne_zero_iff _ hinj).mpr ht) y size bound steps x hxt ((hcompat x).trans_lt hx)
      exact ⟨⟨f c,c,rfl⟩,I,a,he⟩
  have hfacts := bad_seed_pair ht' ((map_ne_zero_iff _ hf).mpr hs) u U (hU.trans hgens)
    (hU ▸ hErad) (hU ▸ hEinv)
    (fun i hu => (hy i).ne' (L.map_unit _ hu))
    (fun i => (IdealEndpointUnion.ideal_step_in_union A J y hstep i).symm) hmon
  refine ⟨hfacts.1, fun d h => hfacts.2.1 d ?_, hfacts.2.2⟩
  simp only [IsMaximalCommonDivisor, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  exact h

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointPair

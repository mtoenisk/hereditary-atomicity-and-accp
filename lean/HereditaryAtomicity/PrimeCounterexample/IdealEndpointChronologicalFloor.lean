import HereditaryAtomicity.PrimeCounterexample.IdealEndpointScheduleFloor
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointPair

/-! # Marked-ideal floors with the repair after the ordinary round -/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

/-- The principal-power generator splits as H = H' y^ℓ. The
intrinsic norm formula M·λ(y)=q·λ(H) and m=ℓq therefore give the exact
recurrence for the normalized marked endpoint λ(H)/ℓ. -/
theorem marked_pole_step {D : Type*} [CommRing D] [IsDomain D]
    (L : NonnegativeAdditiveLength D) {H H' y : D} {ℓ m q M : ℕ}
    (hℓ : ℓ ≠ 0) (hM : M ≠ 0) (hm : m = ℓ*q) (hy : y ≠ 0) (hH : H' ≠ 0)
    (split : H = H'*y^ℓ) (degree : (M : ℝ)*L.degree y = q*L.degree H) :
    L.degree H'/(ℓ : ℝ) = L.degree H/(ℓ : ℝ) -
      (L.degree H/(ℓ : ℝ))*(m : ℝ)/(M : ℝ) := by
  have he := congrArg L.degree split
  rw [L.map_mul _ _ hH (pow_ne_zero _ hy),L.map_pow _ hy] at he
  rw [hm,Nat.cast_mul]
  have hℓ' : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hz : L.degree y = (q : ℝ)*L.degree H/M := (eq_div_iff hM').mpr ((mul_comm ..).trans degree)
  rw [hz] at he
  rw [show L.degree H' = L.degree H - (ℓ : ℝ)*((q : ℝ)*L.degree H/M) by linarith only [he]]
  field_simp

/-- The poles and the ideal minima in the actual order of a repair schedule.
The ordinary step consumes its recorded fraction and the following balanced
step preserves the remaining floor before the next round. -/
theorem marked_floor_after_repair {ℓ : ℕ} (hℓ : 16 ≤ ℓ) (m M : ℕ → ℕ)
    (hm : ∀ i, 0 < m i) (hM : ∀ i, 2^(i+4)*m i < M i)
    (τ : ℕ → ℝ) (h0 : τ 0 = 1/2)
    (step : ∀ i, τ (i+1) = τ i-(τ i*(m i : ℝ))/(M i : ℝ))
    {A B : ℕ → Type*} [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
    (J : ∀ i, Ideal (A i)) (K : ∀ i, Ideal (B i)) (size : ∀ i, A i → ℝ)
    (ordinarySize : ∀ i, B i → ℝ)
    (seed : ∀ z ∈ J 0, z ≠ 0 → (ℓ : ℝ)/2 ≤ size 0 z)
    (ordinary : ∀ i (u : ℝ), 0 ≤ u → (∀ c ∈ J i, c ≠ 0 → u ≤ size i c) →
      ∀ z ∈ K i, z ≠ 0 → (1-(m i : ℝ)/(M i : ℝ))*u ≤ ordinarySize i z)
    (repair : ∀ i (u : ℝ), 0 ≤ u → (∀ c ∈ K i, c ≠ 0 → u ≤ ordinarySize i c) →
      ∀ z ∈ J (i+1), z ≠ 0 → u ≤ size (i+1) z)
    (i : ℕ) : 7/16 < τ i ∧ τ i ≤ 1/2 ∧ (∀ z ∈ J i, z ≠ 0 → 7 < size i z) ∧
      (∀ z ∈ K i, z ≠ 0 → 7 < ordinarySize i z) ∧
      (∀ z ∈ J i, z ≠ 0 → (ℓ : ℝ)*τ i ≤ size i z) ∧
      (∀ z ∈ K i, z ≠ 0 → (ℓ : ℝ)*τ (i+1) ≤ ordinarySize i z) := by
  let ce (j : ℕ) : ℝ := 1-(m j : ℝ)/(M j : ℝ)
  have positive (j : ℕ) : 0 ≤ ce j := by
    have hmM : m j < M j := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) (hM j)
    have hMr : (0 : ℝ) < M j := by exact_mod_cast (hm j).trans hmM
    exact sub_nonneg.mpr ((div_le_one hMr).mpr (by exact_mod_cast hmM.le))
  have hτ := marked_prefix_floor hℓ m M hm hM τ h0 step J J size size seed
    (fun _ _ _ h => h) (fun j u hu h =>
      repair j (ce j*u) (mul_nonneg (positive j) hu) (ordinary j u hu h))
  have start (j : ℕ) : ∀ z ∈ J j, z ≠ 0 → (ℓ : ℝ)*τ j ≤ size j z := by
    induction j with
    | zero => simpa only [h0,mul_one_div] using seed
    | succ j ih =>
      have hτj : 0 ≤ τ j := by linarith [(hτ j).1]
      have hj := repair j _ (mul_nonneg (positive j) (mul_nonneg (Nat.cast_nonneg ℓ) hτj))
        (ordinary j _ (mul_nonneg (Nat.cast_nonneg ℓ) hτj) ih)
      intro z hz hn
      convert hj z hz hn using 1
      rw [step]
      unfold ce
      ring
  have hn : 0 ≤ τ i := by linarith [(hτ i).1]
  have hh := ordinary i _ (mul_nonneg (Nat.cast_nonneg ℓ) hn) (start i)
  have hℓ' : (16 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hτ' := (hτ (i+1)).1
  have hbig := mul_le_mul_of_nonneg_right hℓ' (show 0 ≤ τ (i+1) by linarith)
  have he : (ℓ : ℝ)*τ (i+1) = ce i * ((ℓ : ℝ)*τ i) := by rw [step]; unfold ce; ring
  have nextBound (z : B i) (hz : z ∈ K i) (hn : z ≠ 0) : (ℓ : ℝ)*τ (i+1) ≤ ordinarySize i z :=
    he.symm ▸ hh z hz hn
  exact ⟨(hτ i).1,(hτ i).2.1,(hτ i).2.2.1,
    fun z hz hn => by linarith only [hbig,hτ',nextBound z hz hn],start i,nextBound⟩

/-- The balanced cutoff is expressed in the principal norm normalization. A
uniform threshold of 5ℓ/16 in the marked normalization is available for all
marked-ideal inputs. -/
theorem scaled_repair_threshold {ℓ : ℕ} (hℓ : 0 < ℓ) {τ μ : ℝ}
    (hτ : 7/16 < τ) (hμ : (ℓ : ℝ)*τ ≤ μ) : (5:ℝ)*ℓ/16 ≤ μ := by
  have h : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have ht := mul_lt_mul_of_pos_left hτ h
  nlinarith only [ht,hμ,h]

theorem canonical_size_at_repair {ℓ : ℕ} (hℓ : 0 < ℓ) {ϕ : ℝ}
    (h : (5:ℝ)*ℓ/16 ≤ ((ℓ : ℝ)/16)*ϕ) : 5 ≤ ϕ := by
  have h' : (0 : ℝ) < (ℓ : ℝ)/16 := by positivity
  apply le_of_mul_le_mul_left ?_ h'
  linarith only [h]


end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

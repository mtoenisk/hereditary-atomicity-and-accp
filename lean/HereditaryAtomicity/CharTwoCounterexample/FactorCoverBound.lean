import HereditaryAtomicity.CharTwoCounterexample.EvenPole
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Pole bounds from the signed basis of a factorization cover

We use additive orders. Shifting the signed exponent interval to start at zero
adds one common rational constant to every order. Classes modulo the integers
distinguish the odd case. In the even case, each corrected pair has one class
modulo half-integers, and different pairs have different such classes.
-/

namespace HereditaryAtomicity.CharTwoCounterexample

/-- Two exponent indices cannot have the same order after adding multiples of
1/d if the numerator of the step, multiplied by d, is coprime to the period. -/
theorem signed_order_classes_separate {N d : ℕ} (hd : d ≠ 0) {a : ℤ}
    (hc : IsCoprime (N : ℤ) ((d : ℤ) * a))
    {i j : Fin N} {m n : ℤ} (h :
      (i.val : ℚ) * a / N + m / (d : ℚ) = (j.val : ℚ) * a / N + n / (d : ℚ)) :
    i = j := by
  have hN : N ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  field_simp [hN, hd] at h
  have hi : (i.val : ℤ) * a * d + m * N = j.val * a * d + n * N := by
    have hq : (i.val : ℚ) * a * d + m * N = j.val * a * d + n * N := by
      linear_combination h
    exact_mod_cast hq
  have hdiv : (N : ℤ) ∣ (i.val - j.val : ℤ) * ((d : ℤ) * a) := by
    refine ⟨n - m, ?_⟩
    linear_combination hi
  have hmod : (j.val : ℤ) ≡ i.val [ZMOD (N : ℤ)] :=
    Int.modEq_iff_dvd.mpr (hc.dvd_of_dvd_mul_right hdiv)
  change (j.val : ℤ) % (N : ℤ) = (i.val : ℤ) % (N : ℤ) at hmod
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)] at hmod
  exact Fin.ext (by exact_mod_cast hmod.symm)

private theorem sum_order_le_of_distinct {E ι : Type*} [Field E]
    (w : AddValuation E (WithTop ℚ)) (s : Finset ι) (t : ι → E)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, t i ≠ 0 → t j ≠ 0 → w (t i) = w (t j) → i = j)
    {i : ι} (hi : i ∈ s) : w (∑ j ∈ s, t j) ≤ w (t i) := by
  classical
  by_cases hz : t i = 0
  · simp [hz]
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image (fun j => w (t j)) ⟨i, hi⟩
  have hjne : w (t j) ≠ ⊤ :=
    ne_top_of_le_ne_top (w.ne_top_iff.mpr hz) (hmin i hi)
  have hsum : w (∑ l ∈ s, t l) = w (t j) := by
    rw [← Finset.add_sum_erase s t hj, w.map_add_eq_of_lt_left]
    apply w.map_lt_sum' (lt_top_iff_ne_top.mpr hjne)
    intro l hl
    obtain ⟨hlj, hls⟩ := Finset.mem_erase.mp hl
    refine lt_of_le_of_ne (hmin l hls) ?_
    intro he
    exact hlj (hsep j hj l hls (w.ne_top_iff.mp hjne)
      (w.ne_top_iff.mp (he ▸ hjne)) he).symm
  rw [hsum]
  exact hmin i hi

/-- The order of a signed-basis sum is at most that of *each* term. Use d=1
and N=2L for odd pole order, or d=2 and N=L for the corrected pairs. -/
theorem signed_sum_order_le {E : Type*} [Field E] (w : AddValuation E (WithTop ℚ))
    {N d : ℕ} (hd : d ≠ 0) {a : ℤ} (hc : IsCoprime (N : ℤ) ((d : ℤ) * a))
    (shift : ℚ) (t : Fin N → E) (s : Finset (Fin N))
    (hord : ∀ i ∈ s, t i ≠ 0 → ∃ m : ℤ,
      w (t i) = (↑(shift + ((i.val : ℚ) * a / N + m / (d : ℚ))) : WithTop ℚ))
    {i : Fin N} (hi : i ∈ s) : w (∑ j ∈ s, t j) ≤ w (t i) := by
  apply sum_order_le_of_distinct w s t _ hi
  intro i hi j hj hit hjt h
  obtain ⟨m, hm⟩ := hord i hi hit
  obtain ⟨n, hn⟩ := hord j hj hjt
  rw [hm, hn, WithTop.coe_inj, add_right_inj] at h
  exact signed_order_classes_separate hd hc h

private theorem odd_half_ne_int (r j : ℤ) : ((2 * r + 1 : ℤ) : ℚ) / 2 ≠ (j : ℚ) := by
  intro h
  rw [div_eq_iff (by norm_num)] at h
  have h' : 2 * r + 1 = j * 2 := by exact_mod_cast h
  omega

/-- Before multiplication by the outer signed power, every nonzero corrected
pair has order in the half-integers. This includes pairs with a missing coefficient. -/
theorem corrected_pair_half_order {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ y : K, y ≠ 0 → ∃ m : ℤ, w (algebraMap K E y) = (↑(m : ℚ) : WithTop ℚ))
    (x : E) (a b c : K) {r : ℤ}
    (hcor : w (x - algebraMap K E c) = (↑(((2 * r + 1 : ℤ) : ℚ) / 2) : WithTop ℚ))
    (hne : algebraMap K E a + algebraMap K E b * x ≠ 0) :
    ∃ m : ℤ, w (algebraMap K E a + algebraMap K E b * x) = (↑((m : ℚ) / 2) : WithTop ℚ) := by
  by_cases hb : b = 0
  · subst b
    simp only [map_zero, zero_mul, add_zero] at hne ⊢
    have ha : a ≠ 0 := fun ha => hne (ha ▸ map_zero _)
    obtain ⟨m, hm⟩ := hold a ha
    refine ⟨2 * m, ?_⟩
    rw [hm, WithTop.coe_inj]
    push_cast
    ring
  have hmin := corrected_pair_order_eq_min w hold x a b c hb hcor (odd_half_ne_int r)
  obtain ⟨n, hn⟩ := hold b hb
  rw [hn, ← WithTop.coe_add] at hmin
  rcases le_total (w (algebraMap K E (a + b * c))) (↑((n : ℚ) + ((2 * r + 1 : ℤ) : ℚ) / 2) :
    WithTop ℚ) with hle | hle
  · rw [min_eq_left hle] at hmin
    have hab : a + b * c ≠ 0 := by
      intro hz
      rw [hz, map_zero, w.map_zero] at hmin
      exact w.ne_top_iff.mpr hne hmin
    obtain ⟨m, hm⟩ := hold _ hab
    refine ⟨2 * m, ?_⟩
    rw [hmin, hm, WithTop.coe_inj]
    push_cast
    ring
  · rw [min_eq_right hle] at hmin
    refine ⟨2 * n + (2 * r + 1), ?_⟩
    rw [hmin, WithTop.coe_inj]
    push_cast
    ring

/-- Odd-pole affine bound. An old coefficient shifts an order by an integer.
A single nonconstant term of order at most -μ bounds the whole expansion. -/
theorem odd_signed_affine_bound {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ y : K, y ≠ 0 → ∃ m : ℤ, w (algebraMap K E y) = (↑(m : ℚ) : WithTop ℚ))
    {N : ℕ} {A : ℤ} (hc : IsCoprime (N : ℤ) A)
    (shift : ℚ) (u : Fin N → E) (coeff : Fin N → K)
    (hu : ∀ i, w (u i) = (↑(shift + (i.val : ℚ) * A / N) : WithTop ℚ))
    (s : Finset (Fin N)) {i : Fin N} (hi : i ∈ s) (μ : ℚ)
    (hiord : w (u i * algebraMap K E (coeff i)) ≤ ↑(-μ)) :
    w (∑ j ∈ s, u j * algebraMap K E (coeff j)) ≤ ↑(-μ) := by
  apply le_trans _ hiord
  apply signed_sum_order_le w (d := 1) one_ne_zero (a := A) (by simpa using hc) shift _ s _ hi
  intro j _ hj
  have hcoeff : coeff j ≠ 0 := by
    intro hz
    simp [hz] at hj
  obtain ⟨m, hm⟩ := hold _ hcoeff
  refine ⟨m, ?_⟩
  rw [w.map_mul, hu, hm, ← WithTop.coe_add, WithTop.coe_inj]
  simp [add_assoc]

/-- In even pole order the distinct-pair argument bounds the affine expansion
by each pair. The square correction's odd numerator supplies the two half-integer classes. -/
theorem even_signed_sum_order_le {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ y : K, y ≠ 0 → ∃ m : ℤ, w (algebraMap K E y) = (↑(m : ℚ) : WithTop ℚ))
    {L : ℕ} {A : ℤ} (hc : IsCoprime (L : ℤ) (2 * A))
    (shift : ℚ) (u : Fin L → E) (a b : Fin L → K) (c : K) (x : E)
    (hu : ∀ i, w (u i) = (↑(shift + (i.val : ℚ) * A / L) : WithTop ℚ))
    {r : ℤ} (hcor : w (x - algebraMap K E c) = (↑(((2 * r + 1 : ℤ) : ℚ) / 2) : WithTop ℚ))
    (s : Finset (Fin L)) {i : Fin L} (hi : i ∈ s) :
    w (∑ j ∈ s, u j * (algebraMap K E (a j) + algebraMap K E (b j) * x)) ≤
      w (u i * (algebraMap K E (a i) + algebraMap K E (b i) * x)) := by
  apply signed_sum_order_le w (d := 2) (by decide) (a := A) (by simpa using hc) shift _ s _ hi
  intro j _ hj
  have hne : algebraMap K E (a j) + algebraMap K E (b j) * x ≠ 0 := by
    intro hz
    simp [hz] at hj
  obtain ⟨m, hm⟩ := corrected_pair_half_order w hold x (a j) (b j) c hcor hne
  refine ⟨m, ?_⟩
  rw [w.map_mul, hu, hm, ← WithTop.coe_add, WithTop.coe_inj]
  simp [add_assoc]

/-- Multiplying a basis monomial by an affine coefficient cannot increase its order.
This supplies the raw bounds for nonzero coefficients of positive and negative signed powers. -/
theorem affine_monomial_order_le {E : Type*} [Field E] (w : AddValuation E (WithTop ℚ))
    {c x : E} {μ : ℚ} (hc : w c ≤ 0) (hx : w x ≤ ↑(-μ)) (j : ℕ) :
    w (c * x ^ j) ≤ (↑(-(j : ℚ) * μ) : WithTop ℚ) := by
  rw [w.map_mul, w.map_pow]
  calc
    _ ≤ 0 + j • (↑(-μ) : WithTop ℚ) := add_le_add hc (nsmul_le_nsmul_right hx j)
    _ = _ := by rw [zero_add, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul]; ring

/-- A pair of raw terms loses at most the excess order of the square correction.
The estimate also permits the two original orders to be equal. -/
theorem raw_pair_order_le_with_loss {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ y : K, y ≠ 0 → ∃ m : ℤ, w (algebraMap K E y) = (↑(m : ℚ) : WithTop ℚ))
    (u x : E) (a b c : K) (hb : b ≠ 0) {v loss : ℚ} (hloss : 0 ≤ loss)
    (hx : w x = ↑v) (hcor : w (x - algebraMap K E c) = ↑(v + loss))
    (hq : ∀ m : ℤ, v + loss ≠ (m : ℚ)) :
    w (u * (algebraMap K E a + algebraMap K E b * x)) ≤
      min (w (u * algebraMap K E a)) (w (u * (algebraMap K E b * x))) + ↑loss := by
  let left := algebraMap K E a
  let right := algebraMap K E b * x
  have hbase : w (left + right) ≤ min (w left) (w right) + ↑loss := by
    by_cases he : w left = w right
    · rw [he, min_self]
      apply (corrected_pair_order_eq_min w hold x a b c hb hcor hq).le.trans
      apply (min_le_right _ _).trans
      dsimp [right]
      rw [w.map_mul, hx, add_assoc]
    · rw [w.map_add_of_distinct_val he]
      apply le_add_of_nonneg_right
      exact_mod_cast hloss
  change w (u * (left + right)) ≤ min (w (u * left)) (w (u * right)) + ↑loss
  simp only [w.map_mul]
  calc
    _ ≤ w u + (min (w left) (w right) + ↑loss) := add_le_add_right hbase _
    _ = _ := by
      rcases le_total (w left) (w right) with h | h
      · rw [min_eq_left h, min_eq_left (add_le_add_right h _), add_assoc]
      · rw [min_eq_right h, min_eq_right (add_le_add_right h _), add_assoc]

/-- A doubled pair has signed exponents e and e+L, so at least one raw size is
at least (L/2)μ. Integer exponents in a singleton give at least μ whenever nonzero.
This combines the bounds with the fixed correction loss and the different-pair theorem. -/
theorem even_signed_affine_bound {K E : Type*} [Field K] [Field E] [Algebra K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ y : K, y ≠ 0 → ∃ m : ℤ, w (algebraMap K E y) = (↑(m : ℚ) : WithTop ℚ))
    {L : ℕ} {A : ℤ} (hc : IsCoprime (L : ℤ) (2 * A))
    (shift : ℚ) (u : Fin L → E) (a b : Fin L → K) (c : K) (x : E)
    (hu : ∀ i, w (u i) = (↑(shift + (i.val : ℚ) * A / L) : WithTop ℚ))
    {r : ℤ} {v μ loss : ℚ}
    (hcor : w (x - algebraMap K E c) = (↑(((2 * r + 1 : ℤ) : ℚ) / 2) : WithTop ℚ))
    (hx : w x = ↑v) (hloss : v + loss = ((2 * r + 1 : ℤ) : ℚ) / 2)
    (hpos : 0 ≤ μ) (hnonneg : 0 ≤ loss) (hroom : loss ≤ ((L : ℚ) / 2 - 1) * μ)
    (s : Finset (Fin L)) {i : Fin L} (hi : i ∈ s) (e : ℤ)
    (hnew : (a i ≠ 0 ∧ e ≠ 0) ∨ (b i ≠ 0 ∧ e + L ≠ 0))
    (hleft : a i ≠ 0 → w (u i * algebraMap K E (a i)) ≤ (↑(-(|e| : ℚ) * μ) : WithTop ℚ))
    (hright : b i ≠ 0 → w (u i * (algebraMap K E (b i) * x)) ≤
      (↑(-(|e + L| : ℚ) * μ) : WithTop ℚ)) :
    w (∑ j ∈ s, u j * (algebraMap K E (a j) + algebraMap K E (b j) * x)) ≤ ↑(-μ) := by
  apply (even_signed_sum_order_le w hold hc shift u a b c x hu hcor s hi).trans
  have hsingle (j : ℤ) (hj : j ≠ 0) : -(|j| : ℚ) * μ ≤ -μ := by
    have h₁ : 1 ≤ |j| := by have := abs_pos.mpr hj; omega
    have h₂ : (1 : ℚ) ≤ |(j : ℚ)| := by exact_mod_cast h₁
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) hpos]
  by_cases ha : a i = 0
  · obtain ⟨hb, he⟩ := hnew.resolve_left (fun h => h.1 ha)
    simpa only [ha, map_zero, zero_add] using (hright hb).trans
      (WithTop.coe_le_coe.mpr (by simpa using hsingle (e + L) he))
  by_cases hb : b i = 0
  · obtain ⟨_, he⟩ := hnew.resolve_right (fun h => h.1 hb)
    simpa only [hb, map_zero, zero_mul, add_zero] using (hleft ha).trans
      (WithTop.coe_le_coe.mpr (hsingle e he))
  apply (raw_pair_order_le_with_loss w hold (u i) x (a i) (b i) c hb hnonneg hx
    (hloss.symm ▸ hcor) (hloss.symm ▸ odd_half_ne_int r)).trans
  have hlarge : (L : ℚ) / 2 ≤ |(e : ℚ)| ∨ (L : ℚ) / 2 ≤ |((e + L : ℤ) : ℚ)| := by
    push_cast
    by_contra! h
    have hneg := (abs_lt.mp h.1).1
    have hpos' := (abs_lt.mp h.2).2
    linarith
  rcases hlarge with h | h
  · apply (add_le_add_left ((min_le_left _ _).trans (hleft ha)) _).trans
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hpos]
  · apply (add_le_add_left ((min_le_right _ _).trans (hright hb)) _).trans
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    push_cast at h ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hpos]

/-- The exact cover threshold μ=(L−2)H/(2L) absorbs any fixed loss for all
sufficiently large L whenever the input has a pole. -/
theorem eventually_affine_loss_room {H : ℚ} (hH : 0 < H) (loss : ℚ) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L →
      loss ≤ ((L : ℚ) / 2 - 1) * (((L : ℚ) - 2) * H / (2 * L)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * loss / H + 2)
  refine ⟨max 4 N, fun L hL => ?_⟩
  have h₄ : (4 : ℚ) ≤ L := by exact_mod_cast (le_max_left 4 N).trans hL
  have hN' : (N : ℚ) ≤ L := by exact_mod_cast (le_max_right 4 N).trans hL
  have hc : 8 * loss / H < (L : ℚ) - 2 := by linarith
  have hc' := (div_lt_iff₀ hH).mp hc
  have hμ : H / 4 ≤ ((L : ℚ) - 2) * H / (2 * L) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * (L : ℚ))).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr h₄) hH.le]
  calc
    loss ≤ ((L : ℚ) / 2 - 1) * (H / 4) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hμ (by linarith)

/-- The signed powers of the cover coordinate have exactly the shifted orders
used in both expansions, including negative exponents. -/
theorem signed_power_order {E : Type*} [Field E] (w : AddValuation E (WithTop ℚ))
    {B : E} {v : ℚ} (hB : w B = ↑v) (j : ℤ) :
    w (B ^ j) = (↑((j : ℚ) * v) : WithTop ℚ) := by
  cases j with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    rw [w.map_pow, hB, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul]
  | negSucc n =>
    rw [zpow_negSucc, w.map_inv, w.map_pow, hB, ← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
      WithTop.coe_inj, nsmul_eq_mul]
    push_cast
    ring

private theorem prime_coprime_cover_slots {L H : ℕ} (hp : L.Prime) (hL : 2 < L)
    (hH : 0 < H) (hlt : H < L) : L.Coprime 2 ∧ L.Coprime (L + 2) ∧ L.Coprime H := by
  have h₂ : L.Coprime 2 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hL)
  exact ⟨h₂, by simpa [Nat.coprime_self_add_right] using h₂,
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hH hlt)⟩

/-- Coprimality of the numerator and denominator of the order of B for an odd pole. -/
theorem odd_cover_coprime {L H : ℕ} (hp : L.Prime) (hL : 2 < L)
    (hh : Odd H) (hlt : H < L) :
    IsCoprime ((2 * L : ℕ) : ℤ) (-(((L + 2) * H : ℕ) : ℤ)) := by
  have hH : 0 < H := by obtain ⟨m, hm⟩ := hh; omega
  obtain ⟨h₂, hn, hg⟩ := prime_coprime_cover_slots hp hL hH hlt
  have hodd : Odd (L + 2) := by
    obtain ⟨n, he⟩ := Nat.coprime_two_right.mp h₂
    exact ⟨n + 1, by omega⟩
  have hcop : (2 * L).Coprime ((L + 2) * H) :=
    (hodd.coprime_two_left.mul_right hh.coprime_two_left).mul_left (hn.mul_right hg)
  simpa using hcop.isCoprime.neg_right

/-- Coprimality after removing the factor two from an even pole order H=2h.
The extra multiplier 2 accounts for the half-integral correction. -/
theorem even_cover_coprime {L h : ℕ} (hp : L.Prime) (hL : 2 < L)
    (hh : 0 < h) (hlt : h < L) :
    IsCoprime (L : ℤ) (2 * (-(((L + 2) * h : ℕ) : ℤ))) := by
  obtain ⟨h₂, hn, hg⟩ := prime_coprime_cover_slots hp hL hh hlt
  have hcop : L.Coprime (2 * ((L + 2) * h)) := h₂.mul_right (hn.mul_right hg)
  simpa using hcop.isCoprime.neg_right

end HereditaryAtomicity.CharTwoCounterexample

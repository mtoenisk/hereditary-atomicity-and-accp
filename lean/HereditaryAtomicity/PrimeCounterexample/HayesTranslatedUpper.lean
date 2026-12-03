import HereditaryAtomicity.PrimeCounterexample.HayesTotalRoots

/-! # Recovering a two-sided Hayes estimate from upper bounds for translated classes -/

namespace HereditaryAtomicity.PrimeCounterexample

open Finset

/-- The mass of a single Hayes class counts its extension-field points with weight `|G|`. -/
noncomputable def hayesClassMass (k F : Type*) [Field k] [Fintype k]
    [Field F] [Fintype F] [Algebra k F] (N l r : ℕ) (a : Additive (HayesClassGroup k l r)) : ℕ :=
  Nat.card (HayesClassGroup k l r) * Nat.card {t : Fˣ // extensionPointClass k N l r t = a}

@[simp] theorem hayesClassMass_zero (k F : Type*) [Field k] [Fintype k]
    [Field F] [Fintype F] [Algebra k F] (N l r : ℕ) :
    hayesClassMass k F N l r 0 = hayesIdentityClassMass k F N l r := rfl

variable {k F : Type*} [Field k] [Fintype k] [Field F] [Fintype F] [Algebra k F]

/-- Every nonzero extension element belongs to exactly one Hayes class. -/
theorem sum_hayesClassMass {N : ℕ} (hcard : Fintype.card F = Fintype.card k ^ N) (l r : ℕ) :
    let _ : Fintype (Additive (HayesClassGroup k l r)) := Fintype.ofFinite _
    ∑ a : Additive (HayesClassGroup k l r), hayesClassMass k F N l r a =
      Nat.card (HayesClassGroup k l r) * (Fintype.card k ^ N - 1) := by
  classical
  let G := Additive (HayesClassGroup k l r)
  let _ : Fintype G := Fintype.ofFinite G
  let f (t : Fˣ) : G := extensionPointClass k N l r t
  have hf : ∑ a : G, Nat.card {t : Fˣ // f t = a} = Fintype.card Fˣ := by
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_eq_fintype_card]
  change (∑ a : G, Nat.card (HayesClassGroup k l r) * Nat.card {t : Fˣ // f t = a}) = _
  rw [← Finset.mul_sum, hf, Fintype.card_units, hcard]

/-- If a function of mean `m` is everywhere at most `m + D`, each value differs from
the mean by at most the sum of all the deficits from that upper bound, or `D` itself. -/
theorem abs_sub_le_card_mul_of_pointwise_upper {G : Type*} [Fintype G] (v : G → ℝ) (a : G)
    {m D : ℝ} (hD : 0 ≤ D) (hsum : ∑ x : G, v x = (Fintype.card G : ℝ) * m)
    (hupper : ∀ x, v x ≤ m + D) : |m - v a| ≤ (Fintype.card G : ℝ) * D := by
  classical
  have hsumD : ∑ x : G, (m + D - v x) = (Fintype.card G : ℝ) * D := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]
    ring
  have ha := Finset.single_le_sum (f := fun x => m + D - v x)
    (fun x _ => sub_nonneg.mpr (hupper x)) (Finset.mem_univ a)
  rw [hsumD] at ha
  have hcard : 1 ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨a⟩))
  have hD' : D ≤ (Fintype.card G : ℝ) * D := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcard hD
  exact abs_le.mpr ⟨by linarith only [hupper a, hD'], by linarith only [ha, hD]⟩

/-- Upper bounds uniform over the translated classes give the absolute power-sum estimate
at the identity by summing the deficits over the whole finite class group. -/
theorem hayesIdentityClassMass_abs_sub_le_of_upper {N : ℕ}
    (hcard : Fintype.card F = Fintype.card k ^ N) (l r : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hupper : ∀ a : Additive (HayesClassGroup k l r),
      (hayesClassMass k F N l r a : ℝ) ≤ (Fintype.card k : ℝ) ^ N - 1 + D) :
    |(Fintype.card k : ℝ) ^ N - (hayesIdentityClassMass k F N l r : ℝ) - 1| ≤
      (Nat.card (HayesClassGroup k l r) : ℝ) * D := by
  let G := Additive (HayesClassGroup k l r)
  let _ : Fintype G := Fintype.ofFinite G
  have hsN : (∑ a : G, hayesClassMass k F N l r a) =
      Nat.card (HayesClassGroup k l r) * (Fintype.card k ^ N - 1) :=
    sum_hayesClassMass hcard l r
  have hsub : 1 ≤ Fintype.card k ^ N := Nat.succ_le_of_lt (pow_pos Fintype.card_pos N)
  have hs := congrArg (fun n : ℕ => (n : ℝ)) hsN
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hsub, Nat.cast_pow, Nat.cast_one] at hs
  have hG : (Nat.card (HayesClassGroup k l r) : ℝ) = Fintype.card G := by
    change (Nat.card G : ℝ) = _
    rw [Nat.card_eq_fintype_card]
  rw [hG] at hs ⊢
  have h := abs_sub_le_card_mul_of_pointwise_upper (fun a : G => (hayesClassMass k F N l r a : ℝ))
    0 hD hs hupper
  calc
    _ = |(Fintype.card k : ℝ) ^ N - 1 - (hayesIdentityClassMass k F N l r : ℝ)| := by
      rw [sub_right_comm]
    _ ≤ _ := h

end HereditaryAtomicity.PrimeCounterexample

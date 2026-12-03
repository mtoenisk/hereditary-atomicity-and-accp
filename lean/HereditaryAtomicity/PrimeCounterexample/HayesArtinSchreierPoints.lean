import HereditaryAtomicity.PrimeCounterexample.ArtinSchreierChains
import HereditaryAtomicity.PrimeCounterexample.HayesRationalPoints
import HereditaryAtomicity.PrimeCounterexample.HayesTruncatedCoordinates

/-! # The two Artin–Schreier chains of an ordinary rational Lang point -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial

variable {F : Type*} [Field F]

/-- A linear-factor Lang equation consists of one constant equation and one two-term
recurrence for every higher coefficient. This applies independently at either end. -/
theorem truncated_linear_lang_iff (φ : F →+* F) (r : ℕ) (b₀ b₁ : F)
    (y : TruncatedCoefficients F r) (c : Fin (r+1) → F) (hc : truncatedCoeffVector F r y = c) :
    truncatedCoefficientsMap φ r y = AdjoinRoot.mk _ (C b₀ + C b₁ * X) * y ↔
      φ (c 0) = b₀ * c 0 ∧
        ∀ i : Fin r, φ (c i.succ) = b₀ * c i.succ + b₁ * c i.castSucc := by
  rw [← (truncatedCoeffVector F r).injective.eq_iff, funext_iff]
  simp only [truncatedCoeffVector_map, truncatedCoeffVector_mk_linear_mul, hc]
  constructor
  · intro h
    exact ⟨by simpa only [Fin.cons_zero] using h 0,
      fun i => by simpa only [Fin.cons_succ] using h i.succ⟩
  · rintro ⟨h₀, hs⟩ i
    exact Fin.cases (by simpa only [Fin.cons_zero] using h₀)
      (fun j => by simpa only [Fin.cons_succ] using hs j) i

private theorem reverse_linear_point_polynomial (t : F) :
    (X - C t).reverse = C 1 + C (-t) * X := by
  rw [Polynomial.reverse, natDegree_X_sub_C]
  have he : X - C t = X + C (-t) := by simp [sub_eq_add_neg]
  rw [he, reflect_add, reflect_one_X, reflect_C, pow_one, C_1]

/-- The two linear factors are `1 - tX` at infinity and `X - t` at zero. -/
theorem hayesLinear_lang_iff_factors (φ : F →+* F) (l r : ℕ) (t : Fˣ) (a : HayesClassGroup F l r) :
    langHom (hayesClassMap φ l r) a = hayesLinearPointClass l r t ↔
      truncatedCoefficientsMap φ l a.1.val.val =
        AdjoinRoot.mk _ (C 1 + C (-(t : F)) * X) * a.1.val.val ∧
      truncatedCoefficientsMap φ r a.2.val =
        AdjoinRoot.mk _ (C (-(t : F)) + C 1 * X) * a.2.val := by
  have hb : X - C (t : F) = C (-(t : F)) + C 1 * X := by simp [sub_eq_add_neg, add_comm]
  rw [langHom_apply, div_eq_iff_eq_mul, ← reverse_linear_point_polynomial, ← hb]
  constructor
  · intro h
    exact ⟨congrArg (fun z : HayesClassGroup F l r => z.1.val.val) h,
      congrArg (fun z : HayesClassGroup F l r => z.2.val) h⟩
  · rintro ⟨htop, hbottom⟩
    exact Prod.ext (Subtype.ext (Units.ext htop)) (Units.ext hbottom)

/-- In this normalization the full vectors are `Fin.cons 1 u` and `x * Fin.cons 1 v`. -/
noncomputable def hayesNormalizedCoordinates (F : Type*) [Field F] (l r : ℕ) :
    HayesClassGroup F l r ≃ Fˣ × (Fin l → F) × (Fin r → F) :=
  (hayesClassCoordinates F l r).trans
    { toFun := fun ⟨u, x, b⟩ => (x, u, fun i => (x : F)⁻¹ * b i)
      invFun := fun ⟨x, u, v⟩ => (u, x, fun i => (x : F) * v i)
      left_inv := by rintro ⟨u, x, b⟩; simp
      right_inv := by rintro ⟨x, u, v⟩; simp }

/-- The finite constant `x` determines the original linear point. -/
def hayesArtinSchreierBasePoint (q : ℕ) (x : Fˣ) : Fˣ :=
  Units.mk0 (-((x : F) ^ (q-1))) (neg_ne_zero.mpr (pow_ne_zero _ x.ne_zero))

/-- At infinity the constant is one, so the degree-zero equation is automatic. -/
theorem hayes_top_linear_lang_iff {q : ℕ} (φ : F →+* F) (hφ : ∀ z, φ z = z ^ q)
    (l : ℕ) (t : Fˣ) (y : TruncatedCoefficients F l) (u : Fin l → F)
    (hu : truncatedCoeffVector F l y = Fin.cons 1 u) :
    truncatedCoefficientsMap φ l y = AdjoinRoot.mk _ (C 1 + C (-(t : F)) * X) * y ↔
      ∀ i : Fin l, u i ^ q = u i + -(t : F) * Fin.cons (α := fun _ => F) 1 u i.castSucc := by
  rw [truncated_linear_lang_iff φ l _ _ _ _ hu]
  simp [hφ]

/-- At zero, all coefficients are written as the nonzero constant times a normalized
coefficient. The degree-zero equation then determines `t`. -/
theorem hayes_bottom_linear_lang_iff {q : ℕ} (φ : F →+* F) (hφ : ∀ z, φ z = z ^ q)
    (r : ℕ) (t x : Fˣ) (y : TruncatedCoefficients F r) (v : Fin r → F)
    (hv : truncatedCoeffVector F r y = fun j => (x : F) * Fin.cons (α := fun _ => F) 1 v j) :
    truncatedCoefficientsMap φ r y = AdjoinRoot.mk _ (C (-(t : F)) + C 1 * X) * y ↔
      (x : F)^q = -(t : F) * x ∧ ∀ i : Fin r, ((x : F) * v i)^q =
        -(t : F) * ((x : F) * v i) + (x : F) * Fin.cons (α := fun _ => F) 1 v i.castSucc := by
  rw [truncated_linear_lang_iff φ r _ _ _ _ hv]
  simp [hφ]

private theorem bottom_rescale_iff (q : ℕ) (hq : q ≠ 0) (x : Fˣ) (v w : F) :
    ((x : F) * v) ^ q = (x : F) ^ (q-1) * ((x : F) * v) + (x : F) * w ↔
      v ^ q - v = (x : F)⁻¹ ^ (q-1) * w := by
  have hcancel : (x : F) ^ q * ((x : F)⁻¹ ^ (q-1)) = (x : F) := by
    rw [← mul_pow_sub_one hq (x : F), inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ x.ne_zero), mul_one]
  rw [mul_pow, ← mul_assoc, pow_sub_one_mul hq]
  calc
    _ ↔ (x : F)^q * (v^q - v) = (x : F)^q * ((x : F)⁻¹ ^ (q-1) * w) := by
      rw [mul_sub, ← mul_assoc _ _ w, hcancel]
      constructor <;> intro h <;> linear_combination h
    _ ↔ _ := mul_right_inj' (pow_ne_zero q x.ne_zero)

/-- Normalized coefficient coordinates turn the Lang equation into two independent
Artin–Schreier chains once their common nonzero constant is fixed. -/
theorem hayesLinear_lang_iff_artinSchreier {q : ℕ} (hq : q ≠ 0)
    (φ : F →+* F) (hφ : ∀ z, φ z = z ^ q) (l r : ℕ) (t : Fˣ)
    (c : Fˣ × (Fin l → F) × (Fin r → F)) :
    langHom (hayesClassMap φ l r) ((hayesNormalizedCoordinates F l r).symm c) =
        hayesLinearPointClass l r t ↔
      t = hayesArtinSchreierBasePoint q c.1 ∧
      HayesArtinSchreierChain q ((c.1 : F) ^ (q-1)) c.2.1 ∧
      HayesArtinSchreierChain q ((c.1 : F)⁻¹ ^ (q-1)) c.2.2 := by
  obtain ⟨x, u, v⟩ := c
  let a := (hayesNormalizedCoordinates F l r).symm (x, u, v)
  have hcoords : hayesClassCoordinates F l r a = (u, x, fun i => (x : F) * v i) :=
    (hayesClassCoordinates F l r).apply_symm_apply _
  have hu : truncatedCoeffVector F l a.1.val.val = Fin.cons 1 u := by
    rw [hayesClassCoordinates_top, hcoords]
  have hv : truncatedCoeffVector F r a.2.val = fun j => (x : F) * Fin.cons (α := fun _ => F) 1 v j := by
    rw [hayesClassCoordinates_bottom, hcoords]
    funext j
    exact Fin.cases (by simp) (fun i => by simp) j
  have ht : (x : F)^q = -(t : F) * x ↔ t = hayesArtinSchreierBasePoint q x := by
    rw [← pow_sub_one_mul hq (x : F), mul_left_inj' x.ne_zero]
    constructor
    · intro h
      apply Units.ext
      change (t : F) = -((x : F) ^ (q-1))
      rw [h, neg_neg]
    · rintro rfl
      exact (neg_neg _).symm
  have raw : langHom (hayesClassMap φ l r) a = hayesLinearPointClass l r t ↔
      (∀ i : Fin l, u i ^ q = u i + -(t : F) * Fin.cons (α := fun _ => F) 1 u i.castSucc) ∧
      (x : F) ^ q = -(t : F) * x ∧
      ∀ i : Fin r, ((x : F) * v i) ^ q = -(t : F) * ((x : F) * v i) + (x : F) * Fin.cons (α := fun _ => F) 1 v i.castSucc := by
    exact (hayesLinear_lang_iff_factors φ l r t a).trans
      (and_congr (hayes_top_linear_lang_iff φ hφ l t _ u hu)
        (hayes_bottom_linear_lang_iff φ hφ r t x _ v hv))
  change (langHom (hayesClassMap φ l r) a = _) ↔ _
  rw [raw]
  constructor
  · rintro ⟨hut, hxt, hvt⟩
    obtain rfl := ht.mp hxt
    change (∀ i : Fin l, u i ^ q = u i + -(-((x : F) ^ (q-1))) * Fin.cons (α := fun _ => F) 1 u i.castSucc) at hut
    change (∀ i : Fin r, ((x : F) * v i) ^ q = -(-((x : F) ^ (q-1))) * ((x : F) * v i) + _) at hvt
    simp only [neg_neg] at hut hvt
    exact ⟨rfl, fun i => by linear_combination hut i,
      fun i => (bottom_rescale_iff q hq x _ _).mp (hvt i)⟩
  · rintro ⟨rfl, hut, hvt⟩
    refine ⟨?_, ht.mpr rfl, ?_⟩
    · intro i
      change u i ^ q = u i + -(-((x : F) ^ (q-1))) * Fin.cons (α := fun _ => F) 1 u i.castSucc
      rw [neg_neg]
      linear_combination hut i
    · intro i
      change ((x : F) * v i) ^ q = -(-((x : F) ^ (q-1))) * ((x : F) * v i) + _
      rw [neg_neg]
      exact (bottom_rescale_iff q hq x _ _).mpr (hvt i)

noncomputable def hayesRationalPointsArtinSchreierEquiv (k F : Type*) [Field k] [Fintype k]
    [Field F] [Algebra k F] (l r : ℕ) :
    ((t : Fˣ) × {a : HayesClassGroup F l r //
      langHom (hayesClassMap (FiniteField.frobeniusAlgHom k F).toRingHom l r) a =
        hayesLinearPointClass l r t}) ≃ HayesArtinSchreierPoints F (Fintype.card k) l r := by
  let q := Fintype.card k
  let φ := (FiniteField.frobeniusAlgHom k F).toRingHom
  let e := hayesNormalizedCoordinates F l r
  let C := Fˣ × (Fin l → F) × (Fin r → F)
  let S := (t : Fˣ) × {a : HayesClassGroup F l r // langHom (hayesClassMap φ l r) a = hayesLinearPointClass l r t}
  let A := HayesArtinSchreierPoints F q l r
  have hcriterion := hayesLinear_lang_iff_artinSchreier (Fintype.card_pos (α := k)).ne' φ (fun _ => rfl) l r
  let build (c : A) : S := ⟨hayesArtinSchreierBasePoint q c.val.1, e.symm c.val,
    (hcriterion _ c.val).mpr ⟨rfl, by simpa only [Units.val_inv_eq_inv_val] using c.property⟩⟩
  let recover (s : S) : C := e s.2.val
  have hleft (c : A) : recover (build c) = c.val := e.apply_symm_apply _
  refine (Equiv.ofBijective build ⟨?_, ?_⟩).symm
  · intro c d h
    exact Subtype.ext ((hleft c).symm.trans ((congrArg recover h).trans (hleft d)))
  · rintro ⟨t, a, ha⟩
    let c := e a
    have he : e.symm c = a := e.symm_apply_apply _
    have hc := (hcriterion t c).mp (by change langHom _ (e.symm c) = _; rwa [he])
    obtain ⟨rfl, hcs⟩ := hc
    refine ⟨⟨c, by simpa only [Units.val_inv_eq_inv_val] using hcs⟩, Sigma.ext rfl ?_⟩
    exact heq_of_eq (Subtype.ext he)

theorem hayesLangPointCount_eq_artinSchreier_points (k F : Type*) [Field k] [Fintype k]
    [Field F] [Fintype F] [Algebra k F] {N : ℕ} (hcard : Fintype.card F = Fintype.card k ^ N)
    (l r : ℕ) : hayesLangPointCount k F N l r = Nat.card (HayesArtinSchreierPoints F (Fintype.card k) l r) :=
  (hayesLangPointCount_eq_rational_points k F hcard l r).trans
    (Nat.card_congr (hayesRationalPointsArtinSchreierEquiv k F l r))

end HereditaryAtomicity.PrimeCounterexample

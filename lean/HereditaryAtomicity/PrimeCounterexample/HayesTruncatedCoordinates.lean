import HereditaryAtomicity.PrimeCounterexample.HayesBaseChange

/-! # Coefficient coordinates for the two factors of the Hayes class group -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial

variable {k F : Type*} [Field k] [Field F]

/-- Read off the unique coefficient vector of a polynomial modulo `X^(r+1)`. -/
noncomputable def truncatedCoeffVector (k : Type*) [Field k] (r : ℕ) :
    TruncatedCoefficients k r ≃ (Fin (r+1) → k) :=
  (truncateCoeffsEquiv k r).symm

theorem truncatedCoeffVector_mk (r : ℕ) (f : k[X]) (i : Fin (r+1)) :
    truncatedCoeffVector k r (AdjoinRoot.mk _ f) i = f.coeff i := by
  classical
  let c := truncatedCoeffVector k r (AdjoinRoot.mk _ f)
  have he : AdjoinRoot.mk (X ^ (r+1)) (ofFn (r+1) c) = AdjoinRoot.mk _ f :=
    (truncateCoeffsEquiv k r).apply_symm_apply _
  simp only [AdjoinRoot.mk_eq_mk, X_pow_dvd_iff, coeff_sub, sub_eq_zero] at he
  simpa only [ofFn_coeff_eq_val_of_lt _ i.isLt] using he i i.isLt

theorem truncatedCoeffVector_map (φ : k →+* F) (r : ℕ) (x : TruncatedCoefficients k r)
    (i : Fin (r+1)) :
    truncatedCoeffVector F r (truncatedCoefficientsMap φ r x) i = φ (truncatedCoeffVector k r x i) := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  simp only [truncatedCoefficientsMap_mk, truncatedCoeffVector_mk, coeff_map]

/-- Multiplying a truncated polynomial by `b₀ + b₁ X` acts on the coefficient vector
by the two adjacent entries in each positive degree. -/
theorem truncatedCoeffVector_mk_linear_mul (r : ℕ) (b₀ b₁ : k) (x : TruncatedCoefficients k r) :
    truncatedCoeffVector k r (AdjoinRoot.mk _ (C b₀ + C b₁ * X) * x) =
      Fin.cons (b₀ * truncatedCoeffVector k r x 0) (fun i : Fin r =>
        b₀ * truncatedCoeffVector k r x i.succ + b₁ * truncatedCoeffVector k r x i.castSucc) := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_mul]
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [Fin.cons_zero]
    simp only [truncatedCoeffVector_mk]
    change ((C b₀ + C b₁ * X) * f).coeff 0 = b₀ * f.coeff 0
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero]
  · rw [Fin.cons_succ]
    simp only [truncatedCoeffVector_mk]
    change ((C b₀ + C b₁ * X) * f).coeff (i.val+1) = b₀ * f.coeff (i.val+1) + b₁ * f.coeff i.val
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]

theorem truncatedCoeffVector_mk_linear_mul_zero (r : ℕ) (b₀ b₁ : k) (x : TruncatedCoefficients k r) :
    truncatedCoeffVector k r (AdjoinRoot.mk _ (C b₀ + C b₁ * X) * x) 0 =
      b₀ * truncatedCoeffVector k r x 0 := by
  rw [truncatedCoeffVector_mk_linear_mul, Fin.cons_zero]

theorem truncatedCoeffVector_mk_linear_mul_succ (r : ℕ) (b₀ b₁ : k) (x : TruncatedCoefficients k r)
    (i : Fin r) :
    truncatedCoeffVector k r (AdjoinRoot.mk _ (C b₀ + C b₁ * X) * x) i.succ =
      b₀ * truncatedCoeffVector k r x i.succ + b₁ * truncatedCoeffVector k r x i.castSucc := by
  rw [truncatedCoeffVector_mk_linear_mul, Fin.cons_succ]

theorem truncatedCoeffVector_zero_eq_constant (r : ℕ) (x : TruncatedCoefficients k r) :
    truncatedCoeffVector k r x 0 = truncatedConstant k r x := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [truncatedCoeffVector_mk]
  change f.coeff 0 = truncatedConstant k r (AdjoinRoot.mk _ f)
  simp [truncatedConstant, coeff_zero_eq_eval_zero]

theorem isUnit_iff_truncatedCoeffVector_zero_ne (r : ℕ) (x : TruncatedCoefficients k r) :
    IsUnit x ↔ truncatedCoeffVector k r x 0 ≠ 0 := by
  constructor
  · intro hx
    rw [truncatedCoeffVector_zero_eq_constant]
    exact (hx.map (truncatedConstant k r)).ne_zero
  · obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [truncatedCoeffVector_mk]
    exact isUnit_truncated_mk r

theorem mem_principalUnits_iff_truncatedCoeffVector_zero (r : ℕ) (u : (TruncatedCoefficients k r)ˣ) :
    u ∈ (Units.map (truncatedConstant k r).toMonoidHom).ker ↔ truncatedCoeffVector k r u.val 0 = 1 := by
  rw [truncatedCoeffVector_zero_eq_constant]
  change Units.map (truncatedConstant k r).toMonoidHom u = 1 ↔ truncatedConstant k r u.val = 1
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

/-- The top coefficients after the monic term, the invertible constant at zero, and
the remaining bottom coefficients are independent coordinates. -/
noncomputable def hayesClassCoordinates (k : Type*) [Field k] (l r : ℕ) :
    HayesClassGroup k l r ≃ (Fin l → k) × kˣ × (Fin r → k) :=
  ((principalTruncatedUnitsEquiv k l).prodCongr (truncatedUnitsEquiv k r)).symm

theorem hayesClassCoordinates_top (l r : ℕ) (a : HayesClassGroup k l r) :
    truncatedCoeffVector k l a.1.val.val = Fin.cons 1 (hayesClassCoordinates k l r a).1 := by
  obtain ⟨c, rfl⟩ := (hayesClassCoordinates k l r).symm.surjective a
  rw [Equiv.apply_symm_apply]
  exact (truncateCoeffsEquiv k l).symm_apply_apply _

theorem hayesClassCoordinates_bottom (l r : ℕ) (a : HayesClassGroup k l r) :
    truncatedCoeffVector k r a.2.val =
      Fin.cons ((hayesClassCoordinates k l r a).2.1 : k) (hayesClassCoordinates k l r a).2.2 := by
  obtain ⟨c, rfl⟩ := (hayesClassCoordinates k l r).symm.surjective a
  rw [Equiv.apply_symm_apply]
  exact (truncateCoeffsEquiv k r).symm_apply_apply _

theorem hayesClassCoordinates_map (φ : k →+* F) (l r : ℕ) (a : HayesClassGroup k l r) :
    hayesClassCoordinates F l r (hayesClassMap φ l r a) =
      (φ ∘ (hayesClassCoordinates k l r a).1,
        Units.map φ.toMonoidHom (hayesClassCoordinates k l r a).2.1,
        φ ∘ (hayesClassCoordinates k l r a).2.2) := by
  have ht (i : Fin (l+1)) := truncatedCoeffVector_map φ l a.1.val.val i
  have hb (i : Fin (r+1)) := truncatedCoeffVector_map φ r a.2.val i
  change ∀ i, truncatedCoeffVector F l (hayesClassMap φ l r a).1.val.val i =
    φ (truncatedCoeffVector k l a.1.val.val i) at ht
  change ∀ i, truncatedCoeffVector F r (hayesClassMap φ l r a).2.val i =
    φ (truncatedCoeffVector k r a.2.val i) at hb
  rw [hayesClassCoordinates_top, hayesClassCoordinates_top] at ht
  rw [hayesClassCoordinates_bottom, hayesClassCoordinates_bottom] at hb
  apply Prod.ext
  · funext i
    simpa only [Fin.cons_succ, Function.comp_apply] using ht i.succ
  · apply Prod.ext
    · apply Units.ext
      change _ = φ ((hayesClassCoordinates k l r a).2.1 : k)
      simpa only [Fin.cons_zero] using hb 0
    · funext i
      simpa only [Fin.cons_succ, Function.comp_apply] using hb i.succ

end HereditaryAtomicity.PrimeCounterexample

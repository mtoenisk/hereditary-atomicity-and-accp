import HereditaryAtomicity.PrimeCounterexample.HayesClasses

/-!
# Extending scalars in the Hayes class group

A homomorphism of coefficient fields acts on each truncated coefficient ring
and carries the class of a polynomial to the class of its image.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial

variable {k F : Type*} [Field k] [Field F]

/-- Extend coefficients of a jet modulo a power of the indeterminate. -/
noncomputable def truncatedCoefficientsMap (φ : k →+* F) (r : ℕ) :
    TruncatedCoefficients k r →+* TruncatedCoefficients F r :=
  AdjoinRoot.map φ _ _ (by simp)

theorem truncatedCoefficientsMap_mk (φ : k →+* F) (r : ℕ) (f : k[X]) :
    truncatedCoefficientsMap φ r (AdjoinRoot.mk _ f) = AdjoinRoot.mk _ (f.map φ) := by
  rw [truncatedCoefficientsMap, AdjoinRoot.map, AdjoinRoot.lift_mk,
    ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

theorem truncatedConstant_map (φ : k →+* F) (r : ℕ) (x : TruncatedCoefficients k r) :
    truncatedConstant F r (truncatedCoefficientsMap φ r x) = φ (truncatedConstant k r x) := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [truncatedCoefficientsMap_mk]
  simp [truncatedConstant]

theorem truncatedCoefficientsMap_injective (φ : k →+* F) (r : ℕ) :
    Function.Injective (truncatedCoefficientsMap φ r) := by
  intro x y h
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  simp only [truncatedCoefficientsMap_mk, AdjoinRoot.mk_eq_mk, X_pow_dvd_iff, coeff_sub,
    sub_eq_zero, coeff_map] at h ⊢
  exact fun i hi => φ.injective (h i hi)

/-- The induced homomorphism on the principal units at infinity and the units at zero. -/
noncomputable def hayesClassMap (φ : k →+* F) (l r : ℕ) :
    HayesClassGroup k l r →* HayesClassGroup F l r where
  toFun x := (⟨Units.map (truncatedCoefficientsMap φ l).toMonoidHom x.1.val, by
    apply Units.ext
    change truncatedConstant F l (truncatedCoefficientsMap φ l x.1.val.val) = 1
    rw [truncatedConstant_map]
    have h := congrArg Units.val x.1.property
    exact (congrArg φ h).trans (map_one φ)⟩, Units.map (truncatedCoefficientsMap φ r).toMonoidHom x.2)
  map_one' := Prod.ext (Subtype.ext (map_one (Units.map (truncatedCoefficientsMap φ l).toMonoidHom)))
    (map_one (Units.map (truncatedCoefficientsMap φ r).toMonoidHom))
  map_mul' x y := Prod.ext
    (Subtype.ext (map_mul (Units.map (truncatedCoefficientsMap φ l).toMonoidHom) x.1.val y.1.val))
    (map_mul (Units.map (truncatedCoefficientsMap φ r).toMonoidHom) x.2 y.2)

theorem hayesClassMap_injective (φ : k →+* F) (l r : ℕ) :
    Function.Injective (hayesClassMap φ l r) := by
  intro x y h
  exact Prod.ext (Subtype.ext (Units.ext ((truncatedCoefficientsMap_injective φ l)
    (congrArg (fun a : HayesClassGroup F l r => a.1.val.val) h))))
    (Units.ext ((truncatedCoefficientsMap_injective φ r)
      (congrArg (fun a : HayesClassGroup F l r => a.2.val) h)))

/-- Computing the polynomial class commutes with extension of the coefficient field. -/
theorem hayesClassMap_class (φ : k →+* F) (l r : ℕ) (f : k[X]) (hm : f.Monic)
    (hc : f.coeff 0 ≠ 0) :
    hayesClassMap φ l r (hayesClass l r f hm hc) = hayesClass l r (f.map φ) (hm.map φ)
      (by simpa only [coeff_map, ne_eq, map_eq_zero] using hc) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Units.ext
    change truncatedCoefficientsMap φ l (AdjoinRoot.mk _ f.reverse) = AdjoinRoot.mk _ (f.map φ).reverse
    rw [truncatedCoefficientsMap_mk, Polynomial.reverse, Polynomial.reverse, natDegree_map, reflect_map]
  · apply Units.ext
    exact truncatedCoefficientsMap_mk φ r f

end HereditaryAtomicity.PrimeCounterexample

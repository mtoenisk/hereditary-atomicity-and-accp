import HereditaryAtomicity.PrimeCounterexample.HayesBaseChange
import HereditaryAtomicity.PrimeCounterexample.HayesFrobeniusNorm
import HereditaryAtomicity.PrimeCounterexample.HayesCharacterCount
import HereditaryAtomicity.PrimeCounterexample.LangFibres

/-! # The Frobenius norm of a linear point class -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial Finset
open scoped Classical

variable {F Ω : Type*} [Field F] [Field Ω]

/-- The degree-one Hayes class of the nonzero point `t`. -/
noncomputable def hayesLinearPointClass (l r : ℕ) (t : Fˣ) : HayesClassGroup F l r :=
  hayesClass l r (X - C (t : F)) (monic_X_sub_C _) (by simp)

/-- Linear point classes are functorial for coefficient-field embeddings. -/
theorem hayesClassMap_linearPoint (φ : F →+* Ω) (l r : ℕ) (t : Fˣ) :
    hayesClassMap φ l r (hayesLinearPointClass l r t) =
      hayesLinearPointClass l r (Units.map φ.toMonoidHom t) := by
  have hcongr {a b : Ω[X]} {ma : a.Monic} {mb : b.Monic} {ua : a.coeff 0 ≠ 0}
      {ub : b.coeff 0 ≠ 0} (eq : a = b) : hayesClass l r a ma ua = hayesClass l r b mb ub := by
    cases eq
    rfl
  unfold hayesLinearPointClass
  rw [hayesClassMap_class]
  apply hcongr
  change (X - C (t : F)).map φ = X - C (φ (t : F))
  rw [Polynomial.map_sub, map_X, map_C]

private theorem hayesClass_eq_prod {ι : Type*} (l r : ℕ) (s : Finset ι) (g : ι → F[X])
    (mon : ∀ i, (g i).Monic) (unit : ∀ i, (g i).coeff 0 ≠ 0) {f : F[X]} (hf : f.Monic)
    (hfc : f.coeff 0 ≠ 0) (heq : f = ∏ i ∈ s, g i) :
    hayesClass l r f hf hfc = ∏ i ∈ s, hayesClass l r (g i) (mon i) (unit i) := by
  let S : Submonoid F[X] :=
    { carrier := {g | g.Monic ∧ g.coeff 0 ≠ 0}
      one_mem' := ⟨monic_one, by simp⟩
      mul_mem' := fun {x y} hx hy => ⟨hx.1.mul hy.1, by simpa using mul_ne_zero hx.2 hy.2⟩ }
  let H : S →* HayesClassGroup F l r := MonoidHom.mk'
    (fun a => hayesClass l r a.val a.property.1 a.property.2)
    (fun a b => hayesClass_mul l r _ _ a.property.1 b.property.1 a.property.2 b.property.2)
  let a (i : ι) : S := ⟨g i, mon i, unit i⟩
  have he : (⟨f, hf, hfc⟩ : S) = ∏ i ∈ s, a i :=
    Subtype.ext (heq.trans (map_prod S.subtype a s).symm)
  exact (congrArg H he).trans (map_prod H a s)

variable (k : Type*) [Field k] [Fintype k]

/-- Successive coefficient Frobenius maps move a degree-one Hayes class
along the ordinary Frobenius orbit of its root. -/
theorem iterate_hayesFrobenius_linearPoint [Algebra k Ω] (l r j : ℕ) (u : Ωˣ) :
    (hayesClassMap (FiniteField.frobeniusAlgHom k Ω).toRingHom l r)^[j]
        (hayesLinearPointClass l r u) = hayesLinearPointClass l r (u ^ (Fintype.card k ^ j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, hayesClassMap_linearPoint]
    apply congrArg (hayesLinearPointClass l r)
    apply Units.ext
    change ((u : Ω) ^ (Fintype.card k ^ j)) ^ Fintype.card k = (u : Ω) ^ (Fintype.card k ^ (j+1))
    rw [← pow_mul, pow_succ]

/-- The class of a finite-extension point is the norm of its linear point
class in every common overfield, with respect to the coefficient Frobenius. -/
theorem extensionPointClass_map_eq_frobeniusProduct_overfield [Fintype F] [Algebra k F]
    [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {N : ℕ}
    (hcard : Fintype.card F = Fintype.card k ^ N) (l r : ℕ) (t : Fˣ) :
    hayesClassMap (algebraMap k Ω) l r ((extensionPointClass k N l r t).toMul) =
      frobeniusProduct (hayesClassMap (FiniteField.frobeniusAlgHom k Ω).toRingHom l r) N
        (hayesLinearPointClass l r (Units.map (algebraMap F Ω).toMonoidHom t)) := by
  let u := Units.map (algebraMap F Ω).toMonoidHom t
  let roots (j : ℕ) : Ωˣ := u ^ (Fintype.card k ^ j)
  let linear (j : ℕ) : Ω[X] := X - C (roots j : Ω)
  have hfac : (extensionPointPolynomial k N (t : F)).map (algebraMap k Ω) =
      ∏ j ∈ range N, linear j := by
    rw [← Fin.prod_univ_eq_prod_range]
    have hF := congrArg (Polynomial.map (algebraMap F Ω))
      (extensionPointPolynomial_map_eq_prod_frobenius hcard (t : F))
    change _ = ∏ j : Fin N, (X - C ((algebraMap F Ω) t.val ^ (Fintype.card k ^ j.val)))
    simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq k F Ω,
      Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, map_pow (algebraMap F Ω)] using hF
  calc
    _ = ∏ j ∈ range N, hayesLinearPointClass l r (roots j) := by
      simp only [extensionPointClass, toMul_ofMul, hayesClassMap_class]
      exact hayesClass_eq_prod l r (range N) linear (fun _ => monic_X_sub_C _)
        (fun j => by simp [linear]) _ _ hfac
    _ = _ := by
      unfold frobeniusProduct
      apply Finset.prod_congr rfl
      intro j _
      exact (iterate_hayesFrobenius_linearPoint k l r j u).symm

/-- The norm identity in the finite extension itself. -/
theorem extensionPointClass_map_eq_frobeniusProduct [Fintype F] [Algebra k F] {N : ℕ}
    (hcard : Fintype.card F = Fintype.card k ^ N) (l r : ℕ) (t : Fˣ) :
    hayesClassMap (algebraMap k F) l r ((extensionPointClass k N l r t).toMul) =
      frobeniusProduct (hayesClassMap (FiniteField.frobeniusAlgHom k F).toRingHom l r) N
        (hayesLinearPointClass l r t) := by
  have h := extensionPointClass_map_eq_frobeniusProduct_overfield (Ω := F) k hcard l r t
  have hself : Units.map (algebraMap F F).toMonoidHom t = t := Units.ext rfl
  simpa only [hself] using h

end HereditaryAtomicity.PrimeCounterexample

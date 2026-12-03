import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.CharP.Basic

/-! # Finite étale Artin–Schreier coordinate steps -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial

variable {R : Type*} [CommRing R]

/-- The equation for one additive coordinate of the Lang cover. -/
noncomputable def artinSchreierPolynomial (q : ℕ) (a : R) : R[X] := X ^ q - X - C a

theorem aeval_artinSchreierPolynomial_eq_zero_iff {S : Type*} [CommRing S] [Algebra R S]
    (q : ℕ) (a : R) (x : S) :
    aeval x (artinSchreierPolynomial q a) = 0 ↔ x ^ q - x = algebraMap R S a := by
  simp only [artinSchreierPolynomial, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]

/-- A point of the affine cover is a solution of its defining equation in
the target algebra. -/
noncomputable def artinSchreierHomEquiv (q : ℕ) (a : R) (S : Type*) [CommRing S] [Algebra R S] :
    (AdjoinRoot (artinSchreierPolynomial q a) →ₐ[R] S) ≃
      {x : S // x ^ q - x = algebraMap R S a} where
  toFun h := ⟨h (AdjoinRoot.root _), (aeval_artinSchreierPolynomial_eq_zero_iff q a _).mp
    (AdjoinRoot.aeval_algHom_eq_zero _ h)⟩
  invFun x := AdjoinRoot.liftAlgHom _ (Algebra.ofId R S) x.val
    ((aeval_artinSchreierPolynomial_eq_zero_iff q a _).mpr x.property)
  left_inv h := AdjoinRoot.algHom_ext (by simp)
  right_inv x := Subtype.ext (AdjoinRoot.liftAlgHom_root _ (Algebra.ofId R S) x.val _)

/-- A monic polynomial with derivative `-1` presents a standard étale
algebra. The auxiliary localization in the presentation is at `1`. -/
theorem isStandardEtale_adjoinRoot_of_derivative_neg_one (f : R[X]) (hm : f.Monic)
    (hd : f.derivative = -1) : Algebra.IsStandardEtale R (AdjoinRoot f) := by
  let P : StandardEtalePair R := ⟨f, hm, 1, -1, 0, 0, by simp [hd]⟩
  have hroot : P.HasMap (AdjoinRoot.root f) := by
    change aeval (AdjoinRoot.root f) f = 0 ∧ IsUnit (aeval (AdjoinRoot.root f) (1 : R[X]))
    simp
  let fromP := P.lift (AdjoinRoot.root f) hroot
  let toP := AdjoinRoot.liftAlgHom f (Algebra.ofId R P.Ring) P.X P.hasMap_X.1
  have hfrom : fromP P.X = AdjoinRoot.root f := P.lift_X _ _
  have hto : toP (AdjoinRoot.root f) = P.X :=
    AdjoinRoot.liftAlgHom_root f (Algebra.ofId R P.Ring) P.X _
  let e : P.Ring ≃ₐ[R] AdjoinRoot f := AlgEquiv.ofAlgHom fromP toP
    (AdjoinRoot.algHom_ext ((congrArg fromP hto).trans hfrom))
    (P.hom_ext ((congrArg toP hfrom).trans hto))
  exact Algebra.IsStandardEtale.of_equiv e

variable {p e : ℕ} [Fact p.Prime] [CharP R p]

theorem artinSchreierPolynomial_isMonicOfDegree (he : 0 < e) (a : R) :
    (artinSchreierPolynomial (p ^ e) a).IsMonicOfDegree (p ^ e) := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have hq := Nat.one_lt_pow he.ne' (Fact.out : p.Prime).one_lt
  have hX : (X : R[X]).natDegree < p ^ e := by rwa [natDegree_X]
  have hC : (C a).natDegree < p ^ e := by
    rw [natDegree_C]
    exact Nat.zero_lt_one.trans hq
  exact ((isMonicOfDegree_X_pow R (p ^ e)).sub hX).sub hC

omit [Fact p.Prime] in
theorem derivative_artinSchreierPolynomial (he : 0 < e) (a : R) :
    (artinSchreierPolynomial (p ^ e) a).derivative = -1 := by
  have hzero : ((p ^ e : ℕ) : R) = 0 :=
    (CharP.cast_eq_zero_iff R p _).mpr (dvd_pow (dvd_refl p) he.ne')
  rw [artinSchreierPolynomial, derivative_sub, derivative_sub, derivative_X_pow, hzero,
    map_zero, zero_mul, derivative_X, zero_sub, derivative_C, sub_zero]

/-- Each coordinate adjunction is finite free, of rank `p^e`, and étale. -/
theorem artinSchreierStep_finite_free_etale (he : 0 < e) (a : R) :
    let S := AdjoinRoot (artinSchreierPolynomial (p ^ e) a)
    Module.Finite R S ∧ Module.Free R S ∧ Module.finrank R S = p ^ e ∧ Algebra.Etale R S := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have hm := artinSchreierPolynomial_isMonicOfDegree (p := p) he a
  have hd := derivative_artinSchreierPolynomial (p := p) he a
  have := isStandardEtale_adjoinRoot_of_derivative_neg_one _ hm.monic hd
  exact ⟨hm.monic.finite_adjoinRoot, hm.monic.free_adjoinRoot,
    (AdjoinRoot.powerBasis' hm.monic).finrank.trans hm.natDegree_eq, inferInstance⟩

end HereditaryAtomicity.PrimeCounterexample

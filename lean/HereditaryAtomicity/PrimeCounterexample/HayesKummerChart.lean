import HereditaryAtomicity.PrimeCounterexample.ArtinSchreierStep
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.CharP.CharAndCard

/-! # The Kummer change of torus coordinate

The map from the t-torus to the x-torus sends t to −x^n. Its affine
presentation adjoins a root of Y^n+t. The root is invertible because t is
invertible. When n is a unit the presentation is finite étale of rank n.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.HayesKummerChart

open Polynomial LaurentPolynomial

variable (k : Type*) [Field k]

abbrev Base := Localization.Away (Polynomial.X : k[X])

instance : IsDomain (Base k) := Localization.Away.isDomain Polynomial.X_ne_zero

def parameter : Base k := algebraMap k[X] (Base k) X

/-- The map on the unpunctured t-line. -/
def polynomialMap (n : ℕ) : k[X] →+* LaurentPolynomial k :=
  (Polynomial.aeval (-(T n : LaurentPolynomial k))).toRingHom

@[simp] theorem polynomialMap_X (n : ℕ) : polynomialMap k n X = -(T n) := by
  simp [polynomialMap]

@[simp] theorem polynomialMap_C (n : ℕ) (x : k) :
    polynomialMap k n (Polynomial.C x) = LaurentPolynomial.C x := by
  exact Polynomial.aeval_C _ x

/-- Restriction to t≠0 lands on the x-torus. -/
def puncturedMap (n : ℕ) : Base k →+* LaurentPolynomial k :=
  IsLocalization.Away.lift X (g := polynomialMap k n) (by
    rw [polynomialMap_X]; exact (isUnit_T _).neg)

@[simp] theorem puncturedMap_parameter (n : ℕ) : puncturedMap k n (parameter k) = -(T n) := by
  unfold puncturedMap parameter
  rw [IsLocalization.Away.lift_eq, polynomialMap_X]

theorem puncturedMap_base (n : ℕ) (f : k[X]) :
    puncturedMap k n (algebraMap k[X] (Base k) f) = polynomialMap k n f := by
  apply IsLocalization.Away.lift_eq

def equation (n : ℕ) : (Base k)[X] := X^n + Polynomial.C (parameter k)

abbrev Model (n : ℕ) := AdjoinRoot (equation k n)

private theorem eval_equation {S : Type*} [CommRing S] (φ : Base k →+* S) (x : S) (n : ℕ) :
    (equation k n).eval₂ φ x = x^n + φ (parameter k) := by
  simp only [equation, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]

private theorem aeval_derivative_equation {S : Type*} [CommRing S] [Algebra (Base k) S] (x : S) (n : ℕ) :
    aeval x (equation k n).derivative = (n : S) * x^(n-1) := by
  simp only [equation, derivative_add, derivative_X_pow, derivative_C, add_zero,
    aeval_mul, map_natCast, aeval_X_pow]

theorem root_pow (n : ℕ) :
    (AdjoinRoot.root (equation k n))^n = -AdjoinRoot.of _ (parameter k) := by
  apply add_eq_zero_iff_eq_neg.mp
  exact (eval_equation k _ _ n).symm.trans (AdjoinRoot.eval₂_root (equation k n))

theorem root_isUnit {n : ℕ} (hn : 0 < n) : IsUnit (AdjoinRoot.root (equation k n)) := by
  apply (isUnit_pow_iff hn.ne').mp
  rw [root_pow]
  exact ((IsLocalization.Away.algebraMap_isUnit (S := Base k) X).map (AdjoinRoot.of _)).neg

/-- The root of the monic Kummer presentation evaluates to x. -/
def toLaurent (n : ℕ) : Model k n →+* LaurentPolynomial k :=
  AdjoinRoot.lift (puncturedMap k n) (T 1) (by simp [equation, T_pow])

@[simp] theorem toLaurent_root (n : ℕ) :
    toLaurent k n (AdjoinRoot.root (equation k n)) = T 1 :=
  AdjoinRoot.lift_root _

@[simp] theorem toLaurent_of (n : ℕ) (x : Base k) :
    toLaurent k n (AdjoinRoot.of _ x) = puncturedMap k n x :=
  AdjoinRoot.lift_of _

def fromLaurent {n : ℕ} (hn : 0 < n) : LaurentPolynomial k →+* Model k n :=
  LaurentPolynomial.eval₂ ((AdjoinRoot.of _).comp ((algebraMap k[X] (Base k)).comp Polynomial.C))
    (root_isUnit k hn).unit

@[simp] theorem fromLaurent_C {n : ℕ} (hn : 0 < n) (x : k) :
    fromLaurent k hn (LaurentPolynomial.C x) = AdjoinRoot.of _ (algebraMap k[X] (Base k) (Polynomial.C x)) := by
  simp [fromLaurent]

theorem fromLaurent_T_nat {n : ℕ} (hn : 0 < n) (j : ℕ) :
    fromLaurent k hn (T j) = AdjoinRoot.root (equation k n) ^ j := by
  rw [fromLaurent, eval₂_T_n, IsUnit.unit_spec]

@[simp] theorem fromLaurent_T_one {n : ℕ} (hn : 0 < n) :
    fromLaurent k hn (T 1) = AdjoinRoot.root (equation k n) := by
  simpa using fromLaurent_T_nat k hn 1

private theorem reverse_on_base {n : ℕ} (hn : 0 < n) :
    (fromLaurent k hn).comp (puncturedMap k n) = AdjoinRoot.of (equation k n) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, puncturedMap_base, polynomialMap_C, fromLaurent_C]
  · simp only [RingHom.comp_apply, puncturedMap_base, polynomialMap_X, map_neg, fromLaurent_T_nat,
      root_pow, neg_neg, parameter]

private theorem left_inverse {n : ℕ} (hn : 0 < n) :
    (fromLaurent k hn).comp (toLaurent k n) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · ext a
    simp only [RingHom.comp_apply, toLaurent_of, RingHom.id_apply]
    exact RingHom.congr_fun (reverse_on_base k hn) a
  · simp

private theorem right_inverse {n : ℕ} (hn : 0 < n) :
    (toLaurent k n).comp (fromLaurent k hn) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
  apply Polynomial.ringHom_ext
  · intro a
    simp [LaurentPolynomial.algebraMap_eq_toLaurent, puncturedMap_base]
  · simp [LaurentPolynomial.algebraMap_eq_toLaurent]

/-- The presentations agree as rings and respect the chosen t-chart map. -/
def modelEquiv {n : ℕ} (hn : 0 < n) : Model k n ≃+* LaurentPolynomial k :=
  RingEquiv.ofRingHom (toLaurent k n) (fromLaurent k hn) (right_inverse k hn) (left_inverse k hn)

theorem puncturedMap_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (puncturedMap k n) := by
  have hmon : (equation k n).Monic := monic_X_pow_add_C _ hn.ne'
  have hdeg : 0 < (equation k n).degree :=
    natDegree_pos_iff_degree_pos.mp (by simpa [equation] using hn)
  intro a b hab
  apply AdjoinRoot.of.injective_of_monic_of_degree_pos hmon hdeg
  calc
    _ = fromLaurent k hn (puncturedMap k n a) := (RingHom.congr_fun (reverse_on_base k hn) a).symm
    _ = fromLaurent k hn (puncturedMap k n b) := congrArg _ hab
    _ = _ := RingHom.congr_fun (reverse_on_base k hn) b

theorem polynomialMap_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (polynomialMap k n) := by
  intro f g h
  apply IsLocalization.injective (Base k) (powers_le_nonZeroDivisors_of_noZeroDivisors
    (Polynomial.X_ne_zero : (X : k[X]) ≠ 0))
  apply puncturedMap_injective k hn
  simpa only [puncturedMap_base] using h

private theorem model_standardEtale {n : ℕ} (hn : 0 < n) (hc : (n : k) ≠ 0) :
    Algebra.IsStandardEtale (Base k) (Model k n) := by
  let f := equation k n
  have hm : f.Monic := monic_X_pow_add_C _ hn.ne'
  let P : StandardEtalePair (Base k) :=
    ⟨f, hm, f.derivative, 1, 0, 1, by simp⟩
  have hc' : IsUnit (n : Model k n) := by
    simpa using (isUnit_iff_ne_zero.mpr hc).map (algebraMap k (Model k n))
  have hd : IsUnit (aeval (AdjoinRoot.root f) f.derivative) := by
    rw [show f.derivative = (equation k n).derivative from rfl, aeval_derivative_equation]
    exact hc'.mul ((root_isUnit k hn).pow (n-1))
  have hroot : P.HasMap (AdjoinRoot.root f) := by
    refine ⟨?_, hd⟩
    change aeval (AdjoinRoot.root f) f = 0
    simp
  let fromP := P.lift (AdjoinRoot.root f) hroot
  let toP := AdjoinRoot.liftAlgHom f (Algebra.ofId (Base k) P.Ring) P.X P.hasMap_X.1
  have hfrom : fromP P.X = AdjoinRoot.root f := P.lift_X _ _
  have hto : toP (AdjoinRoot.root f) = P.X :=
    AdjoinRoot.liftAlgHom_root f (Algebra.ofId (Base k) P.Ring) P.X _
  let e : P.Ring ≃ₐ[Base k] AdjoinRoot f := AlgEquiv.ofAlgHom fromP toP
    (AdjoinRoot.algHom_ext ((congrArg fromP hto).trans hfrom))
    (P.hom_ext ((congrArg toP hfrom).trans hto))
  exact Algebra.IsStandardEtale.of_equiv e

/-- The Kummer base change on the Laurent x-chart is finite free of degree n,
and is étale whenever the characteristic does not divide n. -/
theorem finite_free_etale {n : ℕ} (hn : 0 < n) (hc : (n : k) ≠ 0) :
    letI := (puncturedMap k n).toAlgebra
    Module.Finite (Base k) (LaurentPolynomial k) ∧ Module.Free (Base k) (LaurentPolynomial k) ∧
      Module.finrank (Base k) (LaurentPolynomial k) = n ∧
      Algebra.Etale (Base k) (LaurentPolynomial k) := by
  let := (puncturedMap k n).toAlgebra
  let e : Model k n ≃ₐ[Base k] LaurentPolynomial k :=
    { toRingEquiv := modelEquiv k hn
      commutes' := fun a => toLaurent_of k n a }
  have hm : (equation k n).Monic := monic_X_pow_add_C _ hn.ne'
  let := hm.finite_adjoinRoot
  let := hm.free_adjoinRoot
  let := model_standardEtale k hn hc
  refine ⟨Module.Finite.equiv e.toLinearEquiv, Module.Free.of_basis
    ((Module.Free.chooseBasis (Base k) (Model k n)).map e.toLinearEquiv), ?_, Algebra.Etale.of_equiv e⟩
  rw [← e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis' hm).finrank]
  change (equation k n).natDegree = n
  exact natDegree_X_pow_add_C

/-- The chart used by the Hayes cover takes n = #k−1; this integer is
automatically invertible in the constant field. -/
theorem hayes_base_finite_free_etale [Fintype k] :
    let n := Fintype.card k - 1
    letI := (puncturedMap k n).toAlgebra
    Module.Finite (Base k) (LaurentPolynomial k) ∧ Module.Free (Base k) (LaurentPolynomial k) ∧
      Module.finrank (Base k) (LaurentPolynomial k) = n ∧
      Algebra.Etale (Base k) (LaurentPolynomial k) := by
  have h := Fintype.one_lt_card (α := k)
  apply finite_free_etale k (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card k), Nat.cast_one, Nat.cast_card_eq_zero, zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

end HereditaryAtomicity.PrimeCounterexample.HayesKummerChart

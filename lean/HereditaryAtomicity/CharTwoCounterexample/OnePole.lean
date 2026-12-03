import HereditaryAtomicity.ThirdParty.RiemannRoch.Genus.Ramification
import HereditaryAtomicity.AdditiveLengthCriteria
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.FieldSimp

/-!
# Pole sizes on the affine normalization of the polynomial line

The normalized degree of the norm restricts along finite extensions. When a
chart has one rational place at infinity, the product formula identifies this
degree with the negative of the order there divided by the function field degree.
-/

namespace HereditaryAtomicity.CharTwoCounterexample.OnePole

noncomputable section

open FunctionField FunctionField.Chart
open scoped Polynomial RatFunc

variable (k K : Type*) [Field k] [Field K] [Algebra k⟮X⟯ K]

/-- Norm degree divided by the degree of this stage over its rational function field. -/
noncomputable def poleSize (x : K) : ℚ :=
  ((Algebra.norm k⟮X⟯ x).intDegree : ℚ) / (Module.finrank k⟮X⟯ K : ℚ)

private theorem intDegree_pow (x : RatFunc k) (n : ℕ) :
    (x ^ n).intDegree = (n : ℤ) * x.intDegree := by
  by_cases hx : x = 0
  · subst x
    cases n <;> simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

section Finite

variable [FiniteDimensional k⟮X⟯ K]

theorem poleSize_mul (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    poleSize k K (x * y) = poleSize k K x + poleSize k K y := by
  unfold poleSize
  rw [map_mul, RatFunc.intDegree_mul ((Algebra.norm_ne_zero_iff (R := k⟮X⟯)).mpr hx)
      ((Algebra.norm_ne_zero_iff (R := k⟮X⟯)).mpr hy), Int.cast_add, add_div]

/-- At a fixed stage every positive pole size is at least the reciprocal of the degree. -/
theorem one_div_finrank_le_of_pos {x : K} (h : 0 < poleSize k K x) :
    1 / (Module.finrank k⟮X⟯ K : ℚ) ≤ poleSize k K x := by
  have hd : (0 : ℚ) < Module.finrank k⟮X⟯ K := by
    exact_mod_cast Module.finrank_pos (R := k⟮X⟯) (M := K)
  unfold poleSize at *
  apply (div_le_div_iff_of_pos_right hd).mpr
  have hx := (div_pos_iff_of_pos_right hd).mp h
  have hi : 0 < (Algebra.norm k⟮X⟯ x).intDegree := by exact_mod_cast hx
  exact_mod_cast Int.add_one_le_of_lt hi

/-- The base variable has normalized pole size one at every finite level. -/
theorem poleSize_X : poleSize k K (algebraMap k⟮X⟯ K RatFunc.X) = 1 := by
  have hd : (Module.finrank k⟮X⟯ K : ℚ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := k⟮X⟯) (M := K)).ne'
  simp [poleSize, Algebra.norm_algebraMap, intDegree_pow, hd]

end Finite

section Tower

variable (L : Type*) [Field L] [Algebra K L] [Algebra k⟮X⟯ L] [IsScalarTower k⟮X⟯ K L]
    [FiniteDimensional k⟮X⟯ K] [FiniteDimensional K L]

/-- The integer norm degree scales by the relative field degree. -/
theorem intDegree_norm_algebraMap (x : K) :
    (Algebra.norm k⟮X⟯ (algebraMap K L x)).intDegree =
      (Module.finrank K L : ℤ) * (Algebra.norm k⟮X⟯ x).intDegree := by
  rw [← Algebra.norm_norm (S := K), Algebra.norm_algebraMap, map_pow, intDegree_pow]

/-- The degree and the norm degree acquire the same factor in the field tower. -/
theorem poleSize_algebraMap (x : K) : poleSize k L (algebraMap K L x) = poleSize k K x := by
  unfold poleSize
  rw [intDegree_norm_algebraMap k K L x, ← Module.finrank_mul_finrank k⟮X⟯ K L]
  have hKL : (Module.finrank K L : ℚ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'
  have hFK : (Module.finrank k⟮X⟯ K : ℚ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := k⟮X⟯) (M := K)).ne'
  push_cast
  field_simp

end Tower

section Constants

open scoped TensorProduct nonZeroDivisors

variable {k₀ k' : Type*} [Field k₀] [Field k']

/-- Extend coefficients while fixing the rational function variable. -/
noncomputable def rationalConstantMap (f : k₀ →+* k') : RatFunc k₀ →+* RatFunc k' :=
  RatFunc.mapRingHom (Polynomial.mapRingHom f)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ f.injective))

/-- Extending the constants preserves the degree at infinity. -/
theorem intDegree_constantMap (f : k₀ →+* k') (x : RatFunc k₀) :
    (rationalConstantMap f x).intDegree = x.intDegree := by
  induction x using RatFunc.induction_on with
  | f p q hq =>
    rw [rationalConstantMap, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
    by_cases hp : p = 0
    · simp [hp]
    have hinj := Polynomial.map_injective _ f.injective
    have hp' : p.map f ≠ 0 := (map_ne_zero_iff (Polynomial.mapRingHom f) hinj).mpr hp
    have hq' : q.map f ≠ 0 := (map_ne_zero_iff (Polynomial.mapRingHom f) hinj).mpr hq
    change ((algebraMap _ (RatFunc k') (p.map f)) / (algebraMap _ _ (q.map f))).intDegree = _
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp') (RatFunc.algebraMap_ne_zero hq'),
      RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)]
    simp [Polynomial.natDegree_map_eq_of_injective f.injective]

private theorem norm_baseChange {F B S : Type*} [Field F] [Field B] [Field S] [Algebra F B]
    [Algebra F S] [FiniteDimensional F B] (x : B) :
    Algebra.norm S (1 ⊗ₜ[F] x : S ⊗[F] B) =
      algebraMap F S (Algebra.norm F x) := by
  rw [Algebra.norm_apply, ← Algebra.baseChange_lmul, LinearMap.det_baseChange, Algebra.norm_apply]

/-- Geometric constant extension preserves the normalized pole size. -/
theorem poleSize_constantExtension (f : k₀ →+* k') [Algebra (RatFunc k₀) (RatFunc k')]
    (hf : algebraMap (RatFunc k₀) (RatFunc k') = rationalConstantMap f)
    {K K' : Type*} [Field K] [Field K']
    [Algebra (RatFunc k₀) K] [FiniteDimensional (RatFunc k₀) K]
    [Algebra (RatFunc k') K']
    (e : ((RatFunc k') ⊗[(RatFunc k₀)] K) ≃ₐ[(RatFunc k')] K') (x : K) :
    poleSize k' K' (e (1 ⊗ₜ[(RatFunc k₀)] x)) = poleSize k₀ K x := by
  unfold poleSize
  rw [Algebra.norm_eq_of_algEquiv, norm_baseChange, hf, intDegree_constantMap,
    ← e.toLinearEquiv.finrank_eq, Module.finrank_baseChange]

end Constants

variable [Algebra k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

local instance : DecidableEq k⟮X⟯ := Classical.decEq _

/-- The chart has exactly one infinite place, with residue degree one. -/
structure RationalInfinity where
  point : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)
  unique : ∀ q, q = point
  rational : placeDegree k K (Sum.inr point) = 1

/-- Degree of the finite part of a principal divisor, using residue degrees. -/
noncomputable def finitePrincipalDegree (x : Kˣ) : ℤ :=
  (FractionalIdeal.principalDivisor (R := ringOfIntegers k K) (K := K)
    (Additive.ofMul x)).sum fun v m => m * (placeDegree k K (Sum.inl v) : ℤ)

/-- In the one-rational-infinity chart the order at infinity is the negative
degree of the field norm. -/
theorem order_infty_eq_neg_normDegree (P : RationalInfinity k K) (x : Kˣ) :
    principalDivisorA k K (Additive.ofMul x) (Sum.inr P.point) =
      -(Algebra.norm k⟮X⟯ (x : K)).intDegree := by
  classical
  let D := FractionalIdeal.principalDivisor (R := infiniteIntegers k K) (K := K) (Additive.ofMul x)
  have hs : D = Finsupp.single P.point (D P.point) := by
    ext v
    rw [P.unique v, Finsupp.single_eq_same]
  have h := infinitePrincipalDegree_eq_neg_intDegree_norm k K x
  change D.sum (fun v m => m * (placeDegree k K (Sum.inr v) : ℤ)) = _ at h
  conv at h => lhs; rw [hs]
  rw [Finsupp.sum_single_index (by simp), P.rational, Nat.cast_one, mul_one] at h
  rw [principalDivisorA_apply_infinite]
  exact h

/-- On nonzero affine functions the left side is the degree of the zero divisor. -/
theorem finitePrincipalDegree_eq_neg_order (P : RationalInfinity k K) (x : Kˣ) :
    finitePrincipalDegree k K x =
      -principalDivisorA k K (Additive.ofMul x) (Sum.inr P.point) := by
  rw [order_infty_eq_neg_normDegree, neg_neg]
  exact finitePrincipalDegree_eq_intDegree_norm k K x

theorem poleSize_eq_neg_order_div (P : RationalInfinity k K) (x : Kˣ) :
    poleSize k K (x : K) =
      -(principalDivisorA k K (Additive.ofMul x) (Sum.inr P.point) : ℚ) /
        (Module.finrank k⟮X⟯ K : ℚ) := by
  rw [order_infty_eq_neg_normDegree]
  simp [poleSize]

/-- In the valuation convention used for the stagewise Frobenius-root argument,
the discrete logarithm equals the unnormalized pole size. -/
theorem log_valuation_infty_eq_normDegree (P : RationalInfinity k K) (x : Kˣ) :
    WithZero.log (placeValuation k K (Sum.inr P.point) (x : K)) =
      (Algebra.norm k⟮X⟯ (x : K)).intDegree := by
  have h := placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul x) (Sum.inr P.point)
  change placeValuation k K (Sum.inr P.point) (x : K) = _ at h
  rw [h, WithZero.log_exp, order_infty_eq_neg_normDegree k K P x, neg_neg]

/-- Every finite coefficient of the divisor of an affine function is nonnegative. -/
theorem poleSize_nonneg (a : ringOfIntegers k K) (ha : a ≠ 0) :
    0 ≤ poleSize k K (a : K) := by
  let x := Units.mk0 (a : K) (ringOfIntegers_coe_ne_zero k K ha)
  have h : 0 ≤ finitePrincipalDegree k K x :=
    Finsupp.sum_nonneg fun v _ => mul_nonneg
      (by simpa only [principalDivisorA_apply_finite] using
        principalDivisorA_nonneg_at_finite_of_mem_ringOfIntegers k K ha v)
      (Int.natCast_nonneg _)
  change 0 ≤ (FractionalIdeal.principalDivisor _).sum _ at h
  rw [finitePrincipalDegree_eq_intDegree_norm k K x] at h
  unfold poleSize
  exact div_nonneg (by exact_mod_cast h) (Nat.cast_nonneg _)

/-- The normalized degree on the actual affine ring, in the form used by factorization lengths. -/
noncomputable def affineLength : NonnegativeAdditiveLength (ringOfIntegers k K) where
  degree a := (poleSize k K (a : K) : ℝ)
  nonneg a ha := by exact_mod_cast poleSize_nonneg k K a ha
  map_mul a b ha hb := by
    exact_mod_cast poleSize_mul k K (a : K) (b : K) (ringOfIntegers_coe_ne_zero k K ha)
      (ringOfIntegers_coe_ne_zero k K hb)

/-- The affine degree lies in the discrete lattice with the actual function field
degree as denominator. This is the common-stage discreteness needed for bounded lengths. -/
theorem affineLength_discrete (a : ringOfIntegers k K) (ha : a ≠ 0) :
    ∃ m : ℕ, (affineLength k K).degree a =
      (m : ℝ) / (Module.finrank k⟮X⟯ K : ℝ) := by
  let d := (Algebra.norm k⟮X⟯ (a : K)).intDegree
  have hd : 0 ≤ d := by
    have hpos : (0 : ℚ) < Module.finrank k⟮X⟯ K := by exact_mod_cast Module.finrank_pos
    have h := (le_div_iff₀ hpos).mp (poleSize_nonneg k K a ha)
    rw [zero_mul] at h
    exact_mod_cast h
  refine ⟨d.toNat, ?_⟩
  have hcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
  change (((d : ℚ) / (Module.finrank k⟮X⟯ K : ℚ) : ℚ) : ℝ) = _
  push_cast
  exact congrArg (fun z : ℝ => z / (Module.finrank k⟮X⟯ K : ℝ)) (by exact_mod_cast hcast.symm)

/-- Integer orders at the unique rational infinities scale by the actual relative field degree. -/
theorem order_algebraMap (L : Type*) [Field L] [Algebra K L] [Algebra k⟮X⟯ L]
    [IsScalarTower k⟮X⟯ K L] [FiniteDimensional K L] [Algebra k[X] L]
    [IsScalarTower k[X] k⟮X⟯ L] [_root_.FunctionField k L] [Algebra.IsSeparable k⟮X⟯ L]
    (P : RationalInfinity k K) (Q : RationalInfinity k L) (x : Kˣ) :
    principalDivisorA k L (Additive.ofMul (Units.map (algebraMap K L) x)) (Sum.inr Q.point) =
      (Module.finrank K L : ℤ) * principalDivisorA k K (Additive.ofMul x) (Sum.inr P.point) := by
  rw [order_infty_eq_neg_normDegree k L Q, order_infty_eq_neg_normDegree k K P]
  change -(Algebra.norm k⟮X⟯ (algebraMap K L (x : K))).intDegree = _
  rw [intDegree_norm_algebraMap k K L]
  ring

variable [Algebra k K] [IsScalarTower k k[X] K]

/-- A branch consuming the full absolute degree is the unique infinite place and is rational.
The fundamental degree bound counts all other branches with positive weights. -/
def rationalInfinityOfFullIndex
    (P : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K))
    (hidx : ramIdxInfty k K P.asIdeal = Module.finrank k⟮X⟯ K) : RationalInfinity k K := by
  classical
  let A := inftyValuationSubring k
  let S := infiniteIntegers k K
  let p := IsLocalRing.maximalIdeal A
  let places := IsDedekindDomain.primesOverFinset p S
  let w (I : Ideal S) := (ramIdxInfty k K I : ℤ) * (I.inertiaDeg A : ℤ)
  have hp : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField (IsLocalRing.maximalIdeal.isMaximal A)
    (IsDiscreteValuationRing.not_isField A)
  have hmem (Q : IsDedekindDomain.HeightOneSpectrum S) : Q.asIdeal ∈ places := by
    apply (IsDedekindDomain.mem_primesOverFinset_iff hp S).mpr
    exact ⟨Q.isPrime, ⟨(IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under A Q.asIdeal)).symm⟩⟩
  have hw (I : Ideal S) : 0 ≤ w I := by dsimp [w]; positivity
  have hpos (Q : IsDedekindDomain.HeightOneSpectrum S) : 0 < w Q.asIdeal := by
    apply mul_pos
    · exact_mod_cast ramificationIdx_pos_over_infty k K Q
    · exact_mod_cast Ideal.inertiaDeg_pos Q.asIdeal A
  have hsum : places.sum w ≤ Module.finrank k⟮X⟯ K := by
    simpa only [deg_polarDivisor_XK_eq_primesOverFinset_sum] using deg_polarX_le_finrank k K
  have hP : w P.asIdeal ≤ places.sum w := Finset.single_le_sum (fun I _ => hw I) (hmem P)
  have hPweight : w P.asIdeal = Module.finrank k⟮X⟯ K := by
    apply le_antisymm (hP.trans hsum)
    change _ ≤ (ramIdxInfty k K P.asIdeal : ℤ) * (P.asIdeal.inertiaDeg A : ℤ)
    rw [hidx]
    have hf : (1 : ℤ) ≤ P.asIdeal.inertiaDeg A := by exact_mod_cast Ideal.inertiaDeg_pos P.asIdeal A
    nlinarith [Nat.cast_nonneg (α := ℤ) (Module.finrank k⟮X⟯ K)]
  refine ⟨P, ?_, ?_⟩
  · intro Q
    apply IsDedekindDomain.HeightOneSpectrum.ext
    by_contra hne
    have hQ : w Q.asIdeal ≤ (places.erase P.asIdeal).sum w :=
      Finset.single_le_sum (fun I _ => hw I) (Finset.mem_erase.mpr ⟨hne, hmem Q⟩)
    have heq := Finset.sum_erase_add _ w (hmem P)
    linarith [hpos Q]
  · rw [placeDegree_infinite_eq_inertiaDeg]
    change (ramIdxInfty k K P.asIdeal : ℤ) * (P.asIdeal.inertiaDeg A : ℤ) =
      Module.finrank k⟮X⟯ K at hPweight
    rw [hidx] at hPweight
    have hn : (0 : ℤ) < Module.finrank k⟮X⟯ K := by exact_mod_cast Module.finrank_pos
    exact_mod_cast (show (P.asIdeal.inertiaDeg A : ℤ) = 1 by nlinarith)

/-- The unique rational infinite prime has full ramification index above the rational line. -/
theorem ramificationIdx_eq_finrank (P : RationalInfinity k K) :
    ramIdxInfty k K P.point.asIdeal = Module.finrank k⟮X⟯ K := by
  let x := Units.mk0 (XK k K) (XK_ne_zero k K)
  have h := order_infty_eq_neg_normDegree k K P x
  rw [principalDivisorA_XK_at_infinite] at h
  change -(ramIdxInfty k K P.point.asIdeal : ℤ) =
    -(Algebra.norm k⟮X⟯ (algebraMap k⟮X⟯ K RatFunc.X)).intDegree at h
  simpa [Algebra.norm_algebraMap, intDegree_pow] using h

/-- A nonzero affine element of size zero is algebraic over the constants. -/
theorem isAlgebraic_of_poleSize_zero (P : RationalInfinity k K)
    (a : ringOfIntegers k K) (ha : a ≠ 0) (hsize : poleSize k K (a : K) = 0) :
    IsAlgebraic k (a : K) := by
  let x := Units.mk0 (a : K) (ringOfIntegers_coe_ne_zero k K ha)
  have hd : (Module.finrank k⟮X⟯ K : ℚ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := k⟮X⟯) (M := K)).ne'
  have hn : (Algebra.norm k⟮X⟯ (a : K)).intDegree = 0 := by
    have := (div_eq_zero_iff.mp hsize).resolve_right hd
    exact_mod_cast this
  apply isAlgebraic_of_placeValuation_le_one k K
  rintro (v | v)
  · exact v.valuation_le_one (K := K) a
  · rw [P.unique v]
    have hv := placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul x) (Sum.inr P.point)
    rw [order_infty_eq_neg_normDegree k K P x] at hv
    change placeValuation k K _ (a : K) = WithZero.exp (-(-(Algebra.norm k⟮X⟯ (a : K)).intDegree)) at hv
    simpa only [hn, neg_zero, WithZero.exp_zero] using hv.le

/-- A single residue-degree-one infinite place forces all algebraic constants to be in the base field. -/
theorem isFullConstantField_of_rational_infinity
    (P : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K))
    (hP : placeDegree k K (Sum.inr P) = 1) : IsFullConstantField k K := by
  let O := inftyValuationSubring k
  let S := infiniteIntegers k K
  let E := algebraicClosure k K
  let : Field (S ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  have : IsScalarTower k O K := .to₁₂₄ k O S K
  let lift : E →ₐ[k] S := {
    toFun := fun x => ⟨x.val, (mem_algebraicClosure_iff.mp x.property).isIntegral.tower_top⟩
    map_one' := rfl
    map_zero' := rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun c => Subtype.ext (IsScalarTower.algebraMap_apply k S K c) }
  let red := (Ideal.Quotient.mkₐ k P.asIdeal).comp lift
  have hdim : Module.finrank k (S ⧸ P.asIdeal) = 1 := hP
  have : Module.Free k (S ⧸ P.asIdeal) := Module.Free.of_divisionRing k _
  have hsur := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdim).2
  refine ⟨fun x hx => ?_⟩
  let a : E := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  obtain ⟨c, hc⟩ := hsur (red a)
  have hca : algebraMap k E c = a := red.injective ((red.commutes c).trans hc)
  exact ⟨c, (congrArg (fun y : E => (y : K)) hca).symm⟩

/-- Over the full constant field, the elements of size zero in the affine normalization
are exactly the constants. -/
theorem poleSize_eq_zero_iff (P : RationalInfinity k K)
    (a : ringOfIntegers k K) :
    poleSize k K (a : K) = 0 ↔ ∃ c : k, (a : K) = algebraMap k K c := by
  have : FunctionField.IsFullConstantField k K :=
    isFullConstantField_of_rational_infinity k K P.point P.rational
  by_cases ha : a = 0
  · subst a
    simp only [Subalgebra.coe_zero, poleSize, Algebra.norm_zero, RatFunc.intDegree_zero, Int.cast_zero, zero_div, true_iff]
    exact ⟨0, (map_zero _).symm⟩
  constructor
  · intro h
    exact FunctionField.IsFullConstantField.algebraic_mem (a : K)
      (isAlgebraic_of_poleSize_zero k K P a ha h)
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact ringOfIntegers_coe_ne_zero k K ha (by simpa using hc)
    let x : Kˣ := Units.map (algebraMap k K) (Units.mk0 c hc0)
    have h := order_infty_eq_neg_normDegree k K P x
    rw [principalDivisorA_algebraMap, Finsupp.zero_apply] at h
    change 0 = -(Algebra.norm k⟮X⟯ (algebraMap k K c)).intDegree at h
    have hzero := neg_eq_zero.mp h.symm
    simp [poleSize, hc, hzero]

end

end HereditaryAtomicity.CharTwoCounterexample.OnePole

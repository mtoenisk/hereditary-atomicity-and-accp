import HereditaryAtomicity.CharTwoCounterexample.OnePole

/-!
# Leading coefficients at a rational place

Two elements with the same nonzero valuation have a quotient of value one.
If constants surject onto the residue field, its residue determines a scalar
multiple of the second element which cancels the leading term of the first.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveRationalResidue

open IsDedekindDomain
open scoped WithZero Polynomial RatFunc

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K]
  [LinearOrderedCommGroupWithZero Γ]

private theorem exists_cancel_of_unit_approximation (v : Valuation K Γ)
    (happrox : ∀ z : K, v z = 1 → ∃ c : k, v (z - algebraMap k K c) < 1)
    {x y : K} (hy : y ≠ 0) (hxy : v x = v y) :
    ∃ c : k, v (x - algebraMap k K c * y) < v x := by
  have hvy : v y ≠ 0 := v.ne_zero_iff.mpr hy
  obtain ⟨c, hc⟩ := happrox (x / y) (by rw [map_div₀, hxy, div_self hvy])
  refine ⟨c, ?_⟩
  rw [show x - algebraMap k K c * y = (x / y - algebraMap k K c) * y by
    rw [sub_mul, div_mul_cancel₀ x hy], map_mul, hxy]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hc (pos_iff_ne_zero.mpr hvy)

/-- Surjectivity of reduction on the constants gives leading-term cancellation
for any valued field, with an arbitrary ordered value group. -/
theorem exists_cancel_of_surjective_residue (v : Valuation K Γ)
    (i : k →+* v.valuationSubring) (hi : ∀ c, (i c : K) = algebraMap k K c)
    (hsur : Function.Surjective ((IsLocalRing.residue _).comp i))
    {x y : K} (hy : y ≠ 0) (hxy : v x = v y) :
    ∃ c : k, v (x - algebraMap k K c * y) < v x := by
  apply exists_cancel_of_unit_approximation v _ hy hxy
  intro z hz
  let u : v.valuationSubring := ⟨z, hz.le⟩
  obtain ⟨c, hc⟩ := hsur (IsLocalRing.residue _ u)
  have hred : IsLocalRing.residue _ (u - i c) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hc.symm
  refine ⟨c, ?_⟩
  have h := v.mem_maximalIdeal_iff.mp ((IsLocalRing.residue_eq_zero_iff _).mp hred)
  change v (z - (i c : K)) < 1 at h
  simpa only [hi] using h

section HeightOne

variable {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra k B]
  [Algebra B K] [IsFractionRing B K] [IsScalarTower k B K]

/-- At a height-one prime it suffices for constants to cover the residue
classes in the affine quotient. -/
theorem exists_cancel_at_prime (P : HeightOneSpectrum B)
    (hsur : Function.Surjective (algebraMap k (B ⧸ P.asIdeal)))
    {x y : K} (hy : y ≠ 0) (hxy : P.valuation K x = P.valuation K y) :
    ∃ c : k, P.valuation K (x - algebraMap k K c * y) < P.valuation K x := by
  apply exists_cancel_of_unit_approximation (P.valuation K) _ hy hxy
  intro z hz
  obtain ⟨a, ha⟩ := P.exists_valuation_sub_lt_of_integer hz.le 1
  have ha' : P.valuation K (algebraMap B K a - z) < 1 := ha
  obtain ⟨c, hc⟩ := hsur (Ideal.Quotient.mk _ a)
  have hmem : a - algebraMap k B c ∈ P.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    exact hc.symm
  have h := (P.valuation_lt_one_iff_mem (K := K) _).mpr hmem
  change P.valuation K (algebraMap B K (a - algebraMap k B c)) < 1 at h
  rw [map_sub, ← IsScalarTower.algebraMap_apply] at h
  rw [(P.valuation K).map_sub_swap] at ha'
  refine ⟨c, ?_⟩
  rw [show z - algebraMap k K c =
    (z - algebraMap B K a) + (algebraMap B K a - algebraMap k K c) by abel]
  exact ((P.valuation K).map_add _ _).trans_lt (max_lt ha' h)

end HeightOne

section Infinity

open CharTwoCounterexample FunctionField FunctionField.Chart

variable [Algebra k⟮X⟯ K] [Algebra k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K] [IsScalarTower k k[X] K]

local instance : DecidableEq k⟮X⟯ := Classical.decEq _

omit [Algebra k K] [IsScalarTower k[X] k⟮X⟯ K] [IsScalarTower k k[X] K] in
/-- An infinite prime of inertia degree one has exactly the constant residue
classes, regardless of how many infinite primes the curve has. -/
theorem residue_surjective_of_inertiaDegree_one (P : HeightOneSpectrum (infiniteIntegers k K))
    (hP : P.asIdeal.inertiaDeg (inftyValuationSubring k) = 1) :
    Function.Surjective (algebraMap k (infiniteIntegers k K ⧸ P.asIdeal)) := by
  let S := infiniteIntegers k K
  let : Field (S ⧸ P.asIdeal) := Ideal.Quotient.field _
  have : Module.Free k (S ⧸ P.asIdeal) := Module.Free.of_divisionRing k _
  have hdim : Module.finrank k (S ⧸ P.asIdeal) = 1 :=
    (placeDegree_infinite_eq_inertiaDeg k K P).trans hP
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdim).2

omit [Algebra k K] [IsScalarTower k[X] k⟮X⟯ K] [IsScalarTower k k[X] K] in
/-- At rational infinity every residue class comes from the constants. -/
theorem residue_surjective_at_infinity (P : OnePole.RationalInfinity k K) :
    Function.Surjective (algebraMap k (infiniteIntegers k K ⧸ P.point.asIdeal)) :=
  residue_surjective_of_inertiaDegree_one P.point
    ((placeDegree_infinite_eq_inertiaDeg k K P.point).symm.trans P.rational)

/-- At the rational infinity of the curve, a constant multiple cancels the
leading pole of equal-valued elements. This also covers exact cancellation. -/
theorem exists_cancel_at_infinity (P : OnePole.RationalInfinity k K)
    {x y : K} (hy : y ≠ 0) (hxy : P.point.valuation K x = P.point.valuation K y) :
    ∃ c : k, P.point.valuation K (x - algebraMap k K c * y) < P.point.valuation K x :=
  exists_cancel_at_prime P.point (residue_surjective_at_infinity P) hy hxy

/-- The cancellation takes place inside any affine algebra represented in the
function field. -/
theorem exists_cancel_affine_at_infinity (P : OnePole.RationalInfinity k K)
    {A : Type*} [CommRing A] [Algebra k A] (e : A →ₐ[k] K)
    {x y : A} (hy : e y ≠ 0) (hxy : P.point.valuation K (e x) = P.point.valuation K (e y)) :
    ∃ c : k, P.point.valuation K (e (x - algebraMap k A c * y)) < P.point.valuation K (e x) := by
  simpa only [map_sub, map_mul, AlgHom.commutes] using exists_cancel_at_infinity P hy hxy

end Infinity

end HereditaryAtomicity.PrimeCounterexample.CurveRationalResidue

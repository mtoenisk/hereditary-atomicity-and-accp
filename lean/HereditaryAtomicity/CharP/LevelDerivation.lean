import HereditaryAtomicity.CharP.SeparableLevels
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Derivations in a single Frobenius coordinate

This supplies the derivation step for characteristic-p semilocal domains. For a field
`F` of prime characteristic `p`, a coordinate `x` outside the p-th powers with
`F = F^p(x)` determines a unique ordinary derivation taking `x` to `1`.
Its kernel is exactly the p-th powers. These derivations commute with field
embeddings preserving the coordinate, so the ambient derivation restricts to
each level possessing the same Frobenius coordinate.

The constructor uses the derivative on polynomials over `F^p`, which descends
through evaluation because the coordinate's minimal polynomial has zero
derivative. Thus it does not need an extension theorem for derivations over
separable extensions. The generic core accepts explicit field generation.
The final `functionFieldDerivation` constructor derives that generation from
transcendence degree one over perfect constants, and proves stability and the
exact p-th-power kernel on every actual intermediate field containing the
coordinate. No separability, Frobenius-degree, or derivation-existence premise
is imposed on these final statements.
-/

noncomputable section
open Polynomial
namespace HereditaryAtomicity.CharP
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Algebraic field generation by one element also gives polynomial generation. -/
lemma aeval_surjective_of_adjoin (x : F) (hx : IsAlgebraic K x)
    (hgen : IntermediateField.adjoin K {x} = ⊤) :
    Function.Surjective (aeval x : K[X] →ₐ[K] F) := by
  have h : Algebra.adjoin K {x} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hx, hgen]
    rfl
  intro y
  apply Algebra.adjoin_mem_exists_aeval
  rw [h]
  trivial

/-- A zero derivative of the minimal polynomial makes evaluation's kernel stable. -/
lemma derivative_aeval_zero_of_minpoly_derivative_zero (x : F)
    (hd : (minpoly K x).derivative = 0) (q : K[X]) (hq : aeval x q = 0) :
    aeval x q.derivative = 0 := by
  obtain ⟨r, rfl⟩ := minpoly.dvd K x hq
  simp [derivative_mul, hd, minpoly.aeval]

/-- Descend polynomial differentiation through a single algebraic generator. -/
def normalizedDerivation (x : F) (hx : IsAlgebraic K x)
    (hgen : IntermediateField.adjoin K {x} = ⊤)
    (hd : (minpoly K x).derivative = 0) : Derivation K F F :=
  Derivation.liftOfSurjective (f := aeval x) (aeval_surjective_of_adjoin x hx hgen)
    (d := Polynomial.derivative') (derivative_aeval_zero_of_minpoly_derivative_zero x hd)

set_option backward.isDefEq.respectTransparency false in
lemma normalizedDerivation_apply (x : F) (hx : IsAlgebraic K x)
    (hgen : IntermediateField.adjoin K {x} = ⊤)
    (hd : (minpoly K x).derivative = 0) : normalizedDerivation x hx hgen hd x = 1 := by
  conv_lhs => arg 2; rw [← aeval_X (R := K) x]
  rw [normalizedDerivation, Derivation.liftOfSurjective_apply]
  simp

/-- The constants of a field derivation form an actual intermediate field. -/
def derivationConstants (d : Derivation K F F) : IntermediateField K F where
  carrier := {x | d x = 0}
  zero_mem' := map_zero d
  add_mem' hx hy := by
    change d _ = 0 at hx hy ⊢
    simp [map_add, hx, hy]
  one_mem' := d.map_one_eq_zero
  mul_mem' hx hy := by
    change d _ = 0 at hx hy ⊢
    simp [Derivation.leibniz, hx, hy]
  inv_mem' x hx := by
    change d x = 0 at hx
    change d x⁻¹ = 0
    simp [Derivation.leibniz_inv, hx]
  algebraMap_mem' a := d.map_algebraMap a

/-- A nonzero derivation of a prime-degree extension has precisely the base constants. -/
lemma derivationConstants_eq_bot (d : Derivation K F F)
    (hp : Nat.Prime (Module.finrank K F)) (x : F) (hx : d x ≠ 0) :
    derivationConstants d = ⊥ := by
  let := IntermediateField.isSimpleOrder_of_finrank_prime K F hp
  rcases eq_bot_or_eq_top (derivationConstants d) with h | h
  · exact h
  · exfalso
    apply hx
    have : x ∈ derivationConstants d := by rw [h]; trivial
    exact this

/-- Exact elementwise form of the prime-degree constants theorem. -/
lemma derivation_eq_zero_iff_mem_range (d : Derivation K F F)
    (hp : Nat.Prime (Module.finrank K F)) (x : F) (hx : d x ≠ 0) (y : F) :
    d y = 0 ↔ y ∈ Set.range (algebraMap K F) := by
  change y ∈ derivationConstants d ↔ _
  rw [derivationConstants_eq_bot d hp x hx]
  rfl
/-- The value on an algebraic field generator uniquely determines the derivation. -/
lemma normalizedDerivation_unique (x : F) (hx : IsAlgebraic K x)
    (hgen : IntermediateField.adjoin K {x} = ⊤)
    (hd : (minpoly K x).derivative = 0) (d : Derivation K F F) (h : d x = 1) :
    d = normalizedDerivation x hx hgen hd := by
  apply Derivation.ext
  intro y
  obtain ⟨q, rfl⟩ := aeval_surjective_of_adjoin x hx hgen y
  rw [d.comp_aeval_eq, (normalizedDerivation x hx hgen hd).comp_aeval_eq,
    normalizedDerivation_apply, h]

/-- A purely inseparable element outside the base has inseparable minimal polynomial. -/
lemma minpoly_derivative_eq_zero_of_purelyInseparable (p : ℕ) [Fact p.Prime]
    [CharP K p] [IsPurelyInseparable K F] (x : F)
    (hx : x ∉ Set.range (algebraMap K F)) : (minpoly K x).derivative = 0 := by
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C K p x
  have hn : n ≠ 0 := by
    intro hn
    subst n
    have h := minpoly.aeval K x
    rw [ha] at h
    simp only [pow_zero, pow_one, map_sub, aeval_X, aeval_C, sub_eq_zero] at h
    exact hx ⟨a, h.symm⟩
  rw [ha, derivative_sub, derivative_C, sub_zero, derivative_pow, derivative_X,
    mul_one, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hn, map_zero, zero_mul]

section ChangeConstants
variable {R : Type*} [CommSemiring R] [Algebra R F]

/-- Regard a derivation as linear over any field that it annihilates. -/
def derivationOverConstants (d : Derivation R F F)
    (h : ∀ a : K, d (algebraMap K F a) = 0) : Derivation K F F where
  toFun := d
  map_add' := map_add d
  map_smul' a b := by simp [Algebra.smul_def, Derivation.leibniz, h]
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' := d.leibniz

@[simp]
lemma derivationOverConstants_apply (d : Derivation R F F)
    (h : ∀ a : K, d (algebraMap K F a) = 0) (x : F) :
    derivationOverConstants d h x = d x := rfl
/-- Every ordinary derivation in characteristic `p` kills p-th powers. -/
lemma derivation_pow_char (d : Derivation R F F) (p : ℕ) [CharP F p] (x : F) :
    d (x ^ p) = 0 := by
  rw [d.leibniz_pow]
  simp [nsmul_eq_mul, CharP.cast_eq_zero]
end ChangeConstants

section Compatibility
variable {L : Type*} [Field L] [Algebra K L] [Algebra L F] [IsScalarTower K L F]

/-- Agreement at one algebraic generator forces compatibility throughout a field tower. -/
lemma derivation_compatible_of_adjoin (x : L) (hx : IsAlgebraic K x)
    (hgen : IntermediateField.adjoin K {x} = ⊤)
    (dL : Derivation K L L) (dF : Derivation K F F)
    (h : dF (algebraMap L F x) = algebraMap L F (dL x)) (y : L) :
    dF (algebraMap L F y) = algebraMap L F (dL y) := by
  obtain ⟨q, rfl⟩ := aeval_surjective_of_adjoin x hx hgen y
  have heq : (dF.compAlgebraMap L) =
      (Algebra.linearMap L F).compDer dL := by
    apply Derivation.ext
    intro z
    obtain ⟨r, rfl⟩ := aeval_surjective_of_adjoin x hx hgen z
    rw [Derivation.comp_aeval_eq, Derivation.comp_aeval_eq]
    congr 1
  exact Derivation.congr_fun heq _
end Compatibility

section FrobeniusCoordinates
variable (F) (p : ℕ) [Fact p.Prime] [CharP F p]

/-- Differentiation with respect to a generator over the actual p-th-power subfield. -/
def pthCoordinateDerivation (x : F) (hx : x ∉ pthPowers F p)
    (hgen : IntermediateField.adjoin (pthPowers F p) {x} = ⊤) :
    Derivation (pthPowers F p) F F :=
  normalizedDerivation x (Algebra.IsAlgebraic.isAlgebraic x) hgen
    (minpoly_derivative_eq_zero_of_purelyInseparable p x (by
      rintro ⟨z, hz⟩
      change (z : F) = x at hz
      exact hx (hz ▸ z.property)))

@[simp]
lemma pthCoordinateDerivation_apply (x : F) (hx : x ∉ pthPowers F p)
    (hgen : IntermediateField.adjoin (pthPowers F p) {x} = ⊤) :
    pthCoordinateDerivation F p x hx hgen x = 1 :=
  normalizedDerivation_apply ..

/-- The kernel is exactly the actual p-th powers, with no supplied kernel hypothesis. -/
lemma pthCoordinateDerivation_eq_zero_iff (x : F) (hx : x ∉ pthPowers F p)
    (hgen : IntermediateField.adjoin (pthPowers F p) {x} = ⊤) (y : F) :
    pthCoordinateDerivation F p x hx hgen y = 0 ↔ ∃ z : F, z ^ p = y := by
  have hrank : Module.finrank (pthPowers F p) F = p := by
    have h := finrank_adjoin_pthPowers_of_not_mem (Fact.out : p.Prime) hx
    rw [hgen, IntermediateField.finrank_top'] at h
    exact h
  have hp : Nat.Prime (Module.finrank (pthPowers F p) F) := by rw [hrank]; exact Fact.out
  rw [derivation_eq_zero_iff_mem_range _ hp x (by simp)]
  constructor
  · rintro ⟨z, rfl⟩
    exact (mem_pthPowers F p (z : F)).mp z.property
  · rintro ⟨z, hz⟩
    exact ⟨⟨y, z, hz⟩, rfl⟩

/-- The coordinate derivative as an ordinary derivation, represented over `ℤ`. -/
def coordinateDerivation (x : F) (hx : x ∉ pthPowers F p)
    (hgen : IntermediateField.adjoin (pthPowers F p) {x} = ⊤) : Derivation ℤ F F :=
  (pthCoordinateDerivation F p x hx hgen).restrictScalars ℤ

@[simp]
lemma coordinateDerivation_apply (x : F) (hx : x ∉ pthPowers F p)
    (hgen : IntermediateField.adjoin (pthPowers F p) {x} = ⊤) :
    coordinateDerivation F p x hx hgen x = 1 :=
  pthCoordinateDerivation_apply F p x hx hgen

/-- Exact p-th-power kernel of the ordinary coordinate derivation. -/
lemma coordinateDerivation_eq_zero_iff (x : F) (hx : x ∉ pthPowers F p)
    (hgen : IntermediateField.adjoin (pthPowers F p) {x} = ⊤) (y : F) :
    coordinateDerivation F p x hx hgen y = 0 ↔ ∃ z : F, z ^ p = y :=
  pthCoordinateDerivation_eq_zero_iff F p x hx hgen y
/-- Uniqueness among all ordinary derivations normalized at the coordinate. -/
lemma coordinateDerivation_unique (x : F) (hx : x ∉ pthPowers F p)
    (hgen : IntermediateField.adjoin (pthPowers F p) {x} = ⊤)
    (d : Derivation ℤ F F) (hd : d x = 1) : d = coordinateDerivation F p x hx hgen := by
  have hconst (a : pthPowers F p) : d (algebraMap (pthPowers F p) F a) = 0 := by
    obtain ⟨z, hz⟩ := (mem_pthPowers F p (a : F)).mp a.property
    change d (a : F) = 0
    rw [← hz]
    exact derivation_pow_char d p z
  let d' : Derivation (pthPowers F p) F F := derivationOverConstants d hconst
  have heq : d' = pthCoordinateDerivation F p x hx hgen :=
    normalizedDerivation_unique x _ hgen _ d' hd
  exact Derivation.ext fun y ↦ Derivation.congr_fun heq y

set_option backward.isDefEq.respectTransparency false in
/-- The ambient coordinate derivative restricts to the coordinate derivative of a level. -/
lemma coordinateDerivation_compatible {L : Type*} [Field L] [CharP L p] [Algebra L F]
    (x : L) (hxL : x ∉ pthPowers L p)
    (hgenL : IntermediateField.adjoin (pthPowers L p) {x} = ⊤)
    (hxF : algebraMap L F x ∉ pthPowers F p)
    (hgenF : IntermediateField.adjoin (pthPowers F p) {algebraMap L F x} = ⊤)
    (y : L) :
    coordinateDerivation F p (algebraMap L F x) hxF hgenF (algebraMap L F y) =
      algebraMap L F (coordinateDerivation L p x hxL hgenL y) := by
  let : Algebra (pthPowers L p) F :=
    Algebra.compHom F (algebraMap (pthPowers L p) L)
  have : IsScalarTower (pthPowers L p) L F := by infer_instance
  let dF := coordinateDerivation F p (algebraMap L F x) hxF hgenF
  have hconst (a : pthPowers L p) : dF (algebraMap (pthPowers L p) F a) = 0 := by
    obtain ⟨z, hz⟩ := (mem_pthPowers L p (a : L)).mp a.property
    change dF (algebraMap L F (a : L)) = 0
    rw [← hz, map_pow]
    exact derivation_pow_char dF p _
  let dF' : Derivation (pthPowers L p) F F := derivationOverConstants dF hconst
  have hnorm : dF' (algebraMap L F x) =
      algebraMap L F (pthCoordinateDerivation L p x hxL hgenL x) := by
    change coordinateDerivation F p (algebraMap L F x) hxF hgenF (algebraMap L F x) = _
    simp
  exact derivation_compatible_of_adjoin x (Algebra.IsAlgebraic.isAlgebraic x) hgenL
    (pthCoordinateDerivation L p x hxL hgenL) dF' hnorm y
/-- The same coordinate derivative is linear over every perfect coefficient field. -/
def perfectBaseCoordinateDerivation (k : Type*) [Field k] [Algebra k F]
    [PerfectField k] [ExpChar k p] (x : F) (hx : x ∉ pthPowers F p)
    (hgen : IntermediateField.adjoin (pthPowers F p) {x} = ⊤) : Derivation k F F :=
  derivationOverConstants (coordinateDerivation F p x hx hgen) fun a ↦
    (coordinateDerivation_eq_zero_iff F p x hx hgen (algebraMap k F a)).mpr
      ((mem_pthPowers F p _).mp (algebraMap_mem_pthPowers k a))

variable [Algebra (ZMod p) F]

/-- Coordinate differentiation as a derivation over the actual prime field. -/
def primeFieldCoordinateDerivation (x : F) (hx : x ∉ pthPowers F p)
    (hgen : IntermediateField.adjoin (pthPowers F p) {x} = ⊤) :
    Derivation (ZMod p) F F := perfectBaseCoordinateDerivation F p (ZMod p) x hx hgen

@[simp]
lemma primeFieldCoordinateDerivation_apply (x : F) (hx : x ∉ pthPowers F p)
    (hgen : IntermediateField.adjoin (pthPowers F p) {x} = ⊤) (y : F) :
    primeFieldCoordinateDerivation F p x hx hgen y = coordinateDerivation F p x hx hgen y := rfl

/-- The prime-field-linear form retains the exact p-th-power kernel. -/
lemma primeFieldCoordinateDerivation_eq_zero_iff (x : F) (hx : x ∉ pthPowers F p)
    (hgen : IntermediateField.adjoin (pthPowers F p) {x} = ⊤) (y : F) :
    primeFieldCoordinateDerivation F p x hx hgen y = 0 ↔ ∃ z : F, z ^ p = y :=
  coordinateDerivation_eq_zero_iff F p x hx hgen y
end FrobeniusCoordinates

section FunctionField

variable (k F : Type*) [Field k] [Field F] [Algebra k F]
    (p : ℕ) [Fact p.Prime] [CharP F p] [ExpChar k p] [PerfectField k]

/-- The normalized coordinate derivation on an arbitrary one-variable field over perfect constants. -/
def functionFieldDerivation (htr : Algebra.trdeg k F = 1)
    (x : F) (hx : x ∉ pthPowers F p) : Derivation k F F :=
  perfectBaseCoordinateDerivation F p k x hx
    (adjoin_pthPowers_eq_top_of_trdeg_one k F p Fact.out htr hx)

@[simp]
lemma functionFieldDerivation_apply (htr : Algebra.trdeg k F = 1)
    (x : F) (hx : x ∉ pthPowers F p) : functionFieldDerivation k F p htr x hx x = 1 :=
  coordinateDerivation_apply F p x hx
    (adjoin_pthPowers_eq_top_of_trdeg_one k F p Fact.out htr hx)

lemma functionFieldDerivation_eq_zero_iff (htr : Algebra.trdeg k F = 1)
    (x : F) (hx : x ∉ pthPowers F p) (y : F) :
    functionFieldDerivation k F p htr x hx y = 0 ↔ ∃ z : F, z ^ p = y :=
  coordinateDerivation_eq_zero_iff F p x hx
    (adjoin_pthPowers_eq_top_of_trdeg_one k F p Fact.out htr hx) y

lemma functionFieldDerivation_compatible (htr : Algebra.trdeg k F = 1)
    (L : IntermediateField k F) (x : L) (hx : (x : F) ∉ pthPowers F p) (y : L) :
    functionFieldDerivation k F p htr (x : F) hx (y : F) =
      (functionFieldDerivation k L p
        (trdeg_intermediateField_eq_one k F p htr L hx) x
        (not_mem_pthPowers_of_coe_not_mem p L hx) y : F) :=
  coordinateDerivation_compatible F p x (not_mem_pthPowers_of_coe_not_mem p L hx)
    (adjoin_pthPowers_eq_top_of_trdeg_one k L p Fact.out
      (trdeg_intermediateField_eq_one k F p htr L hx)
      (not_mem_pthPowers_of_coe_not_mem p L hx)) hx
    (adjoin_pthPowers_eq_top_of_trdeg_one k F p Fact.out htr hx) y

lemma functionFieldDerivation_mem_intermediateField (htr : Algebra.trdeg k F = 1)
    (L : IntermediateField k F) (x : F) (hx : x ∉ pthPowers F p) (hxL : x ∈ L)
    (y : L) : functionFieldDerivation k F p htr x hx (y : F) ∈ L := by
  rw [functionFieldDerivation_compatible k F p htr L (⟨x, hxL⟩ : L) hx y]
  exact (functionFieldDerivation k L p
    (trdeg_intermediateField_eq_one k F p htr L (t := ⟨x, hxL⟩) hx) ⟨x, hxL⟩
    (not_mem_pthPowers_of_coe_not_mem p L hx) y).property

lemma functionFieldDerivation_eq_zero_iff_level_pthPower (htr : Algebra.trdeg k F = 1)
    (L : IntermediateField k F) (x : F) (hx : x ∉ pthPowers F p) (hxL : x ∈ L)
    (y : L) : functionFieldDerivation k F p htr x hx (y : F) = 0 ↔
      ∃ z : L, z ^ p = y := by
  rw [functionFieldDerivation_compatible k F p htr L (⟨x, hxL⟩ : L) hx y]
  rw [← IntermediateField.coe_zero L, Subtype.coe_inj]
  exact functionFieldDerivation_eq_zero_iff k L p _ _ _ y

lemma functionFieldDerivation_unique (htr : Algebra.trdeg k F = 1)
    (x : F) (hx : x ∉ pthPowers F p) (d : Derivation k F F) (hd : d x = 1) :
    d = functionFieldDerivation k F p htr x hx := by
  have h := coordinateDerivation_unique F p x hx
    (adjoin_pthPowers_eq_top_of_trdeg_one k F p Fact.out htr hx)
    (d.restrictScalars ℤ) hd
  exact Derivation.ext fun y ↦ Derivation.congr_fun h y

lemma existsUnique_functionFieldDerivation (htr : Algebra.trdeg k F = 1)
    (x : F) (hx : x ∉ pthPowers F p) : ∃! d : Derivation k F F, d x = 1 :=
  ⟨functionFieldDerivation k F p htr x hx, functionFieldDerivation_apply k F p htr x hx,
    fun d hd ↦ functionFieldDerivation_unique k F p htr x hx d hd⟩

lemma functionFieldDerivation_mem_level (htr : Algebra.trdeg k F = 1)
    (x : F) (hx : x ∉ pthPowers F p)
    (L : IntermediateField (IntermediateField.adjoin k {x}) F) (y : L) :
    functionFieldDerivation k F p htr x hx (y : F) ∈ L := by
  apply functionFieldDerivation_mem_intermediateField k F p htr (L.restrictScalars k) x hx
  have h := (levelCoordinate k F x L).property
  simpa using h

lemma functionFieldDerivation_eq_zero_iff_actual_level_pthPower
    (htr : Algebra.trdeg k F = 1) (x : F) (hx : x ∉ pthPowers F p)
    (L : IntermediateField (IntermediateField.adjoin k {x}) F) (y : L) :
    functionFieldDerivation k F p htr x hx (y : F) = 0 ↔ ∃ z : L, z ^ p = y := by
  apply functionFieldDerivation_eq_zero_iff_level_pthPower k F p htr (L.restrictScalars k) x hx
  have h := (levelCoordinate k F x L).property
  simpa using h

/-- Actual normalized derivative, with its ambient kernel and restriction to every k(x)-level. -/
theorem exists_functionFieldDerivation_with_level_kernels
    (htr : Algebra.trdeg k F = 1) (x : F) (hx : x ∉ pthPowers F p) :
    ∃ d : Derivation k F F, d x = 1 ∧ (∀ y : F, d y = 0 ↔ ∃ z : F, z ^ p = y) ∧
      ∀ (L : IntermediateField (IntermediateField.adjoin k {x}) F) (y : L),
        d (y : F) ∈ L ∧ (d (y : F) = 0 ↔ ∃ z : L, z ^ p = y) := by
  refine ⟨functionFieldDerivation k F p htr x hx,
    functionFieldDerivation_apply k F p htr x hx,
    functionFieldDerivation_eq_zero_iff k F p htr x hx, ?_⟩
  intro L y
  exact ⟨functionFieldDerivation_mem_level k F p htr x hx L y,
    functionFieldDerivation_eq_zero_iff_actual_level_pthPower k F p htr x hx L y⟩

end FunctionField

end HereditaryAtomicity.CharP

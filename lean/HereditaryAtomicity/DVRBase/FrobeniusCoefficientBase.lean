import HereditaryAtomicity.DVRBase.CoefficientDivision
import HereditaryAtomicity.ConductorBranches
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Frobenius images of coefficient DVRs

The coefficient ring is the literal image under iterated Frobenius in the
original ambient field. Its uniformizer is the corresponding power of the
original uniformizer. Rescaling the supplied valuation by the reciprocal
power restores normalization and retains the original valuation ring.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped NNReal

variable {K : Type*} [Field K]

/-- The literal image of an embedded coefficient ring under iterated Frobenius. -/
def frobeniusCoefficientRing (O : Subring K) (p e : ℕ) [Fact p.Prime] [CharP K p] :
    Subring K :=
  O.map (iterateFrobenius K p e)

/-- Frobenius is an isomorphism onto its literal image, without a perfection
assumption on the ambient field. -/
def frobeniusCoefficientEquiv (O : Subring K) (p e : ℕ) [Fact p.Prime] [CharP K p] :
    O ≃+* frobeniusCoefficientRing O p e :=
  O.equivMapOfInjective (iterateFrobenius K p e) (iterateFrobenius K p e).injective

@[simp] theorem frobeniusCoefficientEquiv_coe
    (O : Subring K) (p e : ℕ) [Fact p.Prime] [CharP K p] (x : O) :
    (frobeniusCoefficientEquiv O p e x : K) = (x : K) ^ (p ^ e) := rfl

theorem mem_frobeniusCoefficientRing_iff
    (O : Subring K) (p e : ℕ) [Fact p.Prime] [CharP K p] (x : K) :
    x ∈ frobeniusCoefficientRing O p e ↔ ∃ y : O, (y : K) ^ (p ^ e) = x := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨⟨y, hy⟩, hxy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, y.property, rfl⟩

theorem frobeniusCoefficientRing_le
    (O : Subring K) (p e : ℕ) [Fact p.Prime] [CharP K p] :
    frobeniusCoefficientRing O p e ≤ O := by
  rintro x ⟨y, hy, rfl⟩
  exact O.pow_mem hy _

instance frobeniusCoefficientRing_dvr
    (O : Subring K) [IsDiscreteValuationRing O]
    (p e : ℕ) [Fact p.Prime] [CharP K p] :
    IsDiscreteValuationRing (frobeniusCoefficientRing O p e) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (frobeniusCoefficientEquiv O p e)

/-- The power of the original uniformizer, as an element of the image DVR. -/
def frobeniusCoefficientUniformizer
    (O : Subring K) (p e : ℕ) [Fact p.Prime] [CharP K p] (π : O) :
    frobeniusCoefficientRing O p e :=
  frobeniusCoefficientEquiv O p e π

@[simp] theorem frobeniusCoefficientUniformizer_coe
    (O : Subring K) (p e : ℕ) [Fact p.Prime] [CharP K p] (π : O) :
    (frobeniusCoefficientUniformizer O p e π : K) = (π : K) ^ (p ^ e) := rfl

theorem frobeniusCoefficientUniformizer_irreducible
    (O : Subring K) (p e : ℕ) [Fact p.Prime] [CharP K p]
    (π : O) (hπ : Irreducible π) :
    Irreducible (frobeniusCoefficientUniformizer O p e π) :=
  (MulEquiv.irreducible_iff (f := (frobeniusCoefficientEquiv O p e).toMulEquiv)).mpr hπ

/-- A coefficient unit is carried to its actual Frobenius power in the image. -/
def frobeniusCoefficientUnit
    (O : Subring K) (p e : ℕ) [Fact p.Prime] [CharP K p] (u : Oˣ) :
    (frobeniusCoefficientRing O p e)ˣ :=
  Units.map (frobeniusCoefficientEquiv O p e).toMonoidHom u

@[simp] theorem frobeniusCoefficientUnit_coe
    (O : Subring K) (p e : ℕ) [Fact p.Prime] [CharP K p] (u : Oˣ) :
    ((frobeniusCoefficientUnit O p e u : frobeniusCoefficientRing O p e) : K) =
      ((u : O) : K) ^ (p ^ e) := rfl

/-- Algebraicity over the original coefficient ring descends to its Frobenius
image: the original ring is integral over that image, by the power equation. -/
theorem frobeniusCoefficientRing_isAlgebraic
    (O : Subring K) [Algebra.IsAlgebraic O K]
    (p e : ℕ) [Fact p.Prime] [CharP K p] :
    Algebra.IsAlgebraic (frobeniusCoefficientRing O p e) K := by
  let B := frobeniusCoefficientRing O p e
  let : Algebra B O := (Subring.inclusion (frobeniusCoefficientRing_le O p e)).toAlgebra
  let : IsScalarTower B O K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos _
  let : Algebra.IsIntegral B O := ⟨fun x => by
    apply IsIntegral.of_pow hq
    have he : algebraMap B O (frobeniusCoefficientEquiv O p e x) = x ^ (p ^ e) :=
      Subtype.ext rfl
    rw [← he]
    exact isIntegral_algebraMap⟩
  exact Algebra.IsIntegral.trans_isAlgebraic B O K

/-- Rescale by the reciprocal Frobenius exponent. -/
def frobeniusCoefficientValuation
    (p e : ℕ) [Fact p.Prime] (w : Valuation K ℝ≥0) : Valuation K ℝ≥0 :=
  scaleRealValuation w ((p ^ e : ℕ) : ℝ)⁻¹
    (inv_pos.mpr (by exact_mod_cast pow_pos (Fact.out : p.Prime).pos e))

theorem frobeniusCoefficientValuation_order
    (p e : ℕ) [Fact p.Prime] (w : Valuation K ℝ≥0) (x : K) :
    realValuationOrder (frobeniusCoefficientValuation p e w) x =
      realValuationOrder w x / (p ^ e : ℕ) := by
  rw [frobeniusCoefficientValuation, realValuationOrder_scale, div_eq_mul_inv, mul_comm]

/-- Raising an actual field element and rescaling its valuation preserve its
true additive order exactly. -/
theorem frobeniusCoefficientValuation_order_pow
    (p e : ℕ) [Fact p.Prime] (w : Valuation K ℝ≥0) (x : K) :
    realValuationOrder (frobeniusCoefficientValuation p e w) (x ^ (p ^ e)) =
      realValuationOrder w x := by
  rw [frobeniusCoefficientValuation_order, realValuationOrder_pow]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast pow_ne_zero e (Fact.out : p.Prime).ne_zero)

theorem frobeniusCoefficientValuation_le_one_iff
    (p e : ℕ) [Fact p.Prime] (w : Valuation K ℝ≥0) (x : K) :
    frobeniusCoefficientValuation p e w x ≤ 1 ↔ w x ≤ 1 :=
  scaleRealValuation_le_one_iff _ _ _ _

theorem frobeniusCoefficientValuation_order_pos_iff
    (p e : ℕ) [Fact p.Prime] (w : Valuation K ℝ≥0) (x : K) :
    0 < realValuationOrder (frobeniusCoefficientValuation p e w) x ↔
      0 < realValuationOrder w x := by
  rw [frobeniusCoefficientValuation_order]
  exact div_pos_iff_of_pos_right (by exact_mod_cast pow_pos (Fact.out : p.Prime).pos e)

theorem frobeniusCoefficientValuation_bounded
    (O : Subring K) (p e : ℕ) [Fact p.Prime] [CharP K p]
    (w : Valuation K ℝ≥0) (hO : ∀ x : O, w (x : K) ≤ 1) :
    ∀ x : frobeniusCoefficientRing O p e,
      frobeniusCoefficientValuation p e w (x : K) ≤ 1 := by
  intro x
  exact (frobeniusCoefficientValuation_le_one_iff p e w x).mpr
    (hO ⟨x, frobeniusCoefficientRing_le O p e x.property⟩)

theorem frobeniusCoefficientValuation_normalized
    (O : Subring K) (p e : ℕ) [Fact p.Prime] [CharP K p]
    (w : Valuation K ℝ≥0) (π : O) (hnorm : realValuationOrder w (π : K) = 1) :
    realValuationOrder (frobeniusCoefficientValuation p e w)
      (frobeniusCoefficientUniformizer O p e π : K) = 1 := by
  rw [frobeniusCoefficientUniformizer_coe, frobeniusCoefficientValuation_order,
    realValuationOrder_pow, hnorm, mul_one]
  exact div_self (by exact_mod_cast pow_ne_zero e (Fact.out : p.Prime).ne_zero)

end HereditaryAtomicity.DVRBase

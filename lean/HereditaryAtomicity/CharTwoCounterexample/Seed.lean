import HereditaryAtomicity.ThirdParty.RiemannRoch.FunctionField.Divisor
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The seed of the characteristic-two curve tower

The first affine ring is the polynomial ring over the two-element field. Its endpoint
has seven simple geometric zeros and a pole of order seven at the rational infinity.
The polynomial calculations also describe the seed after extending the constant field.
-/

noncomputable section

open Polynomial
open scoped Polynomial

namespace HereditaryAtomicity.CharTwoCounterexample.Seed

/-- The first arithmetic affine ring. -/
abbrev Ring := (ZMod 2)[X]

/-- The initial endpoint, written over any constant ring so it can be used after base change. -/
def endpoint (k : Type*) [CommRing k] : k[X] := X ^ 7 + 1

/-- The polynomial obtained from the actual seed by extending constants. -/
@[simp] theorem map_endpoint (k : Type*) [CommRing k] (φ : ZMod 2 →+* k) :
    (endpoint (ZMod 2) : Ring).map φ = endpoint k := by
  simp [endpoint]

variable (k : Type*) [Field k]

@[simp] theorem natDegree_endpoint : (endpoint k).natDegree = 7 := by
  simpa only [endpoint, map_one] using
    (natDegree_X_pow_add_C (R := k) (n := 7) (r := 1))

theorem endpoint_ne_zero : endpoint k ≠ 0 := by
  intro h
  have hdeg := natDegree_endpoint k
  simp [h] at hdeg

/-- Seven is prime to the characteristic, so the endpoint remains separable after
any extension of the constants. -/
theorem separable_endpoint [CharP k 2] : (endpoint k).Separable := by
  simpa only [endpoint, map_one, CharTwo.sub_eq_add] using
    (separable_X_pow_sub_C' 2 7 (1 : k) (by decide) one_ne_zero)

theorem squarefree_endpoint [CharP k 2] : Squarefree (endpoint k) :=
  (separable_endpoint k).squarefree

/-- The affine zero fibre over any characteristic-two field is reduced. -/
theorem reduced_endpoint_fiber [CharP k 2] :
    IsReduced (k[X] ⧸ Ideal.span {endpoint k}) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp
    (isRadical_iff_span_singleton.mp (squarefree_endpoint k).isRadical)

/-- Over algebraically closed constants the seven roots are pairwise distinct. -/
theorem geometric_roots [CharP k 2] [IsAlgClosed k] :
    (endpoint k).roots.Nodup ∧ (endpoint k).roots.card = 7 :=
  ⟨nodup_roots (separable_endpoint k),
    (IsAlgClosed.splits (endpoint k)).natDegree_eq_card_roots.symm.trans (natDegree_endpoint k)⟩

local instance : DecidableEq (RatFunc k) := Classical.decEq _

/-- Pole size on the seed is computed by the actual infinity valuation, normalized by
the pole of the coordinate. -/
theorem poleSize_eq_natDegree (p : k[X]) (hp : p ≠ 0) :
    WithZero.log (RatFunc.inftyValuation k (algebraMap k[X] (RatFunc k) p)) =
      (p.natDegree : ℤ) := by
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial k hp, WithZero.log_exp]

theorem poleSize_coordinate :
    WithZero.log (RatFunc.inftyValuation k RatFunc.X) = 1 := by
  simp

theorem poleSize_endpoint :
    WithZero.log (RatFunc.inftyValuation k (algebraMap k[X] (RatFunc k) (endpoint k))) = 7 := by
  simp [poleSize_eq_natDegree k _ (endpoint_ne_zero k)]

/-- A place of the rational function field at which an affine polynomial has a pole
is the place at infinity. The equality identifies the valuation rings themselves. -/
theorem unique_polynomial_pole {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation (RatFunc k) Γ) [v.IsTrivialOn k] (p : k[X])
    (hp : 1 < v (algebraMap k[X] (RatFunc k) p)) :
    v.valuationSubring = FunctionField.Chart.inftyValuationSubring k := by
  apply (Valuation.isEquiv_iff_valuationSubring v (RatFunc.inftyValuation k)).mp
  apply RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X
  apply lt_of_not_ge
  exact fun hx => hp.not_ge (Polynomial.valuation_le_one_of_valuation_X_le_one k hx p)

/-- Weighted closed-point zeros count the same size as the pole, also over nonclosed
constant fields. Prime-ideal factors occur with their multiplicities. -/
theorem affineZeroDegree_eq_poleSize (p : k[X]) (hp : p ≠ 0) :
    (((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {p})).map
      (fun P : Ideal k[X] => Module.finrank k (k[X] ⧸ P))).sum : ℤ) =
      WithZero.log (RatFunc.inftyValuation k (algebraMap k[X] (RatFunc k) p)) := by
  rw [FunctionField.Chart.polynomial_factorDegree_span k p hp, poleSize_eq_natDegree k p hp]

/-- The place at infinity is rational over the chosen constants. -/
theorem infinity_residue_degree :
    Module.finrank k (IsLocalRing.ResidueField (FunctionField.Chart.inftyValuationSubring k)) = 1 :=
  FunctionField.Chart.inftyValuationSubring.finrank_residueField k

end HereditaryAtomicity.CharTwoCounterexample.Seed

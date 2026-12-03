import HereditaryAtomicity.AffinePerfection.CurveEnvelope
import HereditaryAtomicity.AffinePerfection.PlaceFiber
import HereditaryAtomicity.CharP.FunctionFieldCoordinate
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.Algebra.Field.ZMod

/-!
# Finite character for degree-one subrings of perfected function fields

For a nonunit of a degree-one subring, the curve construction gives an ordinary
one-variable field containing Frobenius powers of every source element.
We apply the finite-place argument for function-field perfections in this field.
-/

open scoped IntermediateField
open HereditaryAtomicity.CharP.FunctionField
namespace HereditaryAtomicity.AffinePerfection
noncomputable section

/-- Restrict the embedding to the relative field perfection of the finite
curve field and count the possible centers above the coordinate. -/
private theorem finite_support_of_curve_envelope (p : ℕ) [Fact p.Prime] (k E Ω : Type*) [Field k] [Field E] [Field Ω]
    [CharP k p] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] [Algebra k E] [Algebra E Ω]
    {D : Type*} [CommRing D] (j : D →+* Ω) (hj : Function.Injective j)
    (a : D) (n : ℕ) (t : E) (ht : algebraMap E Ω t = j a ^ p ^ n)
    (htr : Transcendental k t)
    (hfin : FiniteDimensional k⟮t⟯ (algebraicClosure k⟮t⟯ E))
    (hpow : ∀ x : D, ∃ m : ℕ, ∃ y : algebraicClosure k⟮t⟯ E,
      algebraMap E Ω (y : E) = j x ^ p ^ m) : Set.Finite {M : MaximalSpectrum D | a ∈ M.asIdeal} := by
  let B := k⟮t⟯
  let L := algebraicClosure B E
  -- Use the coordinate t to identify the rational base of the valuation fiber.
  let e := RatFunc.algEquivOfTranscendental t htr
  let : Algebra (RatFunc k) L := ((algebraMap B L).comp e.toRingHom).toAlgebra
  let : FiniteDimensional (RatFunc k) L :=
    ((Module.finBasis B L).mapCoeffs e.symm.toRingEquiv (by
      intro c x
      change algebraMap B L (e (e.symm c)) * x = algebraMap B L c * x
      rw [e.apply_symm_apply])).finiteDimensional_of_finite
  let : Algebra L Ω := ((algebraMap E Ω).comp L.val.toRingHom).toAlgebra
  let : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  let : CharP L p := (algebraMap L E).charP (algebraMap L E).injective p
  let P := perfectClosure L Ω
  let : Algebra (RatFunc k) P := ((algebraMap L P).comp (algebraMap (RatFunc k) L)).toAlgebra
  let : IsScalarTower (RatFunc k) L P := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k P := ((algebraMap (RatFunc k) P).comp (algebraMap k (RatFunc k))).toAlgebra
  let : IsScalarTower k (RatFunc k) P := IsScalarTower.of_algebraMap_eq' rfl
  let d : D →+* P := j.codRestrict P.toSubring fun x => by
    apply (mem_perfectClosure_iff_pow_mem p).2
    obtain ⟨m, y, hy⟩ := hpow x
    exact ⟨m, y, hy⟩
  have hd : Function.Injective d := fun x y h => hj (congrArg Subtype.val h)
  have hX : algebraMap (RatFunc k) P RatFunc.X = d a ^ p ^ n := by
    apply Subtype.ext
    change algebraMap E Ω ((e RatFunc.X : B) : E) = j a ^ p ^ n
    simpa only [e, RatFunc.algEquivOfTranscendental_X] using ht
  exact finite_maximal_support_of_coordinate_pow (ZMod p) k L d hd a (p ^ n)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hX

variable (p : ℕ) [Fact p.Prime]

local instance supportPrimeAlgebra (R : Type*) [CommRing R] [CharP R p] :
    Algebra (ZMod p) R := ZMod.algebra R p

local instance supportFractionChar (R : Type*) [CommRing R] [IsDomain R] [CharP R p] :
    CharP (FractionRing R) p := IsFractionRing.charP_of_isFractionRing R p

/-- An embedded degree-one domain has finite character when all its elements
have Frobenius powers in a finitely generated field over algebraic finite-field
constants. The domain need not contain the constant field. -/
theorem finite_maximal_support_of_trdeg_one_in_perfection
    (k E Ω : Type*) [Field k] [Field E] [Field Ω] [CharP k p]
    [Algebra.IsAlgebraic (ZMod p) k] [Algebra k E] [Algebra.EssFiniteType k E] [Algebra E Ω]
    {D : Type*} [CommRing D] [IsDomain D] [CharP D p]
    (j : D →+* Ω) (hj : Function.Injective j)
    (hpow : ∀ x : D, ∃ m : ℕ, ∃ y : E, algebraMap E Ω y = j x ^ p ^ m)
    (htr : Algebra.trdeg (ZMod p) (FractionRing D) = 1)
    (a : D) (ha : a ≠ 0) : Set.Finite {M : MaximalSpectrum D | a ∈ M.asIdeal} := by
  by_cases hu : IsUnit a
  · apply Set.finite_empty.subset
    intro M hM
    exact (M.isMaximal.ne_top (M.asIdeal.eq_top_of_isUnit_mem hM hu)).elim
  obtain ⟨n, t, ht, htrans, hfin, hD⟩ := exists_curveEnvelope p k E Ω j hj hpow htr a ha hu
  exact finite_support_of_curve_envelope p k E Ω j hj a n t ht htrans hfin hD

end
end HereditaryAtomicity.AffinePerfection

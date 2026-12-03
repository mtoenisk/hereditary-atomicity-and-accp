import HereditaryAtomicity.PrimeCounterexample.NonnormalEmbeddedReturn
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalReturnRatios

/-! # Products and disjoint marked zeros of the actual endpoint chain -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

open Polynomial CharTwoCounterexample StageUnion Factorization
open scoped Polynomial
attribute [local instance] ChronologicalRound.finite

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω] [CharP Ω p]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    {S : ℕ → PhysicalStage p C Ω} (H : ∀ i,PhysicalHistory (S i) i)
    (steps : ∀ i,ChronologicalRound i (S i) (S (i+1)) (H i) (H (i+1)))
local notation "A" => completeOrders S H steps
local notation "D" => ring A
local notation "e" => unionEndpoint H steps
local notation "y" => unionRatio H steps

theorem union_product (i : ℕ) : e (i+1)*y i=e i := by
  apply Subtype.ext
  change endpoint H (i+1)*ratio H steps i=endpoint H i
  rw [← new_endpoint H steps i]
  exact (steps i).protectedChoice.product.trans (PhysicalStage.liftRaw_val _ _)

theorem union_seed : (e 0:Ω)=algebraMap (ZMod p)[X] Ω X := by
  change (S 0).value ((H 0).e (Fin.last 0))=_
  rw [show Fin.last 0=0 from rfl,(H 0).seed]
  exact (IsScalarTower.toAlgHom (ZMod p)[X] (S 0).fields.arithmetic Ω).commutes X

theorem union_integral (a : D) : IsIntegral (ZMod p)[X] (a:Ω) := by
  let : Algebra.IsIntegral (ZMod p)[X] D := StageUnion.integral A (completeOrders_integral S H steps)
  exact (Algebra.IsIntegral.isIntegral a).map (D).val

/-- The seed is a genuine variable, so divisibility by each later endpoint
forces every one of those endpoints to be nonzero. -/
theorem unionEndpoint_ne_zero (n : ℕ) : e n≠0 := by
  have hi : Function.Injective (algebraMap (ZMod p)[X] Ω) := by
    rw [IsScalarTower.algebraMap_eq (ZMod p)[X] (RatFunc (ZMod p)) Ω]
    exact (algebraMap (RatFunc (ZMod p)) Ω).injective.comp (IsFractionRing.injective _ _)
  have d : ∀ i, e i ∣ e 0 := by
    intro i
    induction i with
    | zero => exact dvd_rfl
    | succ i ih => exact Dvd.dvd.trans ⟨y i,(union_product H steps i).symm⟩ ih
  intro h
  have h₀ := d n
  rw [h,zero_dvd_iff] at h₀
  exact ((map_ne_zero_iff _ hi).mpr Polynomial.X_ne_zero)
    ((union_seed H steps).symm.trans (congrArg Subtype.val h₀))

theorem unionRatio_not_isUnit [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    (initial : (S 0).ArithmeticBoundary) (n : ℕ) : ¬IsUnit (y n) :=
  fun h => (ratio_nonzero_positive H steps initial n).2.ne'
    ((interleavedUnionLength A (completeOrders_integral S H steps)).map_unit _ h)

theorem ratio_and_endpoint_distinct (Q : MaximalSpectrum D) (i : ℕ) (hy : y i∈Q.asIdeal) :
    e (i+1)∉Q.asIdeal := by
  let s := steps i
  let m := Q.asIdeal
  let : m.IsMaximal := Q.isMaximal
  let f := Ideal.Quotient.mk m
  let : Field (D ⧸ m) := Ideal.Quotient.field m
  let mem : s.ordinary.order≤D := s.path.extension.raw.trans (le_iSup A (i+1))
  let q := s.protectedChoice.codRestrict (D).toSubring
    (fun a => mem (s.ordinaryInclusion.raw (s.before.rawEquiv a).property))
    (mem (s.ordinary.rawEquiv s.x).property) (mem (s.ordinary.rawEquiv s.y).property)
  have eq : (⟨s.ordinary.value s.x,mem (s.ordinary.rawEquiv s.x).property⟩ : D)=e (i+1) :=
    Subtype.ext (new_endpoint H steps i)
  let reduced := q.map f
  intro hx
  have x0 : f (⟨s.ordinary.value s.x,mem (s.ordinary.rawEquiv s.x).property⟩ : D)=0 := by
    rw [eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have y0 : f (⟨s.ordinary.value s.y,mem (s.ordinary.rawEquiv s.y).property⟩ : D)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hy
  let h := (f.comp ((algebraMap s.before.raw Ω).codRestrict (D).toSubring
    (fun a => mem (s.ordinaryInclusion.raw (s.before.rawEquiv a).property))))
  apply ordinary_endpoint_ne_zero_at_ratio_zero reduced.choice.m_pos
    (lt_of_le_of_lt (Nat.zero_le _) reduced.choice.degree_lt) (reduced.lower.map h) _ _ y0 x0
  · rw [coeff_map,reduced.constant,map_one]
    exact one_ne_zero
  · simpa only [Polynomial.eval_map] using reduced.relation

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

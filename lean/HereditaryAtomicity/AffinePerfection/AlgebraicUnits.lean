import HereditaryAtomicity.AffinePerfection.SourcePowers
import HereditaryAtomicity.SemilocalBasics
import HereditaryAtomicity.Transcendence
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement

/-!
# Algebraic units and hereditary ACCP in positive characteristic

The nonintegral-unit obstruction forces the fraction field of an HA domain
with such a unit to be algebraic over a singly generated field. Above
transcendence degree one, all units are therefore integral over the integers.
In positive characteristic their finite orders make every subring inclusion
reflect units, allowing ACCP of the domain to pass to all its subrings.
-/

namespace HereditaryAtomicity.AffinePerfection

variable {D : Type*} [CommRing D] [IsDomain D]

/-- If the fraction field has transcendence degree greater than one, the units
of a hereditarily atomic domain are integral over the integers. -/
theorem isIntegral_int_unit_of_trdeg_gt_one
    (k : Type*) [Field k] [Algebra k (FractionRing D)]
    (htr : 1 < Algebra.trdeg k (FractionRing D))
    (hHA : Factorization.IsHereditarilyAtomic D) (u : Dˣ) : IsIntegral ℤ (u : D) := by
  by_contra hu
  let S : Set (FractionRing D) := {algebraMap D (FractionRing D) (u : D)}
  let L := IntermediateField.adjoin k S
  have : Algebra.IsAlgebraic L (FractionRing D) :=
    isAlgebraic_fractionField_of_images (R := D) L.toSubfield (FractionRing D) fun x =>
      isAlgebraic_over_subfield_of_nonintegral_unit hHA (algebraMap D (FractionRing D))
        (IsFractionRing.injective D _) u hu L.toSubfield
        (IntermediateField.subset_adjoin k S (Set.mem_singleton _)) x
  exact htr.not_ge (by simpa [S] using trdeg_le_card_of_algebraic_adjoin k S)

variable (p : ℕ) [Fact p.Prime] [CharP D p]

local instance unitFractionChar : CharP (FractionRing D) p :=
  IsFractionRing.charP_of_isFractionRing D p

local instance unitPrimeAlgebra (R : Type*) [CommRing R] [CharP R p] :
    Algebra (ZMod p) R := ZMod.algebra R p

/-- The units are algebraic over the prime field. -/
theorem isAlgebraic_unit_of_trdeg_gt_one
    (htr : 1 < Algebra.trdeg (ZMod p) (FractionRing D))
    (hHA : Factorization.IsHereditarilyAtomic D) (u : Dˣ) :
    IsAlgebraic (ZMod p) (u : D) := by
  exact ((isIntegral_int_unit_of_trdeg_gt_one (ZMod p) htr hHA u).tower_top
    (A := ZMod p)).isAlgebraic

/-- Every ambient unit has finite multiplicative order under the higher-degree
hypothesis. -/
theorem isOfFinOrder_unit_of_trdeg_gt_one
    (htr : 1 < Algebra.trdeg (ZMod p) (FractionRing D))
    (hHA : Factorization.IsHereditarilyAtomic D) (u : Dˣ) : IsOfFinOrder (u : D) := by
  let A := Algebra.adjoin (ZMod p) ({(u : D)} : Set D)
  have hint := (isAlgebraic_unit_of_trdeg_gt_one p htr hHA u).isIntegral
  have : Module.Finite (ZMod p) A := Algebra.finite_adjoin_simple_of_isIntegral hint
  have : Finite A := Module.finite_of_finite (ZMod p)
  let v : A := ⟨(u : D), Algebra.self_mem_adjoin_singleton _ _⟩
  have hv : v ≠ 0 := fun h => u.ne_zero (congrArg Subtype.val h)
  have huA : IsUnit v := ((isIntegral_algHom_iff A.val Subtype.val_injective (x := v)).mp hint).isUnit hv
  exact (Subtype.val_injective.isOfFinOrder_iff (f := A.val.toMonoidHom) (x := v)).mpr
    huA.isOfFinOrder

/-- Every unital subring of the HA domain reflects the units of the domain. -/
theorem subring_isUnit_iff_of_trdeg_gt_one
    (htr : 1 < Algebra.trdeg (ZMod p) (FractionRing D))
    (hHA : Factorization.IsHereditarilyAtomic D) (S : Subring D) (x : S) :
    IsUnit (x : D) ↔ IsUnit x := by
  refine ⟨?_, fun h => h.map S.subtype⟩
  rintro ⟨u, hu⟩
  have h : IsOfFinOrder (x : D) := hu ▸ isOfFinOrder_unit_of_trdeg_gt_one p htr hHA u
  exact ((S.subtype_injective.isOfFinOrder_iff (f := S.subtype.toMonoidHom)).mp h).isUnit

/-- In prime characteristic and absolute degree greater than one, ACCP of an
HA domain implies hereditary ACCP. -/
theorem hereditarilyACCP_of_wfDvdMonoid_of_trdeg_gt_one
    (htr : 1 < Algebra.trdeg (ZMod p) (FractionRing D))
    (hHA : Factorization.IsHereditarilyAtomic D) (hw : WfDvdMonoid D) :
    Factorization.IsHereditarilyACCP D := by
  intro S
  by_contra hs
  obtain ⟨x, a, hx, ha, hxa⟩ := Factorization.not_wfDvdMonoid_iff_exists_nonunit_chain.mp hs
  apply (Factorization.not_wfDvdMonoid_iff_exists_nonunit_chain.mpr ?_) hw
  exact ⟨fun n => (x n : D), fun n => (a n : D), fun n h => hx n (Subtype.ext h),
    fun n h => ha n ((subring_isUnit_iff_of_trdeg_gt_one p htr hHA S (a n)).mp h),
    fun n => congrArg Subtype.val (hxa n)⟩

end HereditaryAtomicity.AffinePerfection

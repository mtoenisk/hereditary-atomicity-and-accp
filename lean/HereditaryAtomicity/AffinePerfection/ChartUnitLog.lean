import HereditaryAtomicity.CharP.CofinalDerivation
import HereditaryAtomicity.AffinePerfection.FiniteRankImage
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Logarithmic derivatives of localized units in one Frobenius coordinate -/

noncomputable section
namespace HereditaryAtomicity.AffinePerfection

open HereditaryAtomicity.CharP HereditaryAtomicity.CharP.Cofinal

variable {R K : Type*} [CommRing R] [Field K]

/-- The units of a ring whose images belong to the specified subfield. -/
def unitsInSubfield (j : R →+* K) (E : Subfield K) : Subgroup Rˣ where
  carrier := {u | j (u : R) ∈ E}
  one_mem' := by simp
  mul_mem' := by
    intro u v hu hv
    change j ((u : R) * (v : R)) ∈ E
    rw [map_mul]
    exact E.mul_mem hu hv
  inv_mem' := by
    intro u hu
    change j (↑(u⁻¹) : R) ∈ E
    rw [map_units_inv]
    exact E.inv_mem hu

/-- View a unit in the specified subfield as a unit of that field. -/
def unitInSubfield (j : R →+* K) (E : Subfield K) : unitsInSubfield j E →* Eˣ where
  toFun u := Units.mk0 ⟨j (u.val : R), u.property⟩
    (fun h => (u.val.isUnit.map j).ne_zero (congrArg Subtype.val h))
  map_one' := by ext; exact map_one j
  map_mul' u v := by ext; exact map_mul j (u.val : R) (v.val : R)

/-- Logarithmic differentiation is additive on the multiplicative group of units. -/
def derivationUnitLog {k L : Type*} [Field k] [Field L] [Algebra k L]
    (δ : Derivation k L L) : Additive Lˣ →+ L where
  toFun u := δ (u.toMul : L) / (u.toMul : L)
  map_zero' := by change δ 1 / 1 = 0; simp
  map_add' u v := by
    change δ ((u.toMul : L) * (v.toMul : L)) / ((u.toMul : L) * (v.toMul : L)) = _
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

variable (p : ℕ) [Fact p.Prime] [CharP K p] (d : K) (hd : d ∉ pthPowers K p)

/-- The Euler logarithmic derivative of a localized unit which is in K^p(d),
taken in the ambient field. -/
def chartUnitLog (j : R →+* K) :
    Additive (unitsInSubfield j (coordinateField K p d).toSubfield) →+ K :=
  let E := coordinateField K p d
  (E.val.toRingHom.toAddMonoidHom.comp (derivationUnitLog (eulerDerivation K p d hd))).comp
    (unitInSubfield j E.toSubfield).toAdditive

theorem chartUnitLog_apply (j : R →+* K)
    (u : unitsInSubfield j (coordinateField K p d).toSubfield) :
    chartUnitLog p d hd j (.ofMul u) =
      ((eulerDerivation K p d hd ⟨j (u.val : R), u.property⟩ : coordinateField K p d) : K)
        / j (u.val : R) := rfl

/-- Zero logarithmic derivative detects ambient p-th powers on these units. -/
theorem chartUnitLog_eq_zero (j : R →+* K)
    (u : unitsInSubfield j (coordinateField K p d).toSubfield) :
    chartUnitLog p d hd j (.ofMul u) = 0 ↔ j (u.val : R) ∈ pthPowers K p := by
  rw [chartUnitLog_apply, div_eq_zero_iff]
  have hnu := (u.val.isUnit.map j).ne_zero
  rw [or_iff_left hnu]
  let v : coordinateField K p d := ⟨j (u.val : R), u.property⟩
  change ((eulerDerivation K p d hd v : coordinateField K p d) : K) = 0 ↔ _
  exact (map_eq_zero (coordinateField K p d).val).trans
    (eulerDerivation_eq_zero_iff K p d hd v)

/-- On the localized units in K^p(d), logarithmic derivatives take only
finitely many values if units have finitely many rational coordinates whose
common kernel consists of ambient p-th powers. -/
theorem finite_range_chartUnitLog_of_coordinates (j : R →+* K)
    {U : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    (C : Additive Rˣ →+ U)
    (hker : ∀ u : Rˣ, C (.ofMul u) = 0 → j (u : R) ∈ pthPowers K p) :
    (Set.range (chartUnitLog p d hd j)).Finite := by
  let := ZMod.algebra K p
  let H := unitsInSubfield j (coordinateField K p d).toSubfield
  apply finite_range_of_rational_coordinates p (C.comp H.subtype.toAdditive)
  intro u hu
  exact (chartUnitLog_eq_zero p d hd j u.toMul).mpr (hker u.toMul.val hu)

/-- A represented unit gives the actual logarithmic derivative in that
finite set, with its scalar and its value in the ambient field unchanged. -/
theorem eulerLog_mem_range (j : R →+* K) (u : coordinateField K p d)
    (v : Rˣ) (hv : j (v : R) = (u : K)) :
    ((eulerDerivation K p d hd u : coordinateField K p d) : K) / (u : K) ∈
      Set.range (chartUnitLog p d hd j) := by
  let z : unitsInSubfield j (coordinateField K p d).toSubfield := ⟨v, by
    change j (v : R) ∈ coordinateField K p d
    rw [hv]
    exact u.property⟩
  refine ⟨.ofMul z, ?_⟩
  rw [chartUnitLog_apply]
  have hz : (⟨j (z.val : R), z.property⟩ : coordinateField K p d) = u := Subtype.ext hv
  rw [hz, show j (z.val : R) = (u : K) from hv]

end HereditaryAtomicity.AffinePerfection

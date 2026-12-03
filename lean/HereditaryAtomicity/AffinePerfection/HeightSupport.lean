import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Orders at height-one points of a Noetherian affine domain

At a height-one point the colength order in the one-dimensional local ring
is additive on nonzero elements. On a normal domain it is the usual normalized
DVR order. Each nonzero ordinary element has finite affine support.
-/

open scoped nonZeroDivisors

noncomputable section

namespace HereditaryAtomicity.AffinePerfection

/-- Codimension-one points of an affine scheme. -/
abbrev HeightOnePoint (A : Type*) [CommRing A] := {q : PrimeSpectrum A // q.asIdeal.height = 1}

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]

omit [IsDomain A] [IsNoetherianRing A] in
private theorem krullDimLE_at_heightOne (q : HeightOnePoint A) :
    Ring.KrullDimLE 1 (Localization.AtPrime q.1.asIdeal) := by
  rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q.1.asIdeal, q.property]
  simp

private def atPrimeNonZero (q : HeightOnePoint A) : A⁰ →* (Localization.AtPrime q.1.asIdeal)⁰ :=
  let f := algebraMap A (Localization.AtPrime q.1.asIdeal)
  (f.toMonoidHom.comp A⁰.subtype).codRestrict _ fun a =>
    map_mem_nonZeroDivisors f
      (IsLocalization.injective _ q.1.asIdeal.primeCompl_le_nonZeroDivisors) a.property

/-- The ordinary order of vanishing at a height-one prime. Multiplication
in the target represents addition of the orders. -/
def heightOneOrd (q : HeightOnePoint A) : A⁰ →* Multiplicative ℕ :=
  let := krullDimLE_at_heightOne q
  Ring.ordMonoidHom.comp (atPrimeNonZero q)

theorem heightOneOrd_eq_one_of_notMem (q : HeightOnePoint A) (a : A⁰)
    (h : (a : A) ∉ q.1.asIdeal) : heightOneOrd q a = 1 := by
  let R := Localization.AtPrime q.1.asIdeal
  let := krullDimLE_at_heightOne q
  have hu : IsUnit (algebraMap A R (a : A)) := (IsLocalization.AtPrime.isUnit_to_map_iff R _ _).2 h
  change Multiplicative.ofAdd (Ring.ord R (algebraMap A R (a : A))).toNat = 1
  simp [Ring.ord_of_isUnit hu]

/-- An ordinary order vanishes precisely off the zero locus of its element. -/
theorem heightOneOrd_eq_one_iff (q : HeightOnePoint A) (a : A⁰) :
    heightOneOrd q a = 1 ↔ (a : A) ∉ q.1.asIdeal := by
  refine ⟨?_, heightOneOrd_eq_one_of_notMem q a⟩
  intro h
  let R := Localization.AtPrime q.1.asIdeal
  let := krullDimLE_at_heightOne q
  apply (IsLocalization.AtPrime.isUnit_to_map_iff R _ _).1
  apply Ideal.span_singleton_eq_top.mp
  apply Submodule.Quotient.subsingleton_iff.mp
  apply (Module.length_eq_zero_iff (R := R)).mp
  change Ring.ord R ((atPrimeNonZero q a : R)) = 0
  rw [← Ring.ordMonoidHom_eq_ord (atPrimeNonZero q a)]
  change ((heightOneOrd q a).toAdd : ℕ∞) = 0
  simp [h]

/-- Only the finitely many minimal primes of the nonzero principal ideal
can contribute to the ordinary affine divisor. -/
theorem finite_support_heightOneOrd (a : A⁰) :
    {q : HeightOnePoint A | heightOneOrd q a ≠ 1}.Finite := by
  apply Set.Finite.of_injOn (f := fun q : HeightOnePoint A => q.1.asIdeal)
    (t := (Ideal.span {a.val}).minimalPrimes)
  · intro q hq
    have ha : a.val ∈ q.1.asIdeal := not_not.mp (fun h => hq (heightOneOrd_eq_one_of_notMem q a h))
    let : q.1.asIdeal.FiniteHeight := ⟨Or.inr (by simp [q.property])⟩
    apply Ideal.mem_minimalPrimes_of_height_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))
    simpa only [q.property] using Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors a.property
  · intro q _ r _ he
    exact Subtype.ext (PrimeSpectrum.ext he)
  · exact Ideal.finite_minimalPrimes_of_isNoetherianRing A _

/-- The signed ordinary order on the nonzero rational functions. -/
def heightOneFractionOrd (q : HeightOnePoint A) : (FractionRing A)ˣ →* Multiplicative ℤ :=
  let := krullDimLE_at_heightOne q
  WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map (Ring.ordFrac (Localization.AtPrime q.1.asIdeal)).toMonoidHom)

/-- Signed orders extend the nonnegative affine orders. -/
theorem heightOneFractionOrd_of_algebraMap (q : HeightOnePoint A) (a : A⁰) :
    heightOneFractionOrd q (Units.mk0 (algebraMap A (FractionRing A) a)
      (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective A _) a.property)) =
        Multiplicative.ofAdd ((heightOneOrd q a).toAdd : ℤ) := by
  let R := Localization.AtPrime q.1.asIdeal
  let := krullDimLE_at_heightOne q
  apply WithZero.coe_inj.mp
  rw [heightOneFractionOrd, MonoidHom.comp_apply]
  simp only [MulEquiv.coe_toMonoidHom]
  rw [WithZero.coe_unitsWithZeroEquiv_eq_units_val]
  change Ring.ordFrac R (algebraMap A (FractionRing A) a) = _
  rw [IsScalarTower.algebraMap_apply A R (FractionRing A) a]
  change Ring.ordFrac R (algebraMap R (FractionRing A) (atPrimeNonZero q a : R)) = _
  rw [Ring.ordFrac_eq_ord R (nonZeroDivisors.ne_zero (atPrimeNonZero q a).property)]
  exact (Ring.ordMonoidWithZeroHom_eq_ordMonoidHom (atPrimeNonZero q a)).symm

/-- Each ordinary rational function has only finitely many nonzero signed
affine orders, even when the affine model has arbitrary dimension. -/
theorem finite_support_heightOneFractionOrd (f : (FractionRing A)ˣ) :
    {q : HeightOnePoint A | heightOneFractionOrd q f ≠ 1}.Finite := by
  obtain ⟨x, y, hy, h⟩ := IsFractionRing.div_surjective A (f : FractionRing A)
  have hx : x ≠ 0 := fun hzero => f.ne_zero (by simpa [hzero] using h.symm)
  let a : A⁰ := ⟨x, mem_nonZeroDivisors_of_ne_zero hx⟩
  let b : A⁰ := ⟨y, hy⟩
  let unit (c : A⁰) : (FractionRing A)ˣ := Units.mk0 (algebraMap A (FractionRing A) c)
    (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective A _) c.property)
  have hf : f = unit a / unit b := Units.ext h.symm
  apply ((finite_support_heightOneOrd a).union (finite_support_heightOneOrd b)).subset
  intro q hq
  by_contra hc
  have ha : heightOneOrd q a = 1 := not_not.mp (fun ha => hc (Or.inl ha))
  have hb : heightOneOrd q b = 1 := not_not.mp (fun hb => hc (Or.inr hb))
  apply hq
  rw [hf, map_div, heightOneFractionOrd_of_algebraMap, heightOneFractionOrd_of_algebraMap, ha, hb]
  simp

end HereditaryAtomicity.AffinePerfection

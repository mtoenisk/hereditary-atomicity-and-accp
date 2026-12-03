import HereditaryAtomicity.PrimeCounterexample.BalancedWildLeading
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-! # Pure inseparability of the degree-`p` boundary residue extension -/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open Polynomial IsDedekindDomain

/-- A wild residue root of degree `p` generates the entire extension when its
degree is `p`. In characteristic `p` the extension is then purely inseparable. -/
theorem isPurelyInseparable_of_full_prime_root {k l : Type*} [Field k] [Field l] [Algebra k l]
    {p : ℕ} [hp : Fact p.Prime] [CharP k p] (hdeg : Module.finrank k l = p)
    {c : k} {t : l} (hc : ∀ a : k, a ^ p ≠ c) (ht : t ^ p = algebraMap k l c) :
    IntermediateField.adjoin k {t} = ⊤ ∧ IsPurelyInseparable k l := by
  let : FiniteDimensional k l := Module.finite_of_finrank_pos (hdeg ▸ hp.out.pos)
  have hmin := (minpoly_and_dvd_finrank_of_prime_root hp.out hc ht).1
  have hgen : IntermediateField.adjoin k {t} = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_le le_top
    rw [IntermediateField.finrank_top', IntermediateField.adjoin.finrank (IsIntegral.of_finite k t),
      hmin, natDegree_X_pow_sub_C, hdeg]
  refine ⟨hgen, isPurelyInseparable_iff_perfectClosure_eq_top.mpr (top_unique ?_)⟩
  rw [← hgen, IntermediateField.adjoin_le_iff]
  apply Set.singleton_subset_iff.mpr
  exact (mem_perfectClosure_iff_pow_mem p).mpr ⟨1, c, by simpa only [pow_one] using ht.symm⟩

/-- The canonical boundary residue of an old fraction is compatible with the
map of residue fields induced by a prime lying over it. -/
private theorem boundaryResidue_map {A B K E : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B]
    [Field K] [Field E] [Algebra K E] [Algebra A K] [IsFractionRing A K] [Algebra A E]
    [IsScalarTower A K E] [Algebra B E] [IsFractionRing B E] [IsScalarTower A B E]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
    {x : K} (hx : v.valuation K x ≤ 1) (hmap : w.valuation E (algebraMap K E x) ≤ 1) :
    boundaryResidue w hmap =
      Ideal.ResidueField.map v.asIdeal w.asIdeal (algebraMap A B) (w.asIdeal.over_def v.asIdeal)
        (boundaryResidue v hx) := by
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hx 1
  have ha' : v.valuation K (algebraMap A K a - x) < 1 := ha
  rw [boundaryResidue_eq v hx ha', Ideal.ResidueField.map_algebraMap]
  apply boundaryResidue_eq
  rw [← IsScalarTower.algebraMap_apply A B E, IsScalarTower.algebraMap_apply A K E,
    ← map_sub, ← v.valuation_liesOver E w]
  exact pow_lt_one₀ zero_le ha' (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot)

/-- At a branch of residue degree `p`, a normalized coordinate whose `p`th
power agrees to positive order with an old non-Frobenius unit generates a
purely inseparable residue extension. The stated algebra structure uses the
canonical map between the two named residue fields. -/
theorem isPurelyInseparable_residue_of_valuation_close {A B K E : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Field K] [Field E] [Algebra K E]
    [Algebra A K] [IsFractionRing A K] [Algebra A E] [IsScalarTower A K E]
    [Algebra B E] [IsFractionRing B E] [IsScalarTower A B E]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
    {p : ℕ} [hp : Fact p.Prime] [CharP A p] (hdeg : w.asIdeal.inertiaDeg A = p)
    {x : K} (hx : v.valuation K x = 1)
    (hres : ∀ r : v.asIdeal.ResidueField, r ^ p ≠ boundaryResidue v hx.le)
    {y : E} (hclose : w.valuation E (y ^ p - algebraMap K E x) < 1) :
    letI := (Ideal.ResidueField.map v.asIdeal w.asIdeal (algebraMap A B)
      (w.asIdeal.over_def v.asIdeal)).toAlgebra
    ∃ hy : w.valuation E y ≤ 1, IntermediateField.adjoin v.asIdeal.ResidueField {boundaryResidue w hy} = ⊤ ∧
      IsPurelyInseparable v.asIdeal.ResidueField w.asIdeal.ResidueField := by
  let ρ := Ideal.ResidueField.map v.asIdeal w.asIdeal (algebraMap A B) (w.asIdeal.over_def v.asIdeal)
  let := ρ.toAlgebra
  let := ((algebraMap B w.asIdeal.ResidueField).comp (algebraMap A B)).toAlgebra
  let : IsScalarTower A B w.asIdeal.ResidueField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower A v.asIdeal.ResidueField w.asIdeal.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun a => (Ideal.ResidueField.map_algebraMap _ _ _ _ a).symm
  let : CharP v.asIdeal.ResidueField p :=
    CharP.of_ringHom_of_ne_zero (algebraMap A v.asIdeal.ResidueField) p hp.out.ne_zero
  rw [Ideal.inertiaDeg_eq_of_isFractionRing v.asIdeal w.asIdeal v.asIdeal.ResidueField
    w.asIdeal.ResidueField] at hdeg
  have hx' : w.valuation E (algebraMap K E x) = 1 := by rw [← v.valuation_liesOver E w x, hx, one_pow]
  have hyp : w.valuation E (y^p) = 1 := ((w.valuation E).map_eq_of_sub_lt (hclose.trans_eq hx'.symm)).trans hx'
  have hy : w.valuation E y ≤ 1 := (pow_le_one_iff_of_nonneg zero_le hp.out.ne_zero).mp
    (by rw [← map_pow]; exact hyp.le)
  refine ⟨hy, isPurelyInseparable_of_full_prime_root hdeg hres ?_⟩
  exact ((boundaryResidue_pow w hy p hyp.le).symm.trans
    (boundaryResidue_congr_of_close w hyp.le hx'.le hclose)).trans (boundaryResidue_map v w hx.le hx'.le)

end HereditaryAtomicity.PrimeCounterexample.BalancedCover

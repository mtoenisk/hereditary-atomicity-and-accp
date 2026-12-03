import HereditaryAtomicity.PrimeCounterexample.StepanovUnequal
import HereditaryAtomicity.PrimeCounterexample.StepanovPointBound
import HereditaryAtomicity.PrimeCounterexample.StepanovRationalPlace

/-! # Uniform rational point bounds on affine slices

A divisor-defect bound gives an explicit upper bound on the rational points
of a normal punctured affine curve at every finite field size. For slices
without rational points the upper bound is immediate. -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedSlicePointBound
open FunctionField FunctionField.Chart StepanovPlaces BombieriStepanov StepanovAffinePoints
open scoped Polynomial RatFunc

variable (k K : Type*) [Field k] [Fintype k] [Field K] [Algebra k K]
    [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
local instance sliceRatFuncDecEq : DecidableEq k⟮X⟯ := Classical.decEq _

theorem weighted_place_bound (p e s g : ℕ) [Fact p.Prime] [CharP K p]
    (hD : ∀ D : DivisorA k K, defect k K D ≤ g)
    (hcard : Fintype.card k = p^e*s) (hrs : p^e ≤ s) (hr : g^2+3*g+1 < p^e)
    (P₀ : PlaceA k K) (h₀ : placeDegree k K P₀ = 1)
    (S : Finset (PlaceA k K)) (hdeg : ∀ P ∈ S, placeDegree k K P = 1) :
    ∑ P ∈ S, placeDegree k K P ≤ p^e*s + 2*g*s + p^e := by
  classical
  have hRR (o : ℕ) : Fintype.card k ^ (o + 1 - g) ≤ Nat.card (poleSpace (placeOrder k K) P₀ o) := by
    rw [poleSpace_eq_RRspace, ← Nat.card_eq_fintype_card]
    let D := Finsupp.single P₀ (o : ℤ)
    have h := hD D
    have h' : deg k K D = o := by simp [D, deg_single, h₀]
    change deg k K D + 1 - (ell k K D : ℤ) ≤ g at h
    rw [h'] at h
    change Nat.card k ^ (o+1-g) ≤ Nat.card (RRspace k K D)
    rw [Module.natCard_eq_pow_finrank (K := k) (V := RRspace k K D)]
    apply Nat.pow_le_pow_right Nat.card_pos
    change o + 1 - g ≤ ell k K D
    omega
  have hb := sum_deg_add_one_le_unequal p e s hrs (hasDegreeFormula k K) h₀ h₀
    (isResidueRational k K P₀ h₀) g hRR hr id (fun _ _ h => h)
    (S.erase P₀) (Finset.notMem_erase _ _) (by
      intro P hP n y hy
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hP
      rw [← hcard]
      simpa only [pow_one, id_eq, WithTop.coe_one] using one_le_placeOrder_sub_pow k K P 1
        (by simp [hdeg P hmem]) (hy.2 P hne))
  apply le_trans _ hb
  by_cases hm : P₀ ∈ S
  · rw [← Finset.add_sum_erase S (placeDegree k K) hm, h₀, Nat.add_comm]
  · rw [Finset.erase_eq_of_notMem hm]
    omega

/-- Count the rational points on the full normalized affine chart. -/
theorem normalized_point_bound (p e s g : ℕ) [Fact p.Prime] [CharP K p]
    (hD : ∀ D : DivisorA k K, defect k K D ≤ g)
    (hcard : Fintype.card k = p^e*s) (hrs : p^e ≤ s) (hr : g^2+3*g+1 < p^e) :
    Nat.card (ringOfIntegers k K →ₐ[k] k) ≤ p^e*s + 2*g*s + p^e := by
  classical
  let B := ringOfIntegers k K
  let : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  let : Finite (B →ₐ[k] k) := finite_algHom_of_finite_target k B k
  let : Fintype (B →ₐ[k] k) := Fintype.ofFinite _
  cases isEmpty_or_nonempty (B →ₐ[k] k) with
  | inl h => exact (Nat.card_of_isEmpty (α := B →ₐ[k] k)) ▸ Nat.zero_le _
  | inr h =>
    obtain ⟨P₀, -, h₀⟩ := exists_degree_one_place_of_eval k K h.some
    let T : Finset (B →ₐ[k] k) := Finset.univ
    have hb := weighted_place_bound k K p e s g hD hcard hrs hr (.inl P₀) h₀
      (T.image (finitePlace k K)) (by
        intro P hP
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hP
        have hd := degree_finitePlace_dvd k K f
        rw [Module.finrank_self] at hd
        exact Nat.dvd_one.mp hd)
    simpa only [Nat.card_eq_fintype_card, T, Finset.card_univ] using (affine_card_le_places k K T).trans hb

/-- A normal chart finite over the punctured affine line embeds its points
into those on the full normalization. The defect constant can thus be fixed
across all the slices of a single affine family. -/
theorem punctured_point_bound (p e s g : ℕ) [Fact p.Prime] [CharP K p]
    (hD : ∀ D : DivisorA k K, defect k K D ≤ g)
    (hcard : Fintype.card k = p^e*s) (hrs : p^e ≤ s) (hr : g^2+3*g+1 < p^e)
    (A T : Type*) [CommRing A] [IsIntegrallyClosed A] [Algebra k A]
    [Algebra k[X] A] [IsScalarTower k k[X] A] [Algebra A K]
    [IsScalarTower k[X] A K] [IsFractionRing A K] [CommRing T]
    [Algebra k[X] T] [Algebra T A] [IsScalarTower k[X] T A]
    (t : k[X]) [IsLocalization.Away t T] [Algebra.IsIntegral T A] :
    Nat.card (A →ₐ[k] k) ≤ p^e*s + 2*g*s + p^e := by
  let B := ringOfIntegers k K
  let : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  let : Finite (B →ₐ[k] k) := finite_algHom_of_finite_target k B k
  let ι : B →ₐ[k] A := finiteChartMap k K A
  have hinj : Function.Injective (fun f : A →ₐ[k] k => f.comp ι) := fun f j he =>
    AlgHom.coe_ringHom_injective ((StepanovPuncturedChart.point_restriction_injective
      (Rₜ := T) (t := t) (A := A) (K := K) k) (congrArg AlgHom.toRingHom he))
  exact (Nat.card_le_card_of_injective _ hinj).trans (normalized_point_bound k K p e s g hD hcard hrs hr)

end HereditaryAtomicity.PrimeCounterexample.MixedSlicePointBound

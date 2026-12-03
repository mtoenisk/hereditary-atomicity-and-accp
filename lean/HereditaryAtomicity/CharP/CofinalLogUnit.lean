import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Basic

/-!
# A unit logarithmic summand on an actual source neighborhood

For COFINAL, a finite sum equal to one in a maximal stalk has a unit summand.
Writing a local unit as a fraction shows that the same ambient element is a
unit at every maximal stalk in one source basic open neighborhood. These facts
need no characteristic, dimension, or pair-product hypothesis.
-/

noncomputable section
namespace HereditaryAtomicity.CharP.Cofinal

variable (R K : Type*) [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The actual maximal localization inside the given fraction field. -/
abbrev maximalStalk (Q : MaximalSpectrum R) : Subalgebra R K :=
  Localization.subalgebra.ofField K Q.asIdeal.primeCompl
    Q.asIdeal.primeCompl_le_nonZeroDivisors

/-- A finite sum equal to one in an actual maximal stalk has a unit summand.
The pair-product conditions of the original argument are not needed here. -/
theorem exists_unit_of_sum_eq_one_maximalStalk
    (Q : MaximalSpectrum R) {ι : Type*} (s : Finset ι)
    (z : ι → maximalStalk R K Q) (hsum : ∑ i ∈ s, z i = 1) :
    ∃ i ∈ s, IsUnit (z i) := by
  let : IsLocalRing (maximalStalk R K Q) :=
    IsLocalization.AtPrime.isLocalRing _ Q.asIdeal
  exact IsLocalRing.exists_of_isUnit_sum (hsum ▸ isUnit_one)

/-- A unit of an actual maximal stalk remains the same ambient unit at every
maximal stalk avoiding one source element. Its inverse belongs there too. -/
theorem exists_unit_neighborhood_maximalStalk
    (Q : MaximalSpectrum R) (z : maximalStalk R K Q) (hz : IsUnit z) :
    ∃ s : R, s ∉ Q.asIdeal ∧
      ∀ M : MaximalSpectrum R, s ∉ M.asIdeal →
        ∃ w : maximalStalk R K M, (w : K) = (z : K) ∧ IsUnit w ∧
          (z : K)⁻¹ ∈ maximalStalk R K M := by
  obtain ⟨a, b, hb, he⟩ := z.property
  have hb0 : algebraMap R K b ≠ 0 := by
    apply (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
    exact fun h => hb (h ▸ Q.asIdeal.zero_mem)
  have hmul : z * algebraMap R (maximalStalk R K Q) b =
      algebraMap R (maximalStalk R K Q) a := by
    apply Subtype.ext
    change (z : K) * algebraMap R K b = algebraMap R K a
    rw [he, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
  have ha : a ∉ Q.asIdeal :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (maximalStalk R K Q) Q.asIdeal a).mp
      (hmul ▸ hz.mul ((IsLocalization.AtPrime.isUnit_to_map_iff
        (maximalStalk R K Q) Q.asIdeal b).mpr hb))
  refine ⟨a * b, fun h => ?_, ?_⟩
  · exact ((inferInstance : Q.asIdeal.IsPrime).mem_or_mem h).elim ha hb
  · intro M hs
    have haM : a ∉ M.asIdeal := fun h => hs (M.asIdeal.mul_mem_right b h)
    have hbM : b ∉ M.asIdeal := fun h => hs (M.asIdeal.mul_mem_left a h)
    let w : maximalStalk R K M := ⟨(z : K), a, b, hbM, he⟩
    have hw : w * algebraMap R (maximalStalk R K M) b =
        algebraMap R (maximalStalk R K M) a := by
      apply Subtype.ext
      change (z : K) * algebraMap R K b = algebraMap R K a
      rw [he, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
    have hua := (IsLocalization.AtPrime.isUnit_to_map_iff
      (maximalStalk R K M) M.asIdeal a).mpr haM
    rw [← hw] at hua
    refine ⟨w, rfl, isUnit_of_mul_isUnit_left hua, b, a, haM, ?_⟩
    rw [he, mul_inv_rev, inv_inv]

/-- Ambient-field form: a finite family with actual stalk memberships and
sum one has a chosen summand that is a unit throughout one source neighborhood. -/
theorem exists_log_unit_neighborhood
    (Q : MaximalSpectrum R) {ι : Type*} (s : Finset ι) (z : ι → K)
    (hz : ∀ i ∈ s, z i ∈ maximalStalk R K Q) (hsum : ∑ i ∈ s, z i = 1) :
    ∃ i ∈ s, ∃ a : R, a ∉ Q.asIdeal ∧
      ∀ M : MaximalSpectrum R, a ∉ M.asIdeal →
        ∃ w : maximalStalk R K M, (w : K) = z i ∧ IsUnit w ∧
          (z i)⁻¹ ∈ maximalStalk R K M := by
  classical
  let z' : ι → maximalStalk R K Q := fun i =>
    if hi : i ∈ s then ⟨z i, hz i hi⟩ else 0
  have hz' (i : ι) (hi : i ∈ s) : (z' i : K) = z i := by simp [z', hi]
  have hs' : ∑ i ∈ s, z' i = 1 := by
    apply Subtype.ext
    change (maximalStalk R K Q).val (∑ i ∈ s, z' i) = 1
    rw [map_sum, ← hsum]
    exact Finset.sum_congr rfl (fun i hi => hz' i hi)
  obtain ⟨i, hi, hui⟩ := exists_unit_of_sum_eq_one_maximalStalk R K Q s z' hs'
  obtain ⟨a, ha, hunit⟩ := exists_unit_neighborhood_maximalStalk R K Q (z' i) hui
  refine ⟨i, hi, a, ha, ?_⟩
  simpa only [hz' i hi] using hunit

end HereditaryAtomicity.CharP.Cofinal

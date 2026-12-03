import HereditaryAtomicity.PrueferBezout
import HereditaryAtomicity.CharP.CofinalLogUnit

/-!
# Local divisibility return in the cofinal construction

A fraction that is a unit at each source maximal localization over F can be
cancelled from a source divisibility by F^e. Divisibility at the remaining
maximal localizations is automatic because F is a unit there. The conclusion
is divisibility in the original domain, not merely its fraction field.
-/

noncomputable section
namespace HereditaryAtomicity.CharP.Cofinal

variable (R : Type*) [CommRing R] [IsDomain R]

/-- Actual local unit multipliers on the support of F allow divisibility
by F^e to return to the original ring. -/
theorem pow_dvd_of_local_unit_multiplier
    (a F d : R) (e : ℕ) (hdiv : F ^ e ∣ d)
    (hlocal : ∀ (Q : Ideal R) [Q.IsMaximal], F ∈ Q →
      ∃ u : (Localization.AtPrime Q)ˣ,
        algebraMap R (Localization.AtPrime Q) d =
          (u : Localization.AtPrime Q) * algebraMap R (Localization.AtPrime Q) a) :
    F ^ e ∣ a := by
  apply dvd_of_dvd_at_all_maximal_localizations
  intro Q hQ
  by_cases hF : F ∈ Q
  · obtain ⟨u, hu⟩ := hlocal Q hF
    obtain ⟨b, hb⟩ := hdiv
    refine ⟨(u⁻¹ : (Localization.AtPrime Q)ˣ) * algebraMap R (Localization.AtPrime Q) b, ?_⟩
    calc
      algebraMap R (Localization.AtPrime Q) a =
          (u⁻¹ : (Localization.AtPrime Q)ˣ) * algebraMap R (Localization.AtPrime Q) d := by
        rw [hu, ← mul_assoc]
        simp
      _ = algebraMap R (Localization.AtPrime Q) (F ^ e) *
          ((u⁻¹ : (Localization.AtPrime Q)ˣ) * algebraMap R (Localization.AtPrime Q) b) := by
        rw [hb, map_mul]
        ac_rfl
  · have hu : IsUnit (algebraMap R (Localization.AtPrime Q) F) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q F).mpr hF
    rw [map_pow]
    exact (hu.pow e).dvd

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- Multiplication by an actual fraction that is a unit at every stalk over F
preserves divisibility by F^e in the original domain. -/
theorem pow_dvd_of_maximalStalk_unit_multiplier
    (a F d : R) (e : ℕ) (z : K)
    (hd : algebraMap R K d = z * algebraMap R K a) (hdiv : F ^ e ∣ d)
    (hzunit : ∀ Q : MaximalSpectrum R, F ∈ Q.asIdeal →
      ∃ zQ : maximalStalk R K Q, (zQ : K) = z ∧ IsUnit zQ) : F ^ e ∣ a := by
  apply pow_dvd_of_local_unit_multiplier R a F d e hdiv
  intro Q hQ hF
  let P : MaximalSpectrum R := ⟨Q, hQ⟩
  obtain ⟨zP, hzP, hu⟩ := hzunit P hF
  let E : maximalStalk R K P ≃ₐ[R] Localization.AtPrime Q :=
    IsLocalization.algEquiv Q.primeCompl (maximalStalk R K P) (Localization.AtPrime Q)
  have he : algebraMap R (maximalStalk R K P) d =
      zP * algebraMap R (maximalStalk R K P) a := by
    apply Subtype.ext
    change algebraMap R K d = (zP : K) * algebraMap R K a
    rw [hzP]
    exact hd
  obtain ⟨u, hu⟩ := hu.map E.toRingHom
  refine ⟨u, ?_⟩
  have he' := congrArg E he
  rw [map_mul, E.commutes, E.commutes] at he'
  change (u : Localization.AtPrime Q) = E zP at hu
  rw [hu]
  exact he'

/-- A multiple of an element in a source maximal ideal cannot be a unit in
that same actual field-valued maximal stalk. -/
theorem not_isUnit_maximalStalk_of_eq_mul
    (Q : MaximalSpectrum R) (y c : R) (hy : y ∈ Q.asIdeal)
    (zQ : maximalStalk R K Q)
    (hz : (zQ : K) = algebraMap R K y * algebraMap R K c) : ¬ IsUnit zQ := by
  intro hu
  have he : zQ = algebraMap R (maximalStalk R K Q) y *
      algebraMap R (maximalStalk R K Q) c := by
    apply Subtype.ext
    exact hz
  rw [he] at hu
  have hyunit := isUnit_of_mul_isUnit_left hu
  exact ((IsLocalization.AtPrime.isUnit_to_map_iff (maximalStalk R K Q) Q.asIdeal y).mp hyunit) hy

/-- The same contradiction expressed as membership in the literal source
principal R-submodule of the fraction field. -/
theorem not_isUnit_maximalStalk_of_mem_source_span
    (Q : MaximalSpectrum R) (y : R) (hy : y ∈ Q.asIdeal)
    (zQ : maximalStalk R K Q)
    (hz : (zQ : K) ∈ Submodule.span R {algebraMap R K y}) : ¬ IsUnit zQ := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
  apply not_isUnit_maximalStalk_of_eq_mul R K Q y c hy zQ
  simpa only [Algebra.smul_def, mul_comm] using hc.symm

end HereditaryAtomicity.CharP.Cofinal

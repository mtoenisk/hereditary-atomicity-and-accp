import HereditaryAtomicity.CharP.CofinalConsequences

/-!
# Finite character for bounded Picard exponent

The finite-character theorem combines the imperfect-field COFINAL construction with the
perfect-field Frobenius-root construction. It requires neither UC nor any
condition on the fraction field or on residue fields.
-/
noncomputable section
namespace HereditaryAtomicity.CharP
variable {R : Type*} [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R]

/-- Finite character. Every nonzero element of a hereditarily atomic domain
of dimension at most one and positive characteristic belongs to only finitely
many maximal ideals if the actual Picard group has a positive common annihilator.
The fraction field may be perfect or imperfect, of arbitrary transcendence degree. -/
theorem finite_maximal_support_of_bounded_picard
    (p : ℕ) [Fact p.Prime] [CharP R p]
    (hHA : Factorization.IsHereditarilyAtomic R)
    (hbound : ∃ h : ℕ, 0 < h ∧ ∀ c : ClassGroup R, c ^ h = 1)
    (a : R) (ha : a ≠ 0) :
    Set.Finite {P : MaximalSpectrum R | a ∈ P.asIdeal} := by
  classical
  let : CharP (FractionRing R) p := IsFractionRing.charP_of_isFractionRing R p
  by_cases hperfect : PerfectRing (FractionRing R) p
  · let := hperfect
    exact finite_maximal_support_of_perfectFractionRing_of_bounded_picard p hHA hbound a ha
  · apply finite_maximal_support_of_imperfectFractionRing p ?_ hHA hbound a ha
    intro hsurj
    exact hperfect (PerfectRing.ofSurjective (FractionRing R) p hsurj)

/-- FINCHARALL expressed by the nonzero exponent of the actual ideal class
group rather than by a separately chosen positive annihilator. -/
theorem finite_maximal_support_of_classGroup_exponent_ne_zero
    (p : ℕ) [Fact p.Prime] [CharP R p]
    (hHA : Factorization.IsHereditarilyAtomic R)
    (hpic : Monoid.exponent (ClassGroup R) ≠ 0) (a : R) (ha : a ≠ 0) :
    Set.Finite {P : MaximalSpectrum R | a ∈ P.asIdeal} :=
  finite_maximal_support_of_bounded_picard p hHA (Monoid.exponent_ne_zero.mp hpic) a ha

/-- Infinite support of a nonzero element contradicts hereditary atomicity
under a positive Picard exponent bound, for either kind of fraction field. -/
theorem not_hereditarilyAtomic_of_infinite_support_of_bounded_picard
    (p : ℕ) [Fact p.Prime] [CharP R p]
    (hbound : ∃ h : ℕ, 0 < h ∧ ∀ c : ClassGroup R, c ^ h = 1)
    (a : R) (ha : a ≠ 0)
    (hinf : Set.Infinite {P : MaximalSpectrum R | a ∈ P.asIdeal}) :
    ¬ Factorization.IsHereditarilyAtomic R :=
  fun hHA => hinf (finite_maximal_support_of_bounded_picard p hHA hbound a ha)

end HereditaryAtomicity.CharP

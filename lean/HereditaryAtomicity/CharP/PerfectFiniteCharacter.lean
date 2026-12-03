import HereditaryAtomicity.CharP.FrobeniusRoot
import HereditaryAtomicity.NonisolatedFiber
import HereditaryAtomicity.DVRBase.ComponentClasses
import HereditaryAtomicity.DVRBase.ComponentArithmeticDimension
import HereditaryAtomicity.PicardPrimary
import HereditaryAtomicity.PicardRoots

/-!
# Finite maximal support from Frobenius roots

The perfect-fraction-field case of the finite-character criterion. The intermediate
interface keeps p-torsion-freeness explicit; the final arithmetic interface
obtains it from the actual Picard-root construction and bounded exponent.
All supports below are the actual maximal ideals of the original domain.
-/

noncomputable section
namespace HereditaryAtomicity
open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A bound on the actual ideal class group principalizes every comaximal
factor of a nonzero principal ideal, with the same exponent. -/
theorem comaximalFactor_power_isPrincipal_of_classGroup_bound
    (h : ℕ) (hbound : ∀ c : ClassGroup R, c ^ h = 1)
    {a : R} (ha : a ≠ 0) (I J : Ideal R)
    (hIJ : I * J = Ideal.span {a}) (hco : I ⊔ J = ⊤) :
    (I ^ h).IsPrincipal := by
  have hI := (show DVRBase.IsComaximalFactor a I from ⟨J, hIJ, hco⟩).isUnit ha
  obtain ⟨c, _, hc⟩ := DVRBase.exists_generator_pow_of_class_eq_one I hI h
    (hbound (DVRBase.invertibleIdealClass I hI))
  rw [hc]
  infer_instance

/-- The required PRIMARY consequence for the actual ideal class group:
perfect fraction-field roots and bounded Picard exponent eliminate p-torsion. -/
theorem classGroup_prime_torsion_free_of_perfectFractionRing
    (p : ℕ) [hp : Fact p.Prime] [PerfectRing (FractionRing R) p]
    [Ring.KrullDimLE 1 R] (hpic : Monoid.exponent (ClassGroup R) ≠ 0) :
    ∀ c : ClassGroup R, c ^ p = 1 → c = 1 :=
  eq_one_of_pow_eq_one_of_surjective_pow p hp.out
    (classGroup_pow_surjective_of_perfectFractionRing p hp.out.pos) hpic

namespace CharP

/-- The root-engine finite-character conclusion with p-torsion-freeness
explicit. No assumption of atomicity of a localization is used. -/
theorem finite_maximal_support_of_perfectFractionRing_of_p_torsion_free
    (p : ℕ) [Fact p.Prime] [CharP R p]
    [PerfectRing (FractionRing R) p] [Ring.KrullDimLE 1 R]
    (hHA : Factorization.IsHereditarilyAtomic R)
    (hClass : ∀ c : ClassGroup R, c ^ p = 1 → c = 1)
    (hbound : ∃ h : ℕ, 0 < h ∧ ∀ c : ClassGroup R, c ^ h = 1)
    (a : R) (ha : a ≠ 0) :
    Set.Finite {P : MaximalSpectrum R | a ∈ P.asIdeal} := by
  classical
  let : CharP (FractionRing R) p := IsFractionRing.charP_of_isFractionRing R p
  by_contra hinf
  obtain ⟨Q, hQ, haQ, hiso⟩ := DVRBase.exists_nonisolated_maximalIdeal a ha hinf
  let : Q.IsMaximal := hQ
  obtain ⟨h, hh, hbound⟩ := hbound
  exact FrobeniusRoot.not_hereditarilyAtomic_of_nonisolated Q hClass ha haQ hh
    (comaximalFactor_power_isPrincipal_of_classGroup_bound h hbound ha) hiso hHA

/-- UC-free finite character for a domain of dimension at most one with
perfect characteristic-p fraction field and finite Picard exponent.
The p-torsion-free condition and all component principalizations are derived. -/
theorem finite_maximal_support_of_perfectFractionRing
    (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing (FractionRing R) p]
    [Ring.KrullDimLE 1 R] (hHA : Factorization.IsHereditarilyAtomic R)
    (hpic : Monoid.exponent (ClassGroup R) ≠ 0) (a : R) (ha : a ≠ 0) :
    Set.Finite {P : MaximalSpectrum R | a ∈ P.asIdeal} :=
  finite_maximal_support_of_perfectFractionRing_of_p_torsion_free p hHA
    (classGroup_prime_torsion_free_of_perfectFractionRing p hpic)
    (Monoid.exponent_ne_zero.mp hpic) a ha

/-- The same finite-character theorem with a literal positive common Picard
annihilator as the hypothesis. -/
theorem finite_maximal_support_of_perfectFractionRing_of_bounded_picard
    (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing (FractionRing R) p]
    [Ring.KrullDimLE 1 R] (hHA : Factorization.IsHereditarilyAtomic R)
    (hbound : ∃ h : ℕ, 0 < h ∧ ∀ c : ClassGroup R, c ^ h = 1)
    (a : R) (ha : a ≠ 0) :
    Set.Finite {P : MaximalSpectrum R | a ∈ P.asIdeal} :=
  finite_maximal_support_of_perfectFractionRing p hHA
    (Monoid.exponent_ne_zero.mpr hbound) a ha

section PrimeField
variable (p : ℕ) [Fact p.Prime] [CharP R p]

local instance primeFieldSourceAlgebra : Algebra (ZMod p) R := ZMod.algebra R p
local instance primeFieldFractionChar : CharP (FractionRing R) p :=
  IsFractionRing.charP_of_isFractionRing R p
local instance primeFieldFractionAlgebra : Algebra (ZMod p) (FractionRing R) :=
  ZMod.algebra (FractionRing R) p
local instance primeFieldFractionSMul : SMul (ZMod p) (FractionRing R) :=
  (primeFieldFractionAlgebra p).toSMul
local instance sourceFractionSMul : SMul R (FractionRing R) :=
  (inferInstance : Algebra R (FractionRing R)).toSMul
local instance primeFieldFractionTower : IsScalarTower (ZMod p) R (FractionRing R) :=
  IsScalarTower.of_algebraMap_eq fun a => RingHom.congr_fun
    (Subsingleton.elim (algebraMap (ZMod p) (FractionRing R))
      ((algebraMap R (FractionRing R)).comp (algebraMap (ZMod p) R))) a

/-- Finite character over a perfect fraction field. Transcendence degree one supplies the
dimension bound through P0; no dimension hypothesis is left in this endpoint. -/
theorem finite_maximal_support_of_perfectFractionRing_of_trdeg_one
    [PerfectRing (FractionRing R) p]
    (htr : Algebra.trdeg (ZMod p) (FractionRing R) = 1)
    (hHA : Factorization.IsHereditarilyAtomic R)
    (hbound : ∃ h : ℕ, 0 < h ∧ ∀ c : ClassGroup R, c ^ h = 1)
    (a : R) (ha : a ≠ 0) :
    Set.Finite {P : MaximalSpectrum R | a ∈ P.asIdeal} := by
  by_cases hau : IsUnit a
  · have he : {P : MaximalSpectrum R | a ∈ P.asIdeal} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro P haP
      exact P.isMaximal.ne_top (P.asIdeal.eq_top_of_isUnit_mem haP hau)
    rw [he]
    exact Set.finite_empty
  · let : Ring.KrullDimLE 1 R :=
      (DVRBase.dimensionLE_one_of_trdeg_one_nonunit (ZMod p) R (FractionRing R)
        htr a ha hau).2
    exact finite_maximal_support_of_perfectFractionRing_of_bounded_picard p hHA hbound a ha

/-- The single no-target theorem: an infinite nonzero maximal support,
perfect transcendence-degree-one fraction field and bounded Picard exponent
exclude hereditary atomicity. This implication uses no UC construction. -/
theorem not_hereditarilyAtomic_of_perfectFractionRing_of_infinite_support
    [PerfectRing (FractionRing R) p]
    (htr : Algebra.trdeg (ZMod p) (FractionRing R) = 1)
    (hbound : ∃ h : ℕ, 0 < h ∧ ∀ c : ClassGroup R, c ^ h = 1)
    (a : R) (ha : a ≠ 0)
    (hinf : Set.Infinite {P : MaximalSpectrum R | a ∈ P.asIdeal}) :
    ¬ Factorization.IsHereditarilyAtomic R := by
  intro hHA
  exact hinf (finite_maximal_support_of_perfectFractionRing_of_trdeg_one p htr hHA hbound a ha)

end PrimeField
end CharP
end HereditaryAtomicity

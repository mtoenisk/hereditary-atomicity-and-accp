import HereditaryAtomicity.CharP.FiniteCharacter
import HereditaryAtomicity.CharP.FiniteSupportChain

/-!
# ACCP from finite character in transcendence degree one

The finite-character ACCP criterion follows from the actual source-chain obstruction. Combining
it with the finite-character theorem gives the bounded-Picard ACCP consequence for either
perfect or imperfect fraction fields. The dimension bound is derived from the
original transcendence-degree hypothesis. This ACCP step uses the checked UC
common-support construction; the finite-character theorem itself is UC-free.
-/
noncomputable section
namespace HereditaryAtomicity.CharP
variable {R : Type*} [CommRing R] [IsDomain R]
variable (p : ℕ) [Fact p.Prime] [CharP R p]

local instance accpSourceAlgebra : Algebra (ZMod p) R := ZMod.algebra R p
local instance accpFractionChar : CharP (FractionRing R) p :=
  IsFractionRing.charP_of_isFractionRing R p
local instance accpFractionAlgebra : Algebra (ZMod p) (FractionRing R) :=
  ZMod.algebra (FractionRing R) p
local instance accpFractionSMul : SMul (ZMod p) (FractionRing R) :=
  (accpFractionAlgebra p).toSMul
local instance accpSourceFractionSMul : SMul R (FractionRing R) :=
  (inferInstance : Algebra R (FractionRing R)).toSMul
local instance accpFractionTower : IsScalarTower (ZMod p) R (FractionRing R) :=
  IsScalarTower.of_algebraMap_eq fun a => RingHom.congr_fun
    (Subsingleton.elim (algebraMap (ZMod p) (FractionRing R))
      ((algebraMap R (FractionRing R)).comp (algebraMap (ZMod p) R))) a

/-- Finite character and hereditary atomicity imply ACCP
in prime characteristic and transcendence degree one. No Picard bound or
perfectness condition is needed for this implication. -/
theorem wfDvdMonoid_of_finite_character_of_trdeg_one
    (htr : Algebra.trdeg (ZMod p) (FractionRing R) = 1)
    (hHA : Factorization.IsHereditarilyAtomic R)
    (hfinite : ∀ a : R, a ≠ 0 →
      Set.Finite {M : MaximalSpectrum R | a ∈ M.asIdeal}) : WfDvdMonoid R := by
  by_contra hfail
  obtain ⟨x, t, hx, ht, hxt⟩ :=
    Factorization.not_wfDvdMonoid_iff_exists_nonunit_chain.mp hfail
  exact finite_support_chain_not_hereditarilyAtomic_of_trdeg_one p htr x t hx ht hxt
    (hfinite (x 0) (hx 0)) hHA

/-- FINCHARALL with the dimension bound supplied by transcendence degree one.
Both perfect and imperfect fraction fields are allowed. -/
theorem finite_maximal_support_of_bounded_picard_of_trdeg_one
    (htr : Algebra.trdeg (ZMod p) (FractionRing R) = 1)
    (hHA : Factorization.IsHereditarilyAtomic R)
    (hbound : ∃ h : ℕ, 0 < h ∧ ∀ c : ClassGroup R, c ^ h = 1)
    (a : R) (ha : a ≠ 0) :
    Set.Finite {M : MaximalSpectrum R | a ∈ M.asIdeal} := by
  by_cases hau : IsUnit a
  · have he : {M : MaximalSpectrum R | a ∈ M.asIdeal} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro M haM
      exact M.isMaximal.ne_top (M.asIdeal.eq_top_of_isUnit_mem haM hau)
    rw [he]
    exact Set.finite_empty
  · let : Ring.KrullDimLE 1 R :=
      (DVRBase.dimensionLE_one_of_trdeg_one_nonunit (ZMod p) R (FractionRing R)
        htr a ha hau).2
    exact finite_maximal_support_of_bounded_picard p hHA hbound a ha

/-- The transcendence-degree-one ACCP consequence of the finite-character theorem.
Finite character and the dimension bound are conclusions, and no condition on
perfectness, residue fields, stalk atomicity or stalk ACCP remains. -/
theorem wfDvdMonoid_of_bounded_picard_of_trdeg_one
    (htr : Algebra.trdeg (ZMod p) (FractionRing R) = 1)
    (hHA : Factorization.IsHereditarilyAtomic R)
    (hbound : ∃ h : ℕ, 0 < h ∧ ∀ c : ClassGroup R, c ^ h = 1) : WfDvdMonoid R :=
  wfDvdMonoid_of_finite_character_of_trdeg_one p htr hHA
    (finite_maximal_support_of_bounded_picard_of_trdeg_one p htr hHA hbound)

/-- The same ACCP conclusion with a nonzero actual class-group exponent. -/
theorem wfDvdMonoid_of_classGroup_exponent_ne_zero_of_trdeg_one
    (htr : Algebra.trdeg (ZMod p) (FractionRing R) = 1)
    (hHA : Factorization.IsHereditarilyAtomic R)
    (hpic : Monoid.exponent (ClassGroup R) ≠ 0) : WfDvdMonoid R :=
  wfDvdMonoid_of_bounded_picard_of_trdeg_one p htr hHA (Monoid.exponent_ne_zero.mp hpic)

end HereditaryAtomicity.CharP

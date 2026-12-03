import HereditaryAtomicity.IntegralDegreeResidue
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Equations in actual maximal-branch residue fields

The residue map from a ring to the residue field of any actual localization at
a maximal ideal is surjective. Bounded integral equations therefore descend to
the residue extension induced by a local source homomorphism.
-/

noncomputable section
namespace HereditaryAtomicity

/-- A maximal localization has the same residue field as its source maximal
ideal, so its actual residue map from the source ring is surjective. -/
theorem maximal_localization_residue_surjective
    (B V : Type*) [CommRing B] [CommRing V] [Algebra B V]
    (P : Ideal B) [P.IsMaximal] [IsLocalization P.primeCompl V] [IsLocalRing V] :
    Function.Surjective (algebraMap B (IsLocalRing.ResidueField V)) := by
  let e := IsLocalRing.ResidueField.mapAlgEquiv
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) V)
  intro x
  obtain ⟨b, hb⟩ := P.algebraMap_residueField_surjective (e.symm x)
  refine ⟨b, ?_⟩
  simpa only [AlgEquiv.commutes, AlgEquiv.apply_symm_apply] using congrArg e hb

/-- A bounded equation in the normalization descends to every actual maximal
branch residue extension. No finite-branch hypothesis is needed. -/
theorem integralDegreeLE_maximal_branch_residue
    (R B V : Type*) [CommRing R] [IsLocalRing R] [CommRing B] [CommRing V]
    [Algebra R B] [Algebra B V] [Algebra R V] [IsScalarTower R B V]
    [IsLocalRing V] [IsLocalHom (algebraMap R V)]
    (P : Ideal B) [P.IsMaximal] [IsLocalization P.primeCompl V]
    {d : ℕ} (h : IntegralDegreeLE R B d) :
    IntegralDegreeLE (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V) d := by
  exact integralDegreeLE_of_surjective_baseChange (R' := IsLocalRing.ResidueField R)
    (IsScalarTower.toAlgHom R B (IsLocalRing.ResidueField V))
    (maximal_localization_residue_surjective B V P) h

end HereditaryAtomicity

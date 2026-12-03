import HereditaryAtomicity.Seminormalization
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Actual subintegral extensions and their closure

Subintegrality means integrality, a bijection on prime spectra, and isomorphisms
on the actual residue fields. The closure is the supremum of all intermediate
subintegral algebras. Its local dimension-one realization is proved separately.
-/

noncomputable section
namespace HereditaryAtomicity

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- A subintegral map is integral and induces a bijection of spectra and
isomorphisms of the canonical residue fields. -/
structure IsSubintegral (f : R →+* S) : Prop where
  isIntegral : f.IsIntegral
  spectrum_bijective : Function.Bijective (PrimeSpectrum.comap f)
  residue_bijective : ∀ q : PrimeSpectrum S,
    Function.Bijective (Ideal.ResidueField.map (q.asIdeal.comap f) q.asIdeal f rfl)

/-- The subintegral closure in an ambient algebra. Local dimension-one
identification below proves this supremum is itself subintegral. -/
def seminormalization (R : Type u) [CommRing R] (B : Type v) [CommRing B] [Algebra R B] :
    Subalgebra R B :=
  sSup {C : Subalgebra R B | IsSubintegral (algebraMap R C)}

theorem le_seminormalization {B : Type v} [CommRing B] [Algebra R B]
    (C : Subalgebra R B) (hC : IsSubintegral (algebraMap R C)) :
    C ≤ seminormalization R B := le_sSup hC

section Local

variable [Algebra R S] [IsLocalRing R] [Nontrivial S]

/-- An integral spectral bijection above a local ring has a local source. -/
theorem IsSubintegral.isLocalRing (h : IsSubintegral (algebraMap R S)) : IsLocalRing S := by
  let : Algebra.IsIntegral R S := algebraMap_isIntegral_iff.mp h.isIntegral
  have hsub : Subsingleton (MaximalSpectrum S) := by
    constructor
    intro P Q
    apply MaximalSpectrum.ext
    have heq : (⟨P.asIdeal, P.isMaximal.isPrime⟩ : PrimeSpectrum S) =
        ⟨Q.asIdeal, Q.isMaximal.isPrime⟩ := by
      apply h.spectrum_bijective.injective
      apply PrimeSpectrum.ext
      exact (IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ h.isIntegral P.asIdeal)).trans
        (IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ h.isIntegral Q.asIdeal)).symm
    exact congrArg PrimeSpectrum.asIdeal heq
  let : Nonempty (MaximalSpectrum S) := by
    obtain ⟨P, hP, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal S) bot_ne_top
    exact ⟨⟨P, hP⟩⟩
  exact IsLocalRing.of_singleton_maximalSpectrum

omit [Nontrivial S] [IsLocalRing R] in
/-- Equality of residue fields is actual residue-surjectivity from the base. -/
theorem IsSubintegral.exists_residue_representative
    (h : IsSubintegral (algebraMap R S)) [IsLocalRing S] (x : S) :
    ∃ r : R, x - algebraMap R S r ∈ IsLocalRing.maximalIdeal S := by
  let q : PrimeSpectrum S := ⟨IsLocalRing.maximalIdeal S, inferInstance⟩
  let p := q.asIdeal.comap (algebraMap R S)
  let : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ h.isIntegral _
  obtain ⟨y, hy⟩ := (h.residue_bijective q).surjective (algebraMap S q.asIdeal.ResidueField x)
  obtain ⟨r, hr⟩ := p.algebraMap_residueField_surjective y
  refine ⟨r, ?_⟩
  apply (Ideal.algebraMap_residueField_eq_zero (I := q.asIdeal)).mp
  rw [map_sub]
  rw [← Ideal.ResidueField.map_algebraMap p q.asIdeal (algebraMap R S) rfl r, hr, hy]
  exact sub_self _

end Local

section UpperBound

variable (R) {B : Type v} [CommRing B] [Algebra R B]
    [IsLocalRing R] [Nontrivial B] [Algebra.IsIntegral R B]

/-- Every actual subintegral intermediate algebra lies in the Jacobson residue
pullback. This has no dimension or finite-branch hypothesis. -/
theorem subintegral_le_jacobsonExtension (C : Subalgebra R B)
    (hC : IsSubintegral (algebraMap R C)) : C ≤ jacobsonExtension R := by
  let : IsLocalRing C := hC.isLocalRing
  let : Algebra.IsIntegral C B := Algebra.IsIntegral.tower_top (R := R)
  intro x hx
  obtain ⟨r, hr⟩ := hC.exists_residue_representative (⟨x, hx⟩ : C)
  refine ⟨r, Ideal.mem_sInf.mpr ?_⟩
  rintro P ⟨_, hP⟩
  let : P.IsMaximal := hP
  have heq := IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap C B)
      (algebraMap_isIntegral_iff.mpr inferInstance) P)
  have hd : (⟨x, hx⟩ : C) - algebraMap R C r ∈ P.comap (algebraMap C B) := by
    rwa [heq]
  exact hd

theorem seminormalization_le_jacobsonExtension :
    seminormalization R B ≤ jacobsonExtension R :=
  sSup_le fun C hC => subintegral_le_jacobsonExtension R C hC

end UpperBound

section Birational

variable [Algebra R S] [IsDomain R] [IsDomain S]
    (K : Type*) [Field K] [Algebra R K] [Algebra S K]
    [IsScalarTower R S K] [IsFractionRing R K] [IsFractionRing S K]

include K in
/-- The generic residue field map of a birational extension is an isomorphism. -/
theorem generic_residue_bijective :
    Function.Bijective (Ideal.ResidueField.map
      ((⊥ : Ideal S).comap (algebraMap R S)) (⊥ : Ideal S) (algebraMap R S) rfl) := by
  have hinj : Function.Injective (algebraMap R S) := by
    intro x y hxy
    apply IsFractionRing.injective R K
    simpa only [IsScalarTower.algebraMap_apply R S K] using
      congrArg (algebraMap S K) hxy
  have hp : (⊥ : Ideal S).comap (algebraMap R S) = ⊥ :=
    Ideal.comap_bot_of_injective _ hinj
  have hfrac (p : Ideal R) [p.IsPrime] (hp : p = ⊥) : IsFractionRing R p.ResidueField := by
    subst p
    infer_instance
  let : IsFractionRing R ((⊥ : Ideal S).comap (algebraMap R S)).ResidueField := hfrac _ hp
  let e : K ≃ₐ[S] (⊥ : Ideal S).ResidueField :=
    IsLocalization.algEquiv (nonZeroDivisors S) K _
  let : IsFractionRing R (⊥ : Ideal S).ResidueField :=
    IsFractionRing.of_algEquiv (e.restrictScalars R)
  apply IsLocalization.bijective (nonZeroDivisors R)
  ext r
  exact Ideal.ResidueField.map_algebraMap _ _ _ rfl r

variable [IsLocalRing R] [IsLocalRing S] [Algebra.IsIntegral R S]
    [Ring.KrullDimLE 1 R]

include K in
theorem isSubintegral_of_local_birational_residues
    (hres : ∀ x : S, ∃ r : R, x - algebraMap R S r ∈ IsLocalRing.maximalIdeal S) :
    IsSubintegral (algebraMap R S) := by
  have hinj : Function.Injective (algebraMap R S) := by
    intro x y hxy
    apply IsFractionRing.injective R K
    simpa only [IsScalarTower.algebraMap_apply R S K] using
      congrArg (algebraMap S K) hxy
  have hmax (q : Ideal S) [q.IsPrime] (hq : q ≠ ⊥) : q.IsMaximal := by
    have hqR : q.under R ≠ ⊥ := Ideal.IsIntegral.under_ne_bot R hq
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under q
      ((inferInstance : (q.under R).IsPrime).isMaximal_of_ne_bot hqR)
  refine ⟨algebraMap_isIntegral_iff.mpr inferInstance, ⟨?_, ?_⟩, ?_⟩
  · intro p q hpq
    apply PrimeSpectrum.ext
    have hcom : p.asIdeal.under R = q.asIdeal.under R := congrArg PrimeSpectrum.asIdeal hpq
    by_cases hp : p.asIdeal = ⊥
    · rw [hp] at hcom
      have hq : q.asIdeal = ⊥ := Ideal.eq_bot_of_under_eq_bot (R := R)
        (hcom.symm.trans (Ideal.comap_bot_of_injective _ hinj))
      exact hp.trans hq.symm
    · have hq : q.asIdeal ≠ ⊥ := by
        intro hq
        apply hp
        apply Ideal.eq_bot_of_under_eq_bot (R := R)
        rw [hcom, hq]
        exact Ideal.comap_bot_of_injective _ hinj
      exact (IsLocalRing.eq_maximalIdeal (hmax p.asIdeal hp)).trans
        (IsLocalRing.eq_maximalIdeal (hmax q.asIdeal hq)).symm
  · intro p
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := S) p.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
    exact ⟨⟨q, hq⟩, PrimeSpectrum.ext hqp⟩
  · rintro ⟨q, hq⟩
    by_cases hq0 : q = ⊥
    · subst q
      exact generic_residue_bijective K
    · let : q.IsMaximal := hmax q hq0
      have hqm : q = IsLocalRing.maximalIdeal S := IsLocalRing.eq_maximalIdeal inferInstance
      refine ⟨RingHom.injective _, ?_⟩
      intro y
      obtain ⟨x, rfl⟩ := q.algebraMap_residueField_surjective y
      obtain ⟨r, hr⟩ := hres x
      refine ⟨algebraMap R (q.comap (algebraMap R S)).ResidueField r, ?_⟩
      rw [Ideal.ResidueField.map_algebraMap]
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact (Ideal.algebraMap_residueField_eq_zero (I := q)).mpr (by
        simpa only [hqm, neg_sub] using (IsLocalRing.maximalIdeal S).neg_mem hr)

end Birational

section LocalClosure

variable (R) [IsDomain R] [IsLocalRing R] [Ring.KrullDimLE 1 R]
    {B : Type v} [CommRing B] [IsDomain B] [Algebra R B] [Algebra.IsIntegral R B]
    (K : Type*) [Field K] [Algebra R K] [Algebra B K]
    [IsScalarTower R B K] [IsFractionRing R K] [FaithfulSMul B K]

omit [IsDomain R] [IsLocalRing R] [Ring.KrullDimLE 1 R] [IsDomain B] [Algebra.IsIntegral R B] in
include K in
/-- Every intermediate algebra between a domain and its fraction field has that
same fraction field. -/
theorem intermediate_isFractionRing (C : Subalgebra R B) : IsFractionRing C K := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective R z
  refine ⟨algebraMap R C a, algebraMap R C b, ?_⟩
  simpa only [← IsScalarTower.algebraMap_apply R C K] using hab.symm

include K in
/-- In local dimension at most one, the actual ring `R+Jac(B)` is subintegral
for every integral birational ambient domain `B`. -/
theorem jacobsonExtension_isSubintegral :
    IsSubintegral (algebraMap R (jacobsonExtension R (B := B))) := by
  let : IsLocalRing (jacobsonExtension R (B := B)) := jacobsonExtension_isLocalRing R
  let : Algebra.IsIntegral R (jacobsonExtension R (B := B)) := idealExtension_isIntegral R _
  let : IsFractionRing (jacobsonExtension R (B := B)) K := intermediate_isFractionRing R K _
  exact isSubintegral_of_local_birational_residues K
    (jacobsonExtension_exists_residue_representative R)

include K in
/-- The true subintegral closure in a local dimension-one normalization is
exactly the Jacobson residue pullback, even with infinitely many branches. -/
theorem seminormalization_eq_jacobsonExtension :
    seminormalization R B = jacobsonExtension R := by
  apply le_antisymm (seminormalization_le_jacobsonExtension R)
  exact le_seminormalization _ (jacobsonExtension_isSubintegral R K)

include K in
/-- The local subintegral closure itself satisfies the spectral and residue-field
conditions, rather than merely being the supremum used in its definition. -/
theorem seminormalization_isSubintegral :
    IsSubintegral (algebraMap R (seminormalization R B)) := by
  rw [seminormalization_eq_jacobsonExtension R K]
  exact jacobsonExtension_isSubintegral R K

include K in
/-- Finite actual seminormalization supplies the finite residue-pullback module
used in the discrete-branch criterion. -/
theorem finite_jacobsonExtension_of_finite_seminormalization
    [Module.Finite R (seminormalization R B)] : Module.Finite R (jacobsonExtension R (B := B)) := by
  rw [← seminormalization_eq_jacobsonExtension R K]
  infer_instance

end LocalClosure

end HereditaryAtomicity

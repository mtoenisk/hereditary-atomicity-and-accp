import HereditaryAtomicity.Subintegral
import HereditaryAtomicity.SeminormalCRT

/-!
# The Jacobson pullback is genuinely subintegral

For an integral birational extension of a domain of dimension at most one,
`R+Jac(B)` is subintegral without a finiteness assumption on the upper maximal
spectrum. Every nonzero prime of this intermediate algebra contains the actual
Jacobson ideal, by lying over in `B`; no localization of an infinite intersection
is used.
-/

noncomputable section
namespace HereditaryAtomicity

universe u v

variable (R : Type u) [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R]
    {B : Type v} [CommRing B] [IsDomain B] [Algebra R B] [Algebra.IsIntegral R B]

/-- Every nonzero prime in `R+Jac(B)` contains the actual Jacobson ideal of `B`.
This follows by lying over, including for infinitely many upper branches. -/
theorem jacobsonExtension_ideal_le_nonzero_prime
    (q : Ideal (jacobsonExtension R (B := B))) [q.IsPrime] (hq0 : q ≠ ⊥) :
    idealExtensionIdeal R (Ideal.jacobson (⊥ : Ideal B)) ≤ q := by
  let S := jacobsonExtension R (B := B)
  let : Algebra.IsIntegral R S := idealExtension_isIntegral R _
  let : Algebra.IsIntegral S B := Algebra.IsIntegral.tower_top (R := R)
  have hqR : q.under R ≠ ⊥ := Ideal.IsIntegral.under_ne_bot R hq0
  let : q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under q
    ((inferInstance : (q.under R).IsPrime).isMaximal_of_ne_bot hqR)
  obtain ⟨P, hP, hPq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) q
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective S B)]
        exact bot_le)
  intro x hx
  rw [← hPq]
  exact (show Ideal.jacobson (⊥ : Ideal B) ≤ P from sInf_le ⟨bot_le, hP⟩) hx

variable (K : Type*) [Field K] [Algebra R K] [Algebra B K]
    [IsScalarTower R B K] [IsFractionRing R K] [FaithfulSMul B K]

include K in
/-- The actual Jacobson residue pullback is subintegral in dimension at most one.
No locality or finite maximal spectrum is required for this inclusion. -/
theorem jacobsonExtension_isSubintegral_of_dimensionLEOne :
    IsSubintegral (algebraMap R (jacobsonExtension R (B := B))) := by
  let S := jacobsonExtension R (B := B)
  let J := idealExtensionIdeal R (Ideal.jacobson (⊥ : Ideal B))
  let : Algebra.IsIntegral R S := idealExtension_isIntegral R _
  let : IsFractionRing S K := intermediate_isFractionRing R K _
  have hinj : Function.Injective (algebraMap R S) := by
    intro x y hxy
    apply IsFractionRing.injective R K
    simpa only [IsScalarTower.algebraMap_apply R S K] using congrArg (algebraMap S K) hxy
  have hmax (q : Ideal S) [q.IsPrime] (hq : q ≠ ⊥) : q.IsMaximal := by
    have hqR : q.under R ≠ ⊥ := Ideal.IsIntegral.under_ne_bot R hq
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under q
      ((inferInstance : (q.under R).IsPrime).isMaximal_of_ne_bot hqR)
  have hres (x : S) : ∃ r : R, x - algebraMap R S r ∈ J := x.property
  have hJ (q : Ideal S) [q.IsPrime] (hq : q ≠ ⊥) : J ≤ q :=
    jacobsonExtension_ideal_le_nonzero_prime R q hq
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
      apply le_antisymm
      · intro x hx
        obtain ⟨r, hr⟩ := hres x
        have hrp : algebraMap R S r ∈ p.asIdeal := by
          simpa only [sub_sub_cancel] using p.asIdeal.sub_mem hx (hJ p.asIdeal hp hr)
        have hrq : algebraMap R S r ∈ q.asIdeal := by
          change r ∈ q.asIdeal.under R
          rw [← hcom]
          exact hrp
        simpa only [sub_add_cancel] using q.asIdeal.add_mem (hJ q.asIdeal hq hr) hrq
      · intro x hx
        obtain ⟨r, hr⟩ := hres x
        have hrq : algebraMap R S r ∈ q.asIdeal := by
          simpa only [sub_sub_cancel] using q.asIdeal.sub_mem hx (hJ q.asIdeal hq hr)
        have hrp : algebraMap R S r ∈ p.asIdeal := by
          change r ∈ p.asIdeal.under R
          rw [hcom]
          exact hrq
        simpa only [sub_add_cancel] using p.asIdeal.add_mem (hJ p.asIdeal hp hr) hrp
  · intro p
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := S) p.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
    exact ⟨⟨q, hq⟩, PrimeSpectrum.ext hqp⟩
  · rintro ⟨q, hq⟩
    by_cases hq0 : q = ⊥
    · subst q
      exact generic_residue_bijective K
    · let : q.IsMaximal := hmax q hq0
      refine ⟨RingHom.injective _, ?_⟩
      intro y
      obtain ⟨x, rfl⟩ := q.algebraMap_residueField_surjective y
      obtain ⟨r, hr⟩ := hres x
      refine ⟨algebraMap R (q.comap (algebraMap R S)).ResidueField r, ?_⟩
      rw [Ideal.ResidueField.map_algebraMap]
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact (Ideal.algebraMap_residueField_eq_zero (I := q)).mpr (by
        simpa only [neg_sub] using q.neg_mem (hJ q hq0 hr))

variable [Finite (MaximalSpectrum R)]

include K in
/-- In a semilocal domain of dimension at most one, the actual subintegral
closure in an integral birational ambient ring is exactly `R+Jac(B)`. -/
theorem semilocal_seminormalization_eq_jacobsonExtension :
    seminormalization R B = jacobsonExtension R := by
  apply le_antisymm (semilocal_seminormalization_le_jacobsonExtension R)
  exact le_seminormalization _ (jacobsonExtension_isSubintegral_of_dimensionLEOne R K)

include K in
/-- The semilocal closure is itself genuinely subintegral: the actual spectrum
map is bijective and each canonical residue-field map is an isomorphism. -/
theorem semilocal_seminormalization_isSubintegral :
    IsSubintegral (algebraMap R (seminormalization R B)) := by
  rw [semilocal_seminormalization_eq_jacobsonExtension R K]
  exact jacobsonExtension_isSubintegral_of_dimensionLEOne R K

include K in
/-- Universal property of the actual semilocal subintegral closure. -/
theorem semilocal_seminormalization_isGreatest :
    IsGreatest {C : Subalgebra R B | IsSubintegral (algebraMap R C)}
      (seminormalization R B) :=
  ⟨semilocal_seminormalization_isSubintegral R K, fun C hC => le_seminormalization C hC⟩

include K in
/-- The semilocal finite-seminormalization assumption is exactly finiteness of
the actual Jacobson residue pullback. -/
theorem semilocal_finite_seminormalization_iff :
    Module.Finite R (seminormalization R B) ↔
      Module.Finite R (jacobsonExtension R (B := B)) := by
  rw [semilocal_seminormalization_eq_jacobsonExtension R K]

end HereditaryAtomicity

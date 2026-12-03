import HereditaryAtomicity.AffinePerfection.GeometricProlongation
import HereditaryAtomicity.AffinePerfection.NoetherChart
import HereditaryAtomicity.FiniteNormalization

/-!
# Normalization and conductor of an affine chart over perfect constants

The coefficient ring of a strict source is an actual finite-type algebra
over its prime field. Its normalization in its function field is finite
even when a Noether normalization has an inseparable function-field extension.
One nonzero element of the original chart clears that entire normalization.
-/

namespace HereditaryAtomicity.AffinePerfection

/-- Normalization in the actual function field is finite for any finite-type
integral algebra over a perfect field of positive characteristic. -/
theorem finite_normalization_of_affine
    (k R : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] :
    Module.Finite R (integralClosure R (FractionRing R)) := by
  obtain ⟨n, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  let P := MvPolynomial (Fin n) k
  let L := FractionRing R
  let : Algebra P R := g.toRingHom.toAlgebra
  let : FaithfulSMul P R := (faithfulSMul_iff_algebraMap_injective P R).2 hg
  let : Module.Finite P R := hfin
  let : Algebra (FractionRing P) L := FractionRing.liftAlgebra P L
  have : CharP (FractionRing P) p := IsFractionRing.charP_of_isFractionRing P p
  have : Module.Finite P (integralClosure P L) :=
    finite_integralClosure_of_finite_frobenius (K := FractionRing P) p
      (finite_over_frobenius_range k P p)
  let f : integralClosure P L →+* integralClosure R L :=
    (integralClosure P L).val.toRingHom.codRestrict _ fun x => x.property.tower_top
  have hf : Function.Surjective f := fun x => ⟨⟨_, isIntegral_trans (R := P) _ x.property⟩, rfl⟩
  have hc : (f.comp (algebraMap P (integralClosure P L))).Finite :=
    (RingHom.Finite.of_surjective f hf).comp (RingHom.finite_algebraMap.mpr inferInstance)
  have eq : f.comp (algebraMap P (integralClosure P L)) =
      (algebraMap R (integralClosure R L)).comp g.toRingHom := rfl
  rw [eq] at hc
  exact RingHom.finite_algebraMap.mp (RingHom.Finite.of_comp_finite hc)

/-- A single actual nonzero element of the affine chart clears all its
normalized elements in the function field. -/
theorem exists_normalization_conductor_of_affine
    (k R : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] :
    ∃ g : R, g ≠ 0 ∧ ∀ z : integralClosure R (FractionRing R), ∃ x : R,
      algebraMap R (FractionRing R) x = algebraMap R (FractionRing R) g * z.val := by
  have := finite_normalization_of_affine k R p
  exact HereditaryAtomicity.exists_nonzero_conductor_of_finite_subalgebra R _ _

end HereditaryAtomicity.AffinePerfection

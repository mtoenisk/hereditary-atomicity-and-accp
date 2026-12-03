import HereditaryAtomicity.AffinePerfection.BertiniCommonChart
import HereditaryAtomicity.AffinePerfection.PrimitiveHypersurface

/-! Spread geometric integrality of an affine generic fibre from its function field. -/

noncomputable section

namespace HereditaryAtomicity.AffinePerfection

open scoped TensorProduct

/-- For a finite type affine family over a domain, if the generic fibre is integral and its
function field remains integral over an algebraic closure of the parameter field, every
field-valued fibre on a common nonempty principal open is integral. -/
theorem exists_principalOpen_geometricallyIntegral_fibers
    {R F Ω B L : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [CommRing B] [Algebra R B] [Algebra.FiniteType R B]
    [IsDomain (F ⊗[R] B)] [Field L] [Algebra F L] [Algebra (F ⊗[R] B) L]
    [IsScalarTower F (F ⊗[R] B) L] [IsFractionRing (F ⊗[R] B) L] [IsDomain (Ω ⊗[F] L)] :
    ∃ a : R, a ≠ 0 ∧ ∀ {E : Type*} [Field E] [Algebra R E], algebraMap R E a ≠ 0 →
      IsDomain (E ⊗[R] B) := by
  let G := F ⊗[R] B
  have : Algebra.EssFiniteType G L := Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors G)
  have : Algebra.EssFiniteType F L := Algebra.EssFiniteType.comp F G L
  obtain ⟨_, f, _, _, hf, ⟨C, ⟨e⟩, hc⟩, _⟩ :=
    exists_absolutely_irreducible_hypersurface_model (F := F) (E := L) (Ω := Ω)
  have : Algebra.FiniteType F C := Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
  obtain ⟨b, c, hb, hc', ⟨w⟩⟩ := exists_common_principalOpen_of_common_fractionField F G C L
  let g := e.symm c
  let v := IsLocalization.algEquivOfAlgEquiv (A := F) (R := C) (P := hypersurfaceAlgebra f)
      (M := .powers c) (T := .powers g) (Localization.Away c) (Localization.Away g) e.symm
      (by simp [Submonoid.map_powers, g])
  have hbreg : IsLeftRegular b := isLeftRegular_iff_isRegular.mpr
    (isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hb))
  have hgreg : IsLeftRegular g := by
    intro x y h
    apply e.injective
    apply (mul_left_cancel₀ hc')
    simpa [g] using congrArg e h
  exact exists_principalOpen_isDomain_of_fraction_field_hypersurface f hf b g hbreg hgreg (w.trans v)

end HereditaryAtomicity.AffinePerfection

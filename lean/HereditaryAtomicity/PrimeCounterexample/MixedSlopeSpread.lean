import HereditaryAtomicity.AffinePerfection.BertiniGeometricSpread
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.Basic

/-! # Geometric integrality on a principal open of the slope space -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedSlopeSpread
open scoped TensorProduct

private theorem fraction_baseChange_domain (F Ω G : Type*) [Field F] [Field Ω] [Algebra F Ω]
    [CommRing G] [IsDomain G] [Algebra F G] [IsDomain (Ω ⊗[F] G)] :
    IsDomain (Ω ⊗[F] FractionRing G) := by
  let K := FractionRing G
  let ι : G →ₐ[F] Ω ⊗[F] G := Algebra.TensorProduct.includeRight
  let M := (nonZeroDivisors G).map ι
  have hi : Function.Injective ι := Algebra.TensorProduct.includeRight_injective (algebraMap F Ω).injective
  have hm : M ≤ nonZeroDivisors (Ω ⊗[F] G) := map_le_nonZeroDivisors_of_injective ι hi le_rfl
  let := (Algebra.TensorProduct.map (AlgHom.id F Ω) (IsScalarTower.toAlgHom F G K)).toAlgebra
  have : IsScalarTower Ω (Ω ⊗[F] G) (Ω ⊗[F] K) :=
    .of_algebraMap_eq (by intro; simp [RingHom.algebraMap_toAlgebra])
  have := IsLocalization.tensorProduct_tensorProduct_right F Ω (nonZeroDivisors G) K
    (by ext; simp [RingHom.algebraMap_toAlgebra])
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _ hm

/-- The affine geometric generic fibre itself suffices in the principal-open
spreading theorem. Its function field is the localization at the generic
fibre's nonzero elements. -/
theorem exists_principal_open {R F Ω B : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B] [IsDomain (Ω ⊗[F] (F ⊗[R] B))] :
    ∃ a : R, a ≠ 0 ∧ ∀ {E : Type*} [Field E] [Algebra R E], algebraMap R E a ≠ 0 →
      IsDomain (E ⊗[R] B) := by
  let G := F ⊗[R] B
  let i : G →ₐ[F] Ω ⊗[F] G := Algebra.TensorProduct.includeRight
  have : IsDomain G := Function.Injective.isDomain i.toRingHom
    (Algebra.TensorProduct.includeRight_injective (algebraMap F Ω).injective)
  have := fraction_baseChange_domain F Ω G
  exact AffinePerfection.exists_principalOpen_geometricallyIntegral_fibers
    (R := R) (F := F) (Ω := Ω) (L := FractionRing G)

/-- Test the generic fibre by mapping the slope ring straight into the
algebraically closed slope field. -/
theorem exists_principal_open_of_direct_fiber {R F Ω B : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Field Ω] [IsAlgClosed Ω]
    [Algebra R Ω] [Algebra F Ω] [IsScalarTower R F Ω] [CommRing B] [Algebra R B]
    [Algebra.FiniteType R B] [IsDomain (Ω ⊗[R] B)] :
    ∃ a : R, a ≠ 0 ∧ ∀ {E : Type*} [Field E] [Algebra R E], algebraMap R E a ≠ 0 →
      IsDomain (E ⊗[R] B) := by
  have : IsDomain (Ω ⊗[F] (F ⊗[R] B)) :=
    (Algebra.TensorProduct.cancelBaseChange R F Ω Ω B).injective.isDomain _
  exact exists_principal_open (R := R) (F := F) (Ω := Ω) (B := B)

end HereditaryAtomicity.PrimeCounterexample.MixedSlopeSpread

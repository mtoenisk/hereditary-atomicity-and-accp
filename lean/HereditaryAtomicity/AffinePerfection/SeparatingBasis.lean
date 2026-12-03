import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.Basic

namespace HereditaryAtomicity.AffinePerfection

open scoped TensorProduct

/-- In a geometrically reduced field extension in positive characteristic,
taking a prime-characteristic power preserves finite families of linearly
independent elements. -/
theorem linearIndependent_pow_of_reduced_tensor
    {F L Ω ι : Type*} [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω]
    [IsAlgClosed Ω] [IsReduced (Ω ⊗[F] L)] [Fintype ι] (p : ℕ) [Fact p.Prime]
    [CharP F p] {v : ι → L} (hv : LinearIndependent F v) :
    LinearIndependent F (fun i => v i ^ p) := by
  classical
  have hp : p.Prime := Fact.out
  have : Nontrivial (Ω ⊗[F] L) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
    F Ω L (algebraMap F L).injective
  have : CharP Ω p := CharP.of_ringHom_of_ne_zero (algebraMap F Ω) p hp.ne_zero
  have : CharP (Ω ⊗[F] L) p := CharP.of_ringHom_of_ne_zero (algebraMap F _) p hp.ne_zero
  let j : L →ₐ[F] Ω ⊗[F] L := Algebra.TensorProduct.includeRight
  have hu : LinearIndependent Ω (fun i => j (v i)) := Module.Flat.linearIndependent_one_tmul hv
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  choose r hr using fun t : ι => IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω (c t)) hp.pos
  have hpow : (∑ t, r t • j (v t)) ^ p = 0 := by
    rw [sum_pow_char]
    simpa only [smul_pow, hr, IsScalarTower.algebraMap_smul, ← map_pow, map_sum, map_smul, map_zero]
      using (congrArg j hc)
  have hr0 := Fintype.linearIndependent_iff.mp hu r (IsNilpotent.eq_zero ⟨p, hpow⟩) i
  apply (algebraMap F Ω).injective
  rw [← hr, hr0, zero_pow (Fact.out : p.Prime).ne_zero, map_zero]

/-- A finitely generated field extension which stays reduced over an
algebraically closed field of constants has a finite separating transcendence basis. -/
theorem exists_separating_basis_of_reduced_tensor
    {F L Ω : Type*} [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω]
    [IsAlgClosed Ω] [Algebra.EssFiniteType F L] [IsReduced (Ω ⊗[F] L)] :
    ∃ s : Finset L, IsTranscendenceBasis F ((↑) : s → L) ∧
      Algebra.IsSeparable (IntermediateField.adjoin F (s : Set L)) L := by
  obtain hzero | ⟨p, hp, hchar⟩ := CharP.exists' F
  · exact exists_isTranscendenceBasis_and_isSeparable_of_perfectField F L
  have : ExpChar F p := .prime hp.out
  apply exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hp.out
  intro s hs
  exact linearIndependent_pow_of_reduced_tensor (Ω := Ω) p hs

/-- The extension over the rational function field of this basis is finite
separable, as needed for a primitive hypersurface presentation. -/
theorem exists_finite_separating_basis_of_reduced_tensor
    {F L Ω : Type*} [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω]
    [IsAlgClosed Ω] [Algebra.EssFiniteType F L] [IsReduced (Ω ⊗[F] L)] :
    ∃ s : Finset L, IsTranscendenceBasis F ((↑) : s → L) ∧
      FiniteDimensional (IntermediateField.adjoin F (s : Set L)) L ∧
      Algebra.IsSeparable (IntermediateField.adjoin F (s : Set L)) L := by
  obtain ⟨s, hs, hsep⟩ := exists_separating_basis_of_reduced_tensor (F := F) (L := L) (Ω := Ω)
  have := Algebra.EssFiniteType.of_comp F (IntermediateField.adjoin F (s : Set L)) L
  exact ⟨s, hs, Algebra.finite_of_essFiniteType_of_isAlgebraic, hsep⟩

end HereditaryAtomicity.AffinePerfection

import Mathlib.RingTheory.Localization.Integral
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! # A uniform integral spanning family over a punctured parameter ring

A finite algebra over R[1/h] has module generators that are integral already
over R. This gives a fixed list of monic equations through every specialization
of the parameters. Scalar extension preserves the spanning property.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedIntegralSpanning
open Polynomial
open scoped TensorProduct

theorem exists_integral_spanning_family (R T B : Type*) [CommRing R] [CommRing T]
    [CommRing B] [Algebra R T] [Algebra R B] [Algebra T B] [IsScalarTower R T B]
    (h : R) [IsLocalization.Away h T] [Module.Finite T B] :
    ∃ (n : ℕ) (z : Fin n → B) (P : Fin n → R[X]),
      Submodule.span T (Set.range z) = ⊤ ∧ ∀ i, (P i).Monic ∧ aeval (z i) (P i) = 0 := by
  classical
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := T) (M := B)
  choose m hm using fun i => IsIntegral.exists_multiple_integral_of_isLocalization
    (Rₘ := T) (Submonoid.powers h) (v i) (Algebra.IsIntegral.isIntegral (R := T) _)
  let z i := m i • v i
  choose P hmon hz using hm
  refine ⟨n, z, P, ?_, fun i => ⟨hmon i, hz i⟩⟩
  apply top_unique
  rw [← hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units T (m i))).mp
  have he : algebraMap R T (m i).val • v i = z i := by
    change algebraMap R T _ • _ = (m i).val • v i
    rw [algebraMap_smul]
  rw [he]
  exact Submodule.subset_span ⟨i,rfl⟩

/-- A spanning family remains spanning after extension to an arbitrary
coefficient algebra, even if the specialization has a kernel. -/
theorem span_baseChange {T B L ι : Type*} [CommRing T] [CommRing L] [Algebra T L]
    [CommRing B] [Algebra T B] (v : ι → B) (h : Submodule.span T (Set.range v) = ⊤) :
    Submodule.span L (Set.range fun i => (1 : L) ⊗ₜ[T] v i) = ⊤ := by
  have he := congrArg (Submodule.baseChange L) h
  simpa only [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp,
    Function.comp_def, TensorProduct.mk_apply] using he

/-- A finite spanning family contains a basis, in the same finite cardinality
used by the divisor estimates. -/
theorem exists_basis_from_spanning {L V ι : Type*} [Field L] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (v : ι → V) (h : Submodule.span L (Set.range v) = ⊤) :
    ∃ b : Module.Basis (Fin (Module.finrank L V)) L V, ∀ i, b i ∈ Set.range v := by
  have hall := Submodule.exists_fun_fin_finrank_span_eq L (Set.range v)
  rw [h, finrank_top] at hall
  obtain ⟨f, hf, hs, hi⟩ := hall
  let b := Module.Basis.mk hi (by rw [hs])
  exact ⟨b, fun i => by simpa [b] using hf i⟩

end HereditaryAtomicity.PrimeCounterexample.MixedIntegralSpanning

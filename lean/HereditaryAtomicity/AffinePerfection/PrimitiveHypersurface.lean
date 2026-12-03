import HereditaryAtomicity.AffinePerfection.HypersurfaceEquation
import HereditaryAtomicity.AffinePerfection.PrimitiveModelFraction
import HereditaryAtomicity.AffinePerfection.SeparatingBasis
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace HereditaryAtomicity.AffinePerfection

open scoped TensorProduct nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial

/-- A primitive element and a common denominator give a monic affine hypersurface
chart over the polynomial algebra of a separating transcendence basis. -/
theorem exists_integral_primitive_hypersurface
    {F E σ : Type*} [Field F] [Field E] [Algebra F E]
    (v : σ → E) (hv : AlgebraicIndependent F v)
    [FiniteDimensional (IntermediateField.adjoin F (Set.range v)) E]
    [Algebra.IsSeparable (IntermediateField.adjoin F (Set.range v)) E] :
    ∃ (f : MvPolynomial (Option σ) F) (B : Subalgebra F E) (a : E),
      (MvPolynomial.optionEquivLeft F σ f).Monic ∧
      0 < (MvPolynomial.optionEquivLeft F σ f).natDegree ∧ Nonempty (hypersurfaceAlgebra f ≃ₐ[F] B) ∧
      IntermediateField.adjoin (IntermediateField.adjoin F (Set.range v)) {a} = ⊤ ∧
      (∀ c : IntermediateField.adjoin F (Set.range v),
        (c : E) ∈ IntermediateField.adjoin F (B : Set E)) ∧
      a ∈ IntermediateField.adjoin F (B : Set E) := by
  classical
  let A := Algebra.adjoin F (Set.range v)
  let C := IntermediateField.adjoin F (Set.range v)
  obtain ⟨a, ha⟩ := Field.exists_primitive_element C E
  obtain ⟨c, hc⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors A) (Rₘ := C) a (IsIntegral.of_finite C a)
  let b : E := c • a
  have hb : IsIntegral A b := hc
  let B' := Algebra.adjoin A ({b} : Set E)
  let B := B'.restrictScalars F
  let H := IntermediateField.adjoin F (B : Set E)
  have hAH (t : A) : (t : E) ∈ H := by
    apply IntermediateField.subset_adjoin
    exact B'.algebraMap_mem t
  have hCH : C ≤ H := by
    refine IntermediateField.adjoin_le_iff.mpr fun z hz => ?_
    exact hAH ⟨z, Algebra.subset_adjoin hz⟩
  have hbH : b ∈ H := IntermediateField.subset_adjoin F _ (Algebra.self_mem_adjoin_singleton A b)
  have hc0 : ((c : A) : E) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero c.property
  have haH : a ∈ H := by
    have hba : b = ((c : A) : E) * a := rfl
    rw [← mul_div_cancel_left₀ a hc0]
    exact H.div_mem (by simpa [hba, mul_comm] using hbH) (hAH c)
  let eA : MvPolynomial σ F ≃ₐ[F] A := hv.aevalEquiv
  let : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv eA.toRingEquiv
  let e := (MvPolynomial.optionEquivLeft F σ).trans (Polynomial.mapAlgEquiv eA)
  let g := minpoly A b
  let f := e.symm g
  have hcoeff : MvPolynomial.optionEquivLeft F σ f = g.map eA.symm.toRingHom := by
    change MvPolynomial.optionEquivLeft F σ ((MvPolynomial.optionEquivLeft F σ).symm _) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  have hmonic : (MvPolynomial.optionEquivLeft F σ f).Monic := by
    rw [hcoeff]
    exact (minpoly.monic hb).map _
  have hdegree : 0 < (MvPolynomial.optionEquivLeft F σ f).natDegree := by
    rw [hcoeff, natDegree_map_eq_of_injective eA.symm.injective]
    exact minpoly.natDegree_pos hb
  have he : Ideal.span ({g} : Set (Polynomial A)) =
      (Ideal.span ({f} : Set (MvPolynomial (Option σ) F))).map e.toRingEquiv.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    simp [f]
  let eqQ := Ideal.quotientEquivAlg _ _ e he
  let eB : hypersurfaceAlgebra f ≃ₐ[F] B :=
    eqQ.trans ((minpoly.equivAdjoin hb).restrictScalars F)
  exact ⟨f, B, a, hmonic, hdegree, ⟨eB⟩, ha, fun c => hCH c.property, haH⟩

/-- A geometrically integral finitely generated field extension has an absolutely
irreducible monic affine hypersurface model. The equivalence is over the ground field. -/
theorem exists_absolutely_irreducible_hypersurface_model
    {F E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω]
    [IsAlgClosed Ω] [Algebra.EssFiniteType F E] [IsDomain (Ω ⊗[F] E)] :
    ∃ (d : ℕ) (f : MvPolynomial (Option (Fin d)) F),
      (MvPolynomial.optionEquivLeft F (Fin d) f).Monic ∧
      0 < (MvPolynomial.optionEquivLeft F (Fin d) f).natDegree ∧
      Irreducible (MvPolynomial.map (algebraMap F Ω) f) ∧
      (∃ B : Subalgebra F E, Nonempty (hypersurfaceAlgebra f ≃ₐ[F] B) ∧ IsFractionRing B E) ∧
      Nonempty (FractionRing (hypersurfaceAlgebra f) ≃ₐ[F] E) := by
  classical
  obtain ⟨s, hs, hfin, hsep⟩ :=
    exists_finite_separating_basis_of_reduced_tensor (F := F) (L := E) (Ω := Ω)
  let e := (Fintype.equivFin s).symm
  let v := ((↑) : s → E) ∘ e
  have hv : AlgebraicIndependent F v := hs.1.comp e e.injective
  have hr : Set.range v = (s : Set E) := by
    rw [show Set.range v = Set.range ((↑) : s → E) from e.surjective.range_comp _]
    exact Subtype.range_coe
  have : FiniteDimensional (IntermediateField.adjoin F (Set.range v)) E := hr ▸ hfin
  have : Algebra.IsSeparable (IntermediateField.adjoin F (Set.range v)) E := hr ▸ hsep
  obtain ⟨f, B, a, hm, hd, ⟨eB⟩, hprim, hC, ha⟩ := exists_integral_primitive_hypersurface v hv
  have hf : f ≠ 0 := fun h => hm.ne_zero (by rw [h, map_zero])
  have hfrac := isFractionRing_of_adjoin_primitive B _ a hprim hC ha
  have hi := irreducible_map_of_isDomain_tensor_hypersurface (Ω := Ω) hf
    (B.val.comp eB.toAlgHom) (Subtype.val_injective.comp eB.injective)
  exact ⟨_, f, hm, hd, hi, ⟨B, ⟨eB⟩, hfrac⟩, ⟨IsFractionRing.algEquivOfAlgEquiv eB⟩⟩

end HereditaryAtomicity.AffinePerfection

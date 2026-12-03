import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveConstants
import HereditaryAtomicity.PrimeCounterexample.MixedRunGeometricNormality

/-! # Geometric normality on the marked arithmetic ring -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

open MixedCommonImage MixedPoints CharTwoCounterexample
open scoped TensorProduct
variable {p ℓ s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (MixedAdaptiveTower.ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {hℓ : 0 < ℓ}
variable (V : IdealEndpointAdaptiveTower.Run p u hℓ)
local notation "Ω₀" => MixedAdaptiveTower.ConstantClosure p
local notation "K" => FinalConstants p V.C

/-- The selected arithmetic ring itself is geometrically normal over its
own constant field, for every algebraic extension of that field. -/
theorem geometric_normality_of_stages (tensor : ∀ n, (V.state n).base.geometricallyIntegral)
    (normal : ∀ n, IsIntegrallyClosed (MixedCommonImage.Stage Ω₀ (V.ring n)))
    (L : Type*) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    IsDomain (L ⊗[K] V.unionRing) ∧ IsIntegrallyClosed (L ⊗[K] V.unionRing) := by
  let : Algebra K U := ((algebraMap Ω₀ U).comp (FinalConstants p V.C).val.toRingHom).toAlgebra
  let H : ℕ →o Subalgebra K U :=
    ⟨fun n => MixedCommonImage.Stage K (V.ring n), fun _ _ h => Algebra.adjoin_mono (V.increasing h)⟩
  have stages (n : ℕ) : IsDomain (Ω₀ ⊗[K] H n) ∧ IsIntegrallyClosed (Ω₀ ⊗[K] H n) := by
    refine (V.state n).base.normalDomain_after_intermediate (tensor n) (normal n) K ?_ (fun _ => rfl)
    rw [V.final_constants_eq]
    exact le_iSup V.constants n
  obtain ⟨hd,hc⟩ := MixedNormality.normalDomain_tensor_union H Ω₀
    (fun n => (stages n).1) (fun n => (stages n).2)
  have hsub : (StageUnion.ring H).toSubring = V.unionRing := by
    let B : Subalgebra K U := { V.unionRing with algebraMap_mem' := fun c => (V.scalar c).property }
    apply le_antisymm
    · intro x hx
      obtain ⟨n,hn⟩ := (StageUnion.mem_ring H).mp hx
      exact (show H n ≤ B from Algebra.adjoin_le (le_iSup V.ring n)) hn
    · apply iSup_le
      intro n x hx
      exact (StageUnion.mem_ring H).mpr ⟨n,Algebra.subset_adjoin hx⟩
  let e : StageUnion.ring H ≃ₐ[K] V.unionRing :=
    { RingEquiv.subringCongr hsub with commutes' := fun _ => Subtype.ext rfl }
  let eΩ₀ := Algebra.TensorProduct.congr (AlgEquiv.refl : Ω₀ ≃ₐ[Ω₀] Ω₀) e
  let := hd
  let := hc
  exact MixedOrdinarySuccessor.Data.normalDomain_after_algebraic_constants (Ω := Ω₀)
    (eΩ₀.symm.injective.isDomain _) (IsIntegrallyClosed.of_equiv eΩ₀.toRingEquiv) L

theorem arithmetic_normal (normal : ∀ i, IsIntegrallyClosed (V.ring i)) :
    IsIntegrallyClosed V.unionRing := by
  let A : ℕ →o Subalgebra ℤ U := ⟨fun i => subalgebraOfSubring (V.ring i), V.increasing⟩
  have he : (StageUnion.ring A).toSubring = V.unionRing := by
    ext x
    exact (StageUnion.mem_ring A).trans (Subring.mem_iSup_of_directed V.increasing.directed_le).symm
  exact IsIntegrallyClosed.of_equiv (R := (StageUnion.ring A).toSubring)
    (h := StageUnion.integrallyClosed A normal) (RingEquiv.subringCongr he)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

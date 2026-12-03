import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticState
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveUnion

/-! # Geometric normality over the constants of the arithmetic union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open MixedCommonImage MixedPoints CharTwoCounterexample
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {i : ℕ}
local notation "Ω₀" => ConstantClosure p

/-- Extending a stage to an intermediate field and then to the absolute
constants recovers the normal domain used by the geometric policy. -/
theorem State.normalDomain_after_intermediate (Z : State p S i)
    (tensor : Z.geometricallyIntegral) (normal : IsIntegrallyClosed (Stage Ω₀ Z.A))
    (K : IntermediateField (ZMod p) Ω₀) (hK : Z.k ≤ K) [Algebra K U]
    (compat : ∀ c : K, algebraMap K U c = algebraMap Ω₀ U c.val) :
    IsDomain (Ω₀ ⊗[K] Stage K Z.A) ∧ IsIntegrallyClosed (Ω₀ ⊗[K] Stage K Z.A) := by
  let := Z.ambientAlgebra
  let := Z.coefficientAlgebra
  let := Z.ambientTower
  let := Z.coefficientTower
  let : Algebra Z.k K := (IntermediateField.inclusion hK).toRingHom.toAlgebra
  let : IsScalarTower Z.k K Ω₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let := IsScalarTower.of_algebraMap_eq (R := K) (S := Ω₀) (A := U) compat
  let := IsScalarTower.of_algebraMap_eq (R := Z.k) (S := K) (A := U) fun c =>
    (compat (algebraMap Z.k K c)).symm
  let : Algebra.IsIntegral Z.k Ω₀ := Algebra.IsIntegral.tower_top (ZMod p)
  let inc := IsScalarTower.toAlgHom Z.k K Ω₀
  let : Algebra.IsIntegral Z.k K := Algebra.IsIntegral.of_injective inc inc.injective
  let : IsDomain (Ω₀ ⊗[Z.k] Z.A) := tensor
  let := normal
  let absModel := stageEquiv Ω₀ Z.k Z.A
  have absNormal : IsIntegrallyClosed (Ω₀ ⊗[Z.k] Z.A) :=
    IsIntegrallyClosed.of_equiv absModel.symm.toRingEquiv
  let : IsDomain (K ⊗[Z.k] Z.A) :=
    (MixedOrdinarySuccessor.Data.normalDomain_after_algebraic_constants
      (Ω := Ω₀) tensor absNormal K).1
  let e := afterFieldEquiv Ω₀ K Z.A Z.k
  exact ⟨e.injective.isDomain _, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩

namespace Run

variable {s : ℕ} {u : Fin s → S} {ρ : Type*} [Fintype ρ] {a : ρ → S}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))
local notation "K" => FinalConstants p V.C

/-- The selected arithmetic ring itself is geometrically normal over its
own constant field, for every algebraic extension of that field. -/
theorem geometric_normality_of_stages (tensor : ∀ n, (V.state n).geometricallyIntegral)
    (normal : ∀ n, IsIntegrallyClosed (Stage Ω₀ (V.ring n)))
    (L : Type*) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    IsDomain (L ⊗[K] V.unionRing) ∧ IsIntegrallyClosed (L ⊗[K] V.unionRing) := by
  let : Algebra K U := ((algebraMap Ω₀ U).comp (FinalConstants p V.C).val.toRingHom).toAlgebra
  let H : ℕ →o Subalgebra K U :=
    ⟨fun n => Stage K (V.ring n), fun _ _ h => Algebra.adjoin_mono (V.increasing h)⟩
  have stages (n : ℕ) : IsDomain (Ω₀ ⊗[K] H n) ∧ IsIntegrallyClosed (Ω₀ ⊗[K] H n) := by
    refine (V.state n).normalDomain_after_intermediate (tensor n) (normal n) K ?_ (fun _ => rfl)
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

end Run
end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalModel
import HereditaryAtomicity.PrimeCounterexample.NonnormalEmbeddedOrders
import HereditaryAtomicity.PrimeCounterexample.NonnormalUnionConclusion

/-! # The full fraction field through all rounds of the nonnormal schedule -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial CharTwoCounterexample StageUnion
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω]

theorem PhysicalStage.fraction_closure (S : PhysicalStage p C Ω) :
    Subfield.closure (S.order : Set Ω)=S.fields.arithmetic.toSubfield := by
  let : IsFractionRing S.raw S.fields.arithmetic := S.fractionRaw
  refine (closure_of_embedded_fraction_order (Ω := Ω) S.raw).trans ?_
  ext a
  exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property,fun ha => ⟨⟨a,ha⟩,rfl⟩⟩

theorem PhysicalStage.order_finite (S : PhysicalStage p C Ω) : Module.Finite (ZMod p)[X] S.order := by
  let : Module.Finite (ZMod p)[X] S.raw := S.finiteRaw
  let e := Subalgebra.equivMapOfInjective S.raw (IsScalarTower.toAlgHom (ZMod p)[X] S.fields.arithmetic Ω)
    Subtype.val_injective
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

/-- The arithmetic subfields after the fired list contain the complete
preceding Frobenius-root field. Thus each element of a stage has a pth
root in the fraction field of the immediately following complete round. -/
theorem stage_pth_roots_of_physical_rounds [CharP Ω p] [PerfectRing Ω p]
    (S : ℕ → PhysicalStage p C Ω) (le : ∀ i, (S i).order≤(S (i+1)).order)
    (roots : ∀ i, (geometricRootField p (S i).fields.arithmetic (i+1)).toSubfield≤
      (S (i+1)).fields.arithmetic.toSubfield) :
    let A : ℕ →o Subalgebra (ZMod p)[X] Ω := ⟨fun i => (S i).order,monotone_nat_of_le_succ le⟩
    ∀ i (x : A i), ∃ j,∃ y ∈ Subfield.closure (A j : Set Ω),y^p=x := by
  intro A i x
  obtain ⟨y,hy⟩ := (frobeniusEquiv Ω p).surjective (x:Ω)
  change y^p=(x:Ω) at hy
  have hF : (x:Ω) ∈ (S i).fields.arithmetic := by
    change (x:Ω)∈(S i).fields.arithmetic.toSubfield
    rw [← (S i).fraction_closure]
    exact Subfield.subset_closure x.property
  refine ⟨i+1,y,?_,hy⟩
  change y ∈ Subfield.closure ((S (i+1)).order : Set Ω)
  rw [(S (i+1)).fraction_closure]
  apply roots i
  change y^(p^(i+1)) ∈ (S i).fields.arithmetic
  rw [pow_succ',pow_mul,hy]
  exact (S i).fields.arithmetic.toSubalgebra.pow_mem hF (p^i)

/-- Countability, the field's perfection, nonnormality, strictness,
Krull dimension and transcendence degree follow on one and the same
union of the physical field models. -/
theorem physical_union_conclusion [CharP Ω p] [PerfectRing Ω p] [Countable Ω]
    (S : ℕ → PhysicalStage p C Ω) (le : ∀ i, (S i).order≤(S (i+1)).order)
    (roots : ∀ i, (geometricRootField p (S i).fields.arithmetic (i+1)).toSubfield≤
      (S (i+1)).fields.arithmetic.toSubfield)
    (x y : ℕ → StageUnion.ring (⟨fun i => (S i).order,monotone_nat_of_le_succ le⟩ : ℕ →o Subalgebra (ZMod p)[X] Ω))
    (hx : ∀ i,x i≠0) (hy : ∀ i,¬IsUnit (y i)) (eq : ∀ i,x i=x (i+1)*y i)
    (cover : let A : ℕ →o Subalgebra (ZMod p)[X] Ω := ⟨fun i => (S i).order,monotone_nat_of_le_succ le⟩
      ∀ T : Subring Ω,T≤(StageUnion.ring A).toSubring → ∀ F : Finset T,F.Nonempty →
        (∀ f∈F,Factorization.HasStrictPrincipalIdealChainAt f) → Nonempty (RawTupleCover p T (StageUnion.ring A).toSubring F)) :
    let A : ℕ →o Subalgebra (ZMod p)[X] Ω := ⟨fun i => (S i).order,monotone_nat_of_le_succ le⟩
    let D := StageUnion.ring A
    letI : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
    letI : Algebra (ZMod p) D := ZMod.algebra _ _
    Factorization.IsHereditarilyWeakACCP D ∧ ¬WfDvdMonoid D ∧
      StrictMono (fun i => Ideal.span ({x i}:Set D)) ∧ PerfectRing (FractionRing D) p ∧
      ¬IsIntegrallyClosed D ∧ ringKrullDim D=1 ∧ Algebra.trdeg (ZMod p) (FractionRing D)=1 ∧
      Countable (FractionRing D) := by
  let A : ℕ →o Subalgebra (ZMod p)[X] Ω := ⟨fun i => (S i).order,monotone_nat_of_le_succ le⟩
  have hi : Function.Injective (algebraMap (ZMod p)[X] Ω) := by
    rw [IsScalarTower.algebraMap_eq (ZMod p)[X] (RatFunc (ZMod p)) Ω]
    exact (algebraMap (RatFunc (ZMod p)) Ω).injective.comp (IsFractionRing.injective _ _)
  apply union_conclusion_of_raw_covers p hi A _ (stage_pth_roots_of_physical_rounds S le roots) x y hx hy eq cover
  intro i
  let : Module.Finite (ZMod p)[X] (A i) := (S i).order_finite
  infer_instance

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

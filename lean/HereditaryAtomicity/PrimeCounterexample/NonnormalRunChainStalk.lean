import HereditaryAtomicity.PrimeCounterexample.NonnormalChronologicalTangent
import HereditaryAtomicity.PrimeCounterexample.NonnormalRunHistory
import HereditaryAtomicity.PrimeCounterexample.NonnormalChainStalk

/-! # The chain-stalk recovery data of the actual nonnormal run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

open Polynomial IntermediateField
open scoped Polynomial IntermediateField
attribute [local instance] ChronologicalRound.finite

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω] [CharP Ω p]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    {stage : ℕ → PhysicalStage p C Ω} (H : ∀ i,PhysicalHistory (stage i) i)
    (steps : ∀ i,ChronologicalRound i (stage i) (stage (i+1)) (H i) (H (i+1)))

/-- The arithmetic normalization in the stalk argument is the one on
the chosen postordinary field. Its terminal differential is supplied by
the same corrected equation used by the request list. -/
def chainRound (D : Subalgebra (ZMod p) Ω) (inside : ∀ i,(stage i).order.toSubring≤D.toSubring)
    (z : D) (seed : (z:Ω)=algebraMap (ZMod p)[X] Ω X) (y : ℕ → D) (hy : ∀ i,(y i:Ω)=ratio H steps i)
    (integral : ∀ a : D, IsIntegral (ZMod p)[X] (a:Ω)) (i : ℕ) : ChainStalkRound D z y i := by
  let s := steps i
  let O := s.ordinary
  let K := O.fields.arithmetic
  let F := K.restrictScalars (ZMod p)
  let E := (stage i).fields.arithmetic.restrictScalars (ZMod p)
  let j := IsScalarTower.toAlgHom (ZMod p)[X] K Ω
  let : IsScalarTower (ZMod p) (ZMod p)[X] K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let : FiniteDimensional (RatFunc (ZMod p)) K := O.finiteArithmetic
  let : IsFractionRing O.raw K := O.fractionRaw
  let N := integralClosure (ZMod p)[X] K
  let : Module.Finite (ZMod p)[X] O.raw := O.finiteRaw
  let : Algebra.Smooth (ZMod p) N := (physical_normalization_geometry O).2.2.1
  let vals (a : K) : j a∈F := a.property
  let onto (x : Ω) (hx : x∈F) : ∃ a,j a=x := ⟨⟨x,hx⟩,rfl⟩
  let eq := normalizedFieldModel j F vals onto
  let Y : N := ⟨(s.y:K),(Algebra.IsIntegral.isIntegral s.y).map O.raw.val⟩
  have latest : (y i:Ω)∈F := (hy i).symm ▸ (s.y:K).property
  have oldRaw : (O.raw.map j).toSubring≤D.toSubring := fun _ hx => inside (i+1) (s.path.extension.raw hx)
  refine ChainStalkRound.of_finite_ordinary D z y i seed integral E F j vals onto O.raw
    oldRaw O.markedNormal ?_ ?_ latest ?_
  · intro a ha
    apply s.ordinaryInclusion.arithmetic
    rw [s.pure.arithmetic]
    exact ha
  · intro t ht
    have same := (hy t).trans (historical_ratio H steps i ⟨t,ht⟩).symm
    exact same.symm ▸ ((H i).y ⟨t,ht⟩:(stage i).fields.arithmetic).property
  · intro β hz mark unit
    let α := β.comp eq.toAlgHom
    have E₀ : eq (algebraMap (ZMod p)[X] N X)=⟨z,hz⟩ := Subtype.ext (j.commutes X |>.trans seed.symm)
    have E₁ : eq Y=⟨y i,latest,integral _⟩ := Subtype.ext (hy i).symm
    have hc := s.noncritical_at_marked_ratio Y rfl α (by change β (eq _)=0; rwa [E₀])
      (by change β (eq Y)≠0; rwa [E₁])
    exact noncritical_of_equiv_coordinate eq β Y _ E₁ hc

private theorem casesOn_and_value {P Q : Prop} (h : P ∧ Q) {X : Sort*} (f : P → Q → X) :
    h.casesOn f = f h.1 h.2 := by cases h; rfl

omit [Algebra (ZMod p) C] in
/-- The old field in the stalk calculation is the arithmetic field of the
same physical stage, viewed over its prime constants. -/
theorem chainRound_old (D : Subalgebra (ZMod p) Ω) (inside : ∀ i,(stage i).order.toSubring≤D.toSubring)
    (z : D) (seed : (z:Ω)=algebraMap (ZMod p)[X] Ω X) (y : ℕ → D) (hy : ∀ i,(y i:Ω)=ratio H steps i)
    (integral : ∀ a : D, IsIntegral (ZMod p)[X] (a:Ω)) (i : ℕ) :
    (chainRound H steps D inside z seed y hy integral i).old =
      (stage i).fields.arithmetic.restrictScalars (ZMod p) := by
  simp only [chainRound,ChainStalkRound.of_finite_ordinary,casesOn_and_value]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorEvaluation
import HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

/-! # Finite labels for every embedding of a divisor residue point

The registered arithmetic functions are all embeddings of one finite residue
field lying on a normal open of the divisor. The coordinate field recovered
from the old affine functions contains the entire image of that residue field.
In particular it contains the full constant field of the old divisor.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricLabel

open Polynomial IntermediateField MixedConstantChoice

variable {k A Ω : Type*} [Field k] [CommRing A] [Algebra k A] [Field Ω] [Algebra k Ω]

/-- One finite quotient of the old divisor that also receives its normalization. -/
structure ClosedProbe (P : Ideal A) [P.IsPrime] (H : A) where
  m : Ideal (A ⧸ P)
  max : m.IsMaximal
  finite : Finite ((A ⧸ P) ⧸ m)
  norm : integralClosure (A ⧸ P) P.ResidueField →+* ((A ⧸ P) ⧸ m)
  restricts : norm.comp (algebraMap (A ⧸ P) _) = Ideal.Quotient.mk m
  branch : Ideal.Quotient.mk m (Ideal.Quotient.mk P H) = 0 ↔ H ∈ P

variable {P : Ideal A} [P.IsPrime] {H : A}

theorem exists_closedProbe [Finite k] [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime] (H : A) :
    Nonempty (ClosedProbe P H) := by
  obtain ⟨M,hM,hf,v,hv,_,hH⟩ := IdealEndpointDivisorEvaluation.exists_divisor_evaluation (k := k) P H
  exact ⟨⟨M,hM,hf,v,hv,hH⟩⟩

abbrev ClosedProbe.Residue (U : ClosedProbe P H) := (A ⧸ P) ⧸ U.m

instance (U : ClosedProbe P H) : Finite U.Residue := U.finite
instance (U : ClosedProbe P H) : U.m.IsMaximal := U.max

def ClosedProbe.quotient (U : ClosedProbe P H) : A →+* U.Residue :=
  (Ideal.Quotient.mk U.m).comp (Ideal.Quotient.mk P)

theorem ClosedProbe.quotient_surjective (U : ClosedProbe P H) : Function.Surjective U.quotient :=
  Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective

/-- Register all conjugates before selecting the new constants. -/
def ClosedProbe.points (U : ClosedProbe P H) (k Ω : Type*) [Field k] [Field Ω]
    [Algebra k A] [Algebra k Ω] : Finset (A →+* Ω) := by
  classical
  let := Ideal.Quotient.field U.m
  have : Module.Finite k U.Residue := inferInstance
  exact Finset.univ.image fun φ : U.Residue →ₐ[k] Ω => φ.toRingHom.comp U.quotient

theorem ClosedProbe.mem_points (U : ClosedProbe P H) (φ : U.Residue →ₐ[k] Ω) :
    φ.toRingHom.comp U.quotient ∈ U.points k Ω := by
  classical
  dsimp [ClosedProbe.points]
  exact Finset.mem_image.mpr ⟨φ,Finset.mem_univ _,rfl⟩

/-- The values of the old affine coordinates generate the complete chosen
residue field after adjoining any coefficient constants. -/
theorem ClosedProbe.coords_eq (U : ClosedProbe P H) (φ : U.Residue →ₐ[k] Ω)
    (Z : Labels A Ω) (K : IntermediateField k Ω) :
    coords Z K {φ.toRingHom.comp U.quotient} = IntermediateField.adjoin K (Set.range φ : Set Ω) := by
  classical
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    obtain ⟨v,hv,hj⟩ := Finset.mem_biUnion.mp hx
    obtain rfl := Finset.mem_singleton.mp hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
    exact IntermediateField.subset_adjoin _ _ ⟨_,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := U.quotient_surjective b
    exact eval_mem Z K (Finset.mem_singleton_self (φ.toRingHom.comp U.quotient)) a

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricLabel

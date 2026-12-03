import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorFraction
import HereditaryAtomicity.AffinePerfection.RelativeAlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The coefficient fields of a specific divisor after scalar extension

For a prime Q of the scalar-extended affine ring, take its contraction P.
The full constant field of κ(P) lies in the normalization of A/P. Inside
κ(Q), adjoin its image to the new constants. Embeddings of this compositum
into a common algebraic closure fix the new constants and prescribe which
conjugate of a normalization point must be used.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorFraction

open IntermediateField Algebra
open scoped TensorProduct

/-- The full constants of the divisor function field lie in the affine normalization. -/
def constantsIntoNormalization (k D L : Type*) [Field k] [CommRing D] [Field L]
    [Algebra k D] [Algebra k L] [Algebra D L] [IsScalarTower k D L] :
    algebraicClosure k L →ₐ[k] integralClosure D L :=
  (algebraicClosure k L).val.codRestrict ((integralClosure D L).restrictScalars k)
    (fun x => (mem_algebraicClosure_iff'.mp x.property).tower_top)

variable {k F A : Type*} [Field k] [Field F] [CommRing A] [Algebra k F] [Algebra k A]
variable (Q : Ideal (F ⊗[k] A)) [Q.IsPrime]

abbrev oldPrime : Ideal A := Q.comap (Algebra.TensorProduct.includeRight.toRingHom : A →+* F ⊗[k] A)

/-- The canonical map of the contracted divisor's function field to the new one. -/
def oldResidue : (oldPrime Q).ResidueField →ₐ[k] Q.ResidueField :=
  Ideal.ResidueField.mapₐ _ _ Algebra.TensorProduct.includeRight rfl

/-- Inside the actual residue field, this is the compositum of the final constants
and the old divisor's full constant field. -/
def scalarField : IntermediateField F Q.ResidueField :=
  IntermediateField.adjoin F (Set.range ((oldResidue Q).toRingHom.comp
    (algebraicClosure k (oldPrime Q).ResidueField).val.toRingHom))

/-- Coherent inclusions of the full old constant field into this compositum. -/
def constantsIntoScalarField :
    algebraicClosure k (oldPrime Q).ResidueField →ₐ[k] scalarField Q :=
  ((oldResidue Q).comp (algebraicClosure k (oldPrime Q).ResidueField).val).codRestrict
    ((scalarField Q).restrictScalars k).toSubalgebra
    (fun x => IntermediateField.subset_adjoin F _ ⟨x,rfl⟩)

/-- The compositum is algebraic over the new constants. -/
theorem scalarField_isAlgebraic : Algebra.IsAlgebraic F (scalarField Q) := by
  apply IntermediateField.isAlgebraic_adjoin
  rintro _ ⟨a,rfl⟩
  exact ((mem_algebraicClosure_iff'.mp a.property).map (oldResidue Q)).tower_top

/-- An embedding of the full constants induced on the chosen finite residue point
extends to the whole finite residue field, without moving the new constants. -/
theorem exists_residue_embedding {C T E Ω : Type*} [Field C] [Field T] [Field E] [Field Ω]
    [IsAlgClosed Ω] [Algebra C T] [Algebra C E] [Algebra.IsAlgebraic C E]
    (σ : T →+* Ω) : ∃ ρ : E →+* Ω, ρ.comp (algebraMap C E) = σ.comp (algebraMap C T) := by
  let := (σ.comp (algebraMap C T)).toAlgebra
  let f : E →ₐ[C] Ω := IsAlgClosed.lift
  exact ⟨f.toRingHom,f.comp_algebraMap⟩

/-- The new divisor constants land in the compositum with the registered residue point.
This does not require the old divisor to stay geometrically integral over k. -/
theorem scalarField_mem {Ω : Type*} [Field Ω] [Algebra F Ω]
    (σ : scalarField Q →ₐ[F] Ω) (D : IntermediateField F Ω)
    (hc : ∀ c, σ (constantsIntoScalarField Q c) ∈ D) (x : scalarField Q) : σ x ∈ D := by
  obtain ⟨x,hx⟩ := x
  apply IntermediateField.adjoin_induction F (p := fun x hx => σ ⟨x,hx⟩ ∈ D) _ _ _ _ _ hx
  · rintro _ ⟨c,rfl⟩
    exact hc c
  · intro c
    change σ (algebraMap F (scalarField Q) c) ∈ D
    rw [σ.commutes]
    exact D.algebraMap_mem c
  · intro a b ha hb ha' hb'
    change σ (⟨a,ha⟩ + ⟨b,hb⟩) ∈ D
    rw [map_add]
    exact D.add_mem ha' hb'
  · intro a ha ha'
    change σ (⟨a,ha⟩ : scalarField Q)⁻¹ ∈ D
    rw [map_inv₀]
    exact D.inv_mem ha'
  · intro a b ha hb ha' hb'
    change σ (⟨a,ha⟩ * ⟨b,hb⟩) ∈ D
    rw [map_mul]
    exact D.mul_mem ha' hb'

/-- Extending a normalization evaluation and a compatible embedding of the
divisor constants gives a point of the scalar-extended normal model. -/
def tensorPoint {C T N E : Type*} [Field C] [Field T] [CommRing N] [Field E]
    [Algebra C T] [Algebra C N] (σ : T →+* E) (z : N →+* E)
    (h : z.comp (algebraMap C N) = σ.comp (algebraMap C T)) : T ⊗[C] N →+* E := by
  letI := (σ.comp (algebraMap C T)).toAlgebra
  let σ' : T →ₐ[C] E := ⟨σ,fun _ => rfl⟩
  let z' : N →ₐ[C] E := ⟨z,DFunLike.congr_fun h⟩
  exact (Algebra.TensorProduct.lift σ' z' (fun _ _ => Commute.all _ _)).toRingHom

@[simp] theorem tensorPoint_tmul {C T N E : Type*} [Field C] [Field T] [CommRing N] [Field E]
    [Algebra C T] [Algebra C N] (σ : T →+* E) (z : N →+* E)
    (h : z.comp (algebraMap C N) = σ.comp (algebraMap C T)) (c : T) (a : N) :
    tensorPoint σ z h (c ⊗ₜ[C] a) = σ c * z a := rfl

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorFraction

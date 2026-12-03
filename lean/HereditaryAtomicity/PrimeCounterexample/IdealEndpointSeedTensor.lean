import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedDegree
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # Geometric integrality of the marked seed

After tensoring the seed with a larger field, the same two-coordinate equation
defines it over the larger field. The equivalence carries the original marked
generators to the new marked generators.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed

open Polynomial
open scoped Polynomial TensorProduct

variable (σ k l : Type*) [Field k] [Field l] [Algebra k l]

/-- Polynomial coefficient change, separating the distinguished coordinate. -/
def coefficientTensorEquiv :
    l ⊗[k] ((Parameters σ k)[X]) ≃ₐ[l] (Parameters σ l)[X] :=
  ((Algebra.TensorProduct.congr (AlgEquiv.refl : l ≃ₐ[l] l) (MvPolynomial.optionEquivLeft k σ).symm).trans
    (MvPolynomial.algebraTensorAlgEquiv k l)).trans (MvPolynomial.optionEquivLeft l σ)

@[simp] theorem coefficientTensorEquiv_X :
    coefficientTensorEquiv σ k l (1 ⊗ₜ[k] (X : (Parameters σ k)[X])) = X := by
  simp [coefficientTensorEquiv]

/-- Present a base change after a specified equivalence of coefficient rings. -/
private def tensorRootEquiv {R T S D : Type*} [CommRing R] [CommRing T] [CommRing S]
    [CommRing D] [Algebra R T] [Algebra R S] [Algebra T D] (e : T ⊗[R] S ≃ₐ[T] D)
    (P : S[X]) (Q : D[X]) (h : (P.map (Algebra.TensorProduct.includeRight.toRingHom :
        S →+* T ⊗[R] S)).map e.toRingHom = Q) :
    T ⊗[R] AdjoinRoot P ≃ₐ[T] AdjoinRoot Q :=
  (AdjoinRoot.tensorAlgEquiv (R := R) (T := T) P _ rfl).trans
    (AdjoinRoot.mapAlgEquiv e _ Q (Associated.of_eq h))

private theorem mappedEquation (ℓ b : ℕ) :
    ((equation (Parameters σ k) ℓ b).map (Algebra.TensorProduct.includeRight.toRingHom :
        (Parameters σ k)[X] →+* l ⊗[k] (Parameters σ k)[X])).map
        (coefficientTensorEquiv σ k l).toRingHom = equation (Parameters σ l) ℓ b := by
  let α : (Parameters σ k)[X] →+* l ⊗[k] (Parameters σ k)[X] := Algebra.TensorProduct.includeRight.toRingHom
  let e := coefficientTensorEquiv σ k l
  have hx : e.toRingHom (α X) = X := coefficientTensorEquiv_X σ k l
  change (((equation _ ℓ b).map α).map e.toRingHom) = _
  simp only [equation,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
    map_sub,map_pow,hx]

/-- The scalar extension of the marked seed agrees with the coordinate
algebra, including when the new field is infinite. -/
def seedTensorEquiv (ℓ b : ℕ) : l ⊗[k] Coordinates σ k ℓ b ≃ₐ[l] Coordinates σ l ℓ b :=
  tensorRootEquiv (R := k) (T := l) (S := (Parameters σ k)[X]) (D := (Parameters σ l)[X])
    (coefficientTensorEquiv σ k l) (equation _ ℓ b) (equation _ ℓ b) (mappedEquation σ k l ℓ b)

@[simp] theorem seedTensorEquiv_s (ℓ b : ℕ) :
    seedTensorEquiv σ k l ℓ b (1 ⊗ₜ[k] s (Parameters σ k) ℓ b) = s (Parameters σ l) ℓ b := by
  simp only [seedTensorEquiv,tensorRootEquiv,s,AlgEquiv.trans_apply,AdjoinRoot.tensorAlgEquiv_root,
    AdjoinRoot.coe_mapAlgEquiv,AdjoinRoot.map_root]

@[simp] theorem seedTensorEquiv_t (ℓ b : ℕ) :
    seedTensorEquiv σ k l ℓ b (1 ⊗ₜ[k] t (Parameters σ k) ℓ b) = t (Parameters σ l) ℓ b := by
  simp only [seedTensorEquiv,tensorRootEquiv,t,AlgEquiv.trans_apply,AdjoinRoot.tensorAlgEquiv_of,
    AdjoinRoot.coe_mapAlgEquiv,AdjoinRoot.map_of]
  exact congrArg (AdjoinRoot.of (equation (Parameters σ l) ℓ b)) (coefficientTensorEquiv_X σ k l)

theorem tensor_markedIdeal (ℓ b : ℕ) :
    (markedIdeal (Parameters σ k) ℓ b).map ((seedTensorEquiv σ k l ℓ b).toRingHom.comp
      (Algebra.TensorProduct.includeRight : Coordinates σ k ℓ b →ₐ[k] l ⊗[k] Coordinates σ k ℓ b).toRingHom) =
      markedIdeal (Parameters σ l) ℓ b := by
  simp [markedIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]

theorem seedTensor_domain {ℓ b : ℕ} (hl : 0 < ℓ) (hb : 1 < b) :
    IsDomain (l ⊗[k] Coordinates σ k ℓ b) := by
  let := seed_domain (Parameters σ l) hl hb
  exact (seedTensorEquiv σ k l ℓ b).toRingEquiv.isDomain_iff.mpr inferInstance

theorem seedTensor_normal [Finite σ] {p ℓ a : ℕ} [Fact p.Prime] [CharP l p]
    (hl : 0 < ℓ) (ha : 0 < a) : IsIntegrallyClosed (l ⊗[k] Coordinates σ k ℓ (p ^ a)) := by
  let := (coordinate_normalDomain (σ := σ) (k := l) hl ha).2
  exact IsIntegrallyClosed.of_equiv (seedTensorEquiv σ k l ℓ (p^a)).symm.toRingEquiv

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed

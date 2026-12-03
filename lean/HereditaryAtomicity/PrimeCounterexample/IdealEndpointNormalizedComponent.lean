import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorConstants
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorScalarModels
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorTransfer
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricLabel

/-! # A finite arithmetic label on each component over the final constants

The conjugate of the registered residue point is chosen by extending the
actual inclusion of the old divisor constants in the selected component.
The specialization then tests arbitrary coefficients on the final affine
ring, including the chosen cubic.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorFraction

open Polynomial Algebra IntermediateField IdealEndpointFibreDegrees IdealEndpointGeometricLabel
open scoped TensorProduct

variable {k F A Ω : Type*} [Field k] [Field F] [CommRing A] [Field Ω]
    [Algebra k A] [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
    [IsAlgClosed Ω] [PerfectField k] [Algebra.IsAlgebraic k F] [Algebra.IsAlgebraic F Ω]

set_option maxHeartbeats 1000000 in
/-- The contraction of the chosen component prescribes a registered conjugate of
the finite probe. Irreducibility tested there implies all local divisor conditions
at the given prime of the algebra over the final constants. -/
theorem exists_point_on_component (Q : Ideal (F ⊗[k] A)) [Q.IsPrime] (H : A)
    (U : ClosedProbe (oldPrime Q) H) :
    ∃ ρ : U.Residue →ₐ[k] Ω, let E := IntermediateField.adjoin F (Set.range ρ : Set Ω)
      ∃ s : F ⊗[k] A →+* E,
        (∀ c : F, s (c ⊗ₜ[k] (1:A)) = algebraMap F E c) ∧
        (∀ a : A, (s ((1:F) ⊗ₜ[k] a) : Ω) = ρ (U.quotient a)) ∧
        ∀ (W : F ⊗[k] A) (G : (F ⊗[k] A)[X]) {m n q : ℕ}, 1 < n → G.natDegree < n →
          (m : E) ≠ 0 →
          Irreducible (protectedPolynomial (s ((1:F) ⊗ₜ[k] H)) (s ((1:F) ⊗ₜ[k] H))
            (s W) (G.map s) m n q) →
          ResidueTests (algebraMap (F ⊗[k] A) Q.ResidueField) ((1:F) ⊗ₜ[k] H) W G m n q := by
  let P := oldPrime Q
  let D := A ⧸ P
  let L := P.ResidueField
  let Y := Q.ResidueField
  let N := integralClosure D L
  let C := algebraicClosure k L
  let T := scalarField Q
  let cN := constantsIntoNormalization k D L
  let cT := constantsIntoScalarField Q
  let lY := oldResidue Q
  let alCN : Algebra C N := cN.toRingHom.toAlgebra
  let alCT : Algebra C T := cT.toRingHom.toAlgebra
  let alLY : Algebra L Y := lY.toRingHom.toAlgebra
  let alCY : Algebra C Y := (lY.toRingHom.comp (algebraMap C L)).toAlgebra
  have tCNL : IsScalarTower C N L := .of_algebraMap_eq' rfl
  have tCLY : IsScalarTower C L Y := .of_algebraMap_eq' rfl
  have tCTY : IsScalarTower C T Y := .of_algebraMap_eq' rfl
  have : IsScalarTower k C T := .of_algebraMap_eq' cT.comp_algebraMap.symm
  have : Algebra.IsAlgebraic F T := scalarField_isAlgebraic Q
  have : Algebra.IsAlgebraic k T := .trans k F T
  have : Algebra.IsAlgebraic C T := .tower_top (K := k) C
  have : PerfectField C := Algebra.IsAlgebraic.perfectField k
  have : IsFractionRing N L := integralClosure.isFractionRing_of_finite_extension L L
  have : IsIntegrallyClosed N := IsIntegrallyClosed.of_isIntegrallyClosedIn N L
  have hclosed := IdealEndpointDivisorConstants.full_constants_closed k L
  obtain ⟨hdom,hnormal⟩ := IdealEndpointDivisorConstants.normalDomain C N L T hclosed
  have := hdom
  have := hnormal
  let M := T ⊗[C] N
  let g := (@realization C T N L Y _ _ _ _ _ alCN _ _ tCNL alCT alCY _ tCTY alLY tCLY).toRingHom
  have hg : Function.Injective g := @realization_injective C T N L Y _ _ _ _ _ alCN _ _ tCNL _ alCT alCY _ tCTY alLY tCLY _ _ hclosed
  let aN := (algebraMap D N).comp (Ideal.Quotient.mk P)
  have hg₁ (c : F) : g ((algebraMap F T c) ⊗ₜ[C] (1:N)) =
      algebraMap (F ⊗[k] A) Y (c ⊗ₜ[k] (1:A)) := by
    rw [show g ((algebraMap F T c) ⊗ₜ[C] (1:N)) =
      algebraMap T Y (algebraMap F T c) * lY (algebraMap N L 1) from rfl, map_one,map_one,mul_one]
    exact (IsScalarTower.algebraMap_apply F T Y c).symm.trans (IsScalarTower.algebraMap_apply F (F ⊗[k] A) Y c)
  have hg₂ (a : A) : g ((1:T) ⊗ₜ[C] aN a) =
      algebraMap (F ⊗[k] A) Y ((1:F) ⊗ₜ[k] a) := by
    change algebraMap T Y 1 * lY (algebraMap N L (aN a)) = _
    rw [map_one,one_mul]
    change (oldResidue Q) (algebraMap A L a) = _
    exact Ideal.ResidueField.map_algebraMap P Q _ rfl a
  have hgA (z : F ⊗[k] A) : algebraMap (F ⊗[k] A) Y z ∈ g.range := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact g.range.add_mem hx hy
    | tmul c a =>
      refine ⟨((algebraMap F T c) ⊗ₜ[C] (1:N)) * ((1:T) ⊗ₜ[C] aN a),?_⟩
      rw [map_mul,hg₁,hg₂,←map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  let j := coordinateMap Q g hg hgA
  have hj₁ (c : F) : j (c ⊗ₜ[k] (1:A)) = (algebraMap F T c) ⊗ₜ[C] (1:N) :=
    hg ((realization_coordinateMap Q g hg hgA _).trans (hg₁ c).symm)
  have hj₂ (a : A) : j ((1:F) ⊗ₜ[k] a) = (1:T) ⊗ₜ[C] aN a :=
    hg ((realization_coordinateMap Q g hg hgA _).trans (hg₂ a).symm)
  let := Ideal.Quotient.field U.m
  let ec := U.norm.comp cN.toRingHom
  let := ec.toAlgebra
  have hec (a : k) : ec (algebraMap k C a) = algebraMap k U.Residue a := by
    change U.norm (cN (algebraMap k C a)) = _
    rw [cN.commutes,IsScalarTower.algebraMap_apply k D N]
    exact DFunLike.congr_fun U.restricts (algebraMap k D a)
  have : IsScalarTower k C U.Residue := IsScalarTower.of_algebraMap_eq fun a => (hec a).symm
  have : Algebra.IsAlgebraic C U.Residue := .tower_top (K := k) C
  let σ : T →ₐ[F] Ω := IsAlgClosed.lift
  obtain ⟨r,hr⟩ := exists_residue_embedding (C := C) (E := U.Residue) σ.toRingHom
  let ρ : U.Residue →ₐ[k] Ω := ⟨r,fun a => by
    rw [← hec]
    exact (DFunLike.congr_fun hr (algebraMap k C a)).trans
      ((congrArg σ (cT.commutes a)).trans ((σ.restrictScalars k).commutes a))⟩
  let E := IntermediateField.adjoin F (Set.range ρ : Set Ω)
  have hσ (t : T) : σ t ∈ E := by
    apply scalarField_mem Q σ E _ t
    intro a
    rw [← show r (ec a) = σ (cT a) from DFunLike.congr_fun hr a]
    exact IntermediateField.subset_adjoin _ _ ⟨_,rfl⟩
  let σE := σ.toRingHom.codRestrict E.toSubring hσ
  let rE := r.codRestrict E.toSubring (fun x => IntermediateField.subset_adjoin _ _ ⟨x,rfl⟩)
  let z := rE.comp U.norm
  have hz : z.comp (algebraMap C N) = σE.comp (algebraMap C T) :=
    RingHom.ext fun a => Subtype.ext (DFunLike.congr_fun hr a)
  let v := @tensorPoint C T N E _ _ _ _ alCT alCN σE z hz
  let s := v.comp j
  have hs₁ (c : F) : s (c ⊗ₜ[k] (1:A)) = algebraMap F E c := by
    change v (j _) = _
    rw [hj₁,tensorPoint_tmul,map_one,mul_one]
    exact Subtype.ext (σ.commutes c)
  have hs₂ (a : A) : (s ((1:F) ⊗ₜ[k] a) : Ω) = ρ (U.quotient a) := by
    change (v (j _) : Ω) = _
    rw [hj₂,tensorPoint_tmul,map_one,one_mul]
    exact congrArg r (DFunLike.congr_fun U.restricts (Ideal.Quotient.mk P a))
  refine ⟨ρ,s,hs₁,hs₂,?_⟩
  intro W G m n q hn hG hm hi
  have : PerfectField F := Algebra.IsAlgebraic.perfectField k
  have : PerfectField E := Algebra.IsAlgebraic.perfectField F
  apply residueTests_of_image Q g hg hgA v _ W G hn hG hm _ hi
  intro h
  apply (U.branch).mp
  apply ρ.injective
  change ρ (U.quotient H) = ρ 0
  rw [map_zero,← hs₂]
  exact congrArg Subtype.val h
end HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorFraction

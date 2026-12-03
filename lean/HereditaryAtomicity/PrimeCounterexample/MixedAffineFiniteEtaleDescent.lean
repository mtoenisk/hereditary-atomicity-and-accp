import HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-! # Finite étale maps between fixed affine algebras

The semilinear descent squares for the base and the cover identify their
relative scalar extension. Finite étaleness descends from that extension.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

open scoped TensorProduct

variable {K E A B : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
  [CommRing A] [Algebra K A] [Algebra E A] [IsScalarTower K E A]
  [CommRing B] [Algebra K B] [Algebra E B] [IsScalarTower K E B]
  [Algebra A B] [IsScalarTower K A B] [IsScalarTower E A B]

/-- The affine descent comparison supplies the scalar-extension pushout. -/
theorem fixed_isPushout (ρ : Action K E A) : Algebra.IsPushout K E (fixed ρ) A :=
  ⟨IsBaseChange.of_equiv (baseChangeEquiv ρ).toLinearEquiv (fun x =>
    (comparison_tmul ρ 1 x).trans (one_smul E (x : A)))⟩

/-- Constants extend faithfully flatly from the fixed algebra to the geometric algebra. -/
theorem fixed_faithfullyFlat (ρ : Action K E A) : Module.FaithfullyFlat (fixed ρ) A := by
  have : Algebra.IsPushout K (fixed ρ) E A := (fixed_isPushout ρ).symm
  exact Module.FaithfullyFlat.of_linearEquiv (fixed ρ) ((fixed ρ) ⊗[K] E)
    (Algebra.IsPushout.equiv K (fixed ρ) E A).symm.toLinearEquiv

variable (ρ : Action K E A) (δ : Action K E B)
variable (h : ∀ σ a, δ.act σ (algebraMap A B a) = algebraMap A B (ρ.act σ a))

/-- The equivariant structural map restricts to the fixed algebras. -/
def fixedStructureMap : fixed ρ →ₐ[K] fixed δ where
  toFun a := ⟨algebraMap A B a, fun σ => (h σ a).trans (congrArg (algebraMap A B) (a.property σ))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul (algebraMap A B) a.val b.val)
  map_add' a b := Subtype.ext (map_add (algebraMap A B) a.val b.val)
  commutes' k := Subtype.ext (IsScalarTower.algebraMap_apply K A B k).symm

/-- The structural algebra of a descended cover over its descended base. -/
abbrev fixedAlgebra : Algebra (fixed ρ) (fixed δ) := (fixedStructureMap ρ δ h).toRingHom.toAlgebra

/-- The relative map on fixed algebras is finite étale whenever the geometric map is. -/
theorem fixed_finite_etale [Module.Finite A B] [Algebra.Etale A B] :
    letI := fixedAlgebra ρ δ h
    Module.Finite (fixed ρ) (fixed δ) ∧ Algebra.Etale (fixed ρ) (fixed δ) := by
  let := fixedAlgebra ρ δ h
  let : Algebra (fixed ρ) B := ((algebraMap A B).comp (fixed ρ).val.toRingHom).toAlgebra
  have : @IsScalarTower (fixed ρ) A B Algebra.toSMul Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : @IsScalarTower (fixed ρ) (fixed δ) B Algebra.toSMul Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : @IsScalarTower K (fixed ρ) (fixed δ) Algebra.toSMul Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq (fun k =>
    ((fixedStructureMap ρ δ h).commutes k).symm)
  have : @IsScalarTower K (fixed ρ) B Algebra.toSMul Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq (fun k =>
    IsScalarTower.algebraMap_apply K A B k)
  have : Algebra.IsPushout K (fixed ρ) E A := (fixed_isPushout ρ).symm
  have hrel : Algebra.IsPushout (fixed ρ) (fixed δ) A B :=
    (Algebra.IsPushout.comp_iff K (fixed ρ) E A).mp (fixed_isPushout δ).symm
  have : Algebra.IsPushout (fixed ρ) A (fixed δ) B := hrel.symm
  let e := Algebra.IsPushout.equiv (fixed ρ) A (fixed δ) B
  have : Module.FaithfullyFlat (fixed ρ) A := fixed_faithfullyFlat ρ
  have : Module.Finite A (A ⊗[fixed ρ] fixed δ) := Module.Finite.equiv e.symm.toLinearEquiv
  have : Algebra.Etale A (A ⊗[fixed ρ] fixed δ) := Algebra.Etale.of_equiv e.symm
  exact ⟨Module.Finite.of_finite_tensorProduct_of_faithfullyFlat A,
    Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat A⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

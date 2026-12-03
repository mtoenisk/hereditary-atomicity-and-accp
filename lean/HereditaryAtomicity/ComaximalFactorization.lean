import HereditaryAtomicity.DVRBase.ComponentClasses
import HereditaryAtomicity.ComaximalFactorConstruction
import HereditaryAtomicity.ZeroDimensionalPicard
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Comaximal factors represent every dimension-one Picard class

An invertible integral ideal becomes a free rank-one module after base change
by its own quotient. Lifting a generator gives I=(a)+I²; the actual integral
complement (a)I⁻¹ then proves CF. No Noetherian, reduced quotient, finite
character or principal-power assumption is used.
-/
noncomputable section
namespace HereditaryAtomicity
open scoped nonZeroDivisors TensorProduct
variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- The actual invertible fractional image gives an invertible ideal module. -/
theorem moduleInvertible_of_fractionalIdeal_isUnit (I : Ideal R)
    (hI : IsUnit (I : FractionalIdeal R⁰ (FractionRing R))) : Module.Invertible R I := by
  let J : Submodule R (FractionRing R) := (I : FractionalIdeal R⁰ (FractionRing R))
  have hJ : IsUnit J := hI.map (FractionalIdeal.coeSubmoduleHom R⁰ (FractionRing R))
  let e : I ≃ₗ[R] (hJ.unit : Submodule R (FractionRing R)) :=
    (Submodule.equivMapOfInjective (Algebra.linearMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R)) I).trans
      (LinearEquiv.ofEq _ _ hJ.unit_spec.symm)
  exact Module.Invertible.congr e.symm

omit [IsDomain R] in
/-- A rank-one generator after quotient base change lifts to a generator modulo I². -/
theorem exists_generator_mod_square (I : Ideal R) [Module.Invertible R I]
    [Module.Free (R ⧸ I) ((R ⧸ I) ⊗[R] I)] :
    ∃ a : R, I = Ideal.span {a} ⊔ I * I := by
  let A := R ⧸ I
  let M := A ⊗[R] I
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp
    (inferInstance : Module.Free A M)
  let z : M := e.symm 1
  let Q := I ⧸ (I • (⊤ : Submodule R I))
  let f : M ≃ₗ[R] Q := TensorProduct.quotTensorEquivQuotSMul I I
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (I • (⊤ : Submodule R I)) (f z)
  have hf (b : I) : f ((1 : A) ⊗ₜ[R] b) = Submodule.Quotient.mk b := by
    exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I b
  have hz : z = (1 : A) ⊗ₜ[R] a := by
    apply f.injective
    exact ha.symm.trans (hf a).symm
  refine ⟨a.val, le_antisymm ?_ (sup_le (Ideal.span_le.mpr ?_) Ideal.mul_le_left)⟩
  · intro x hx
    let x' : I := ⟨x, hx⟩
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e ((1 : A) ⊗ₜ[R] x'))
    have ht : (1 : A) ⊗ₜ[R] x' = (Ideal.Quotient.mk I r) • z := by
      apply e.injective
      simp only [map_smul, z, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, hr]
    have ht' : (1 : A) ⊗ₜ[R] x' = (1 : A) ⊗ₜ[R] (r • a) := by
      rw [ht, hz]
      simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      congr 1
    have hq : (Submodule.Quotient.mk x' : Q) = Submodule.Quotient.mk (r • a) := by
      exact (hf x').symm.trans ((congrArg f ht').trans (hf (r • a)))
    have hmem : x' - r • a ∈ I • (⊤ : Submodule R I) :=
      (Submodule.Quotient.eq _).mp hq
    have hmem' : x - r * a.val ∈ I * I := by
      exact (Submodule.mem_smul_top_iff I I (x' - r • a)).mp hmem
    exact Submodule.mem_sup.mpr ⟨r * a.val, Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)),
      x - r * a.val, hmem', by ring⟩
  · intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact a.property


/-- Every actual ideal class admits an invertible integral representative. -/
theorem exists_integral_ideal_class (x : ClassGroup R) :
    ∃ (I : Ideal R) (hI : IsUnit (I : FractionalIdeal R⁰ (FractionRing R))),
      x = DVRBase.invertibleIdealClass I hI := by
  refine ClassGroup.induction (FractionRing R) ?_ x
  intro J
  let I : Ideal R := (J : FractionalIdeal R⁰ (FractionRing R)).num
  have hI : IsUnit (I : FractionalIdeal R⁰ (FractionRing R)) :=
    FractionalIdeal.isUnit_num.mpr J.isUnit
  refine ⟨I, hI, ?_⟩
  apply ClassGroup.mk_eq_mk.mpr
  have hd : algebraMap R (FractionRing R) (J : FractionalIdeal R⁰ (FractionRing R)).den ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (J : FractionalIdeal R⁰ (FractionRing R)).den.property
  refine ⟨Units.mk0 _ hd, ?_⟩
  apply Units.ext
  rw [Units.val_mul, coe_toPrincipalIdeal, IsUnit.unit_spec, mul_comm]
  exact FractionalIdeal.den_mul_self_eq_num' R⁰ (FractionRing R) J


/-- CF: every invertible integral ideal of a domain of dimension at most one
is itself a comaximal factor of a nonzero principal ideal. -/
theorem exists_isComaximalFactor_of_invertible [Ring.KrullDimLE 1 R]
    (I : Ideal R) (hI : IsUnit (I : FractionalIdeal R⁰ (FractionRing R))) :
    ∃ a : R, a ≠ 0 ∧ DVRBase.IsComaximalFactor a I := by
  classical
  by_cases htop : I = ⊤
  · subst I
    exact ⟨1, one_ne_zero, ⊤, by simp, by simp⟩
  let : Module.Invertible R I := moduleInvertible_of_fractionalIdeal_isUnit I hI
  let : Ring.KrullDimLE 0 (R ⧸ I) := dimension_zero_quotient_of_nonzero_ideal I
    (FractionalIdeal.coeIdeal_ne_zero.mp hI.ne_zero)
  let : Module.Free (R ⧸ I) ((R ⧸ I) ⊗[R] I) :=
    invertible_free_of_dimension_zero (R ⧸ I) ((R ⧸ I) ⊗[R] I)
  obtain ⟨a, hgen⟩ := exists_generator_mod_square I
  exact ⟨a, exists_comaximal_complement_of_generator I hI a hgen htop⟩

/-- The subgroup defined by genuine comaximal factors is the whole ideal
class group for every domain of dimension at most one. -/
theorem comaximalFactorClassGroup_eq_top [Ring.KrullDimLE 1 R] :
    DVRBase.comaximalFactorClassGroup (R := R) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨I, hI, rfl⟩ := exists_integral_ideal_class x
  obtain ⟨a, ha, hcomp⟩ := exists_isComaximalFactor_of_invertible I hI
  apply Subgroup.subset_closure
  exact ⟨a, ha, I, hcomp, rfl⟩

end HereditaryAtomicity

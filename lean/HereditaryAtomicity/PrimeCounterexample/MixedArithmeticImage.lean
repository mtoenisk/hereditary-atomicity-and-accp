import HereditaryAtomicity.PrimeCounterexample.MixedCommonOrdinaryModel
import HereditaryAtomicity.PrimeCounterexample.StepanovSeparableChart

/-!
# The selected arithmetic stage remains a geometric domain

The selected four coefficients live in an intermediate finite constant
field. The old geometric domain gives a domain at that intermediate
field. The normal open then controls the actual arithmetic successor and
its tensor with all constants via old-ring-linear affine equivalences.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonImage

open MixedOrdinarySuccessor OrdinaryPresentation IsDedekindDomain
open scoped TensorProduct Polynomial WithZero

/-- An intermediate change of constants of an old geometric domain is
already a domain, by the inclusion into its further change of constants. -/
theorem intermediate_domain (k l Ω A : Type*) [Field k] [Field l] [Field Ω]
    [Algebra k l] [Algebra k Ω] [Algebra l Ω] [IsScalarTower k l Ω]
    [CommRing A] [Algebra k A] [IsDomain (Ω ⊗[k] A)] : IsDomain (l ⊗[k] A) := by
  let e := Algebra.TensorProduct.cancelBaseChange k l Ω Ω A
  have : IsDomain (Ω ⊗[l] (l ⊗[k] A)) := e.injective.isDomain _
  let f : (l ⊗[k] A) →ₐ[l] Ω ⊗[l] (l ⊗[k] A) := Algebra.TensorProduct.includeRight
  have hf : Function.Injective f := Algebra.TensorProduct.includeRight_injective (algebraMap l Ω).injective
  exact hf.isDomain f.toRingHom

variable (l Ω : Type*) [Field l] [Field Ω] {U : Type*} [Field U]
    [Algebra l Ω] [Algebra Ω U] [Algebra l U] [IsScalarTower l Ω U]

/-- Natural map of the intermediate arithmetic image into the geometric image. -/
def intermediateMap (A : Subring U) : Stage l A →ₐ[l] (Stage Ω A).restrictScalars l :=
  Subalgebra.inclusion (Algebra.adjoin_le Algebra.subset_adjoin)

@[instance_reducible] def intermediateAlgebra (A : Subring U) : Algebra (Stage l A) (Stage Ω A) :=
  (intermediateMap l Ω A).toRingHom.toAlgebra

theorem intermediateTower (A : Subring U) :
    letI := intermediateAlgebra l Ω A
    IsScalarTower l (Stage l A) (Stage Ω A) := by
  let := intermediateAlgebra l Ω A
  apply IsScalarTower.of_algebraMap_eq
  intro a
  exact Subtype.ext rfl

/-- The factor coordinates over the intermediate arithmetic image generate
exactly the selected arithmetic subring in the scheduler. -/
theorem arithmetic_coordinates (A : Subring U) (X : Set U) :
    (Algebra.adjoin (Stage l A) X).toSubring =
      Subring.closure (((A : Set U) ∪ Set.range (algebraMap l U)) ∪ X) := by
  have hr : Set.range (algebraMap (Stage l A) U) = (Stage l A : Set U) := Subtype.range_coe
  rw [Algebra.adjoin_eq_ring_closure,hr,Subring.closure_union,Subring.closure_union]
  have hG : Subring.closure (Stage l A : Set U) = (Stage l A).toSubring :=
    Subring.closure_eq (Stage l A).toSubring
  rw [hG,Algebra.adjoin_eq_ring_closure,Set.union_comm (A : Set U)]

/-- The selected arithmetic ring contains the full intermediate coefficient
image as soon as it contains the old ring and the new constants. -/
theorem intermediate_le_next (A R : Subring U) [Algebra l R] [IsScalarTower l R U] (h : A ≤ R) :
    (Stage l A).toSubring ≤ R := by
  rw [Algebra.adjoin_eq_ring_closure,Subring.closure_le]
  refine Set.union_subset ?_ h
  rintro _ ⟨a,rfl⟩
  rw [IsScalarTower.algebraMap_apply l R U]
  exact (algebraMap l R a).property

@[instance_reducible] def intermediateNextAlgebra (A R : Subring U) [Algebra l R] [IsScalarTower l R U]
    (h : A ≤ R) : Algebra (Stage l A) R := (Subring.inclusion (intermediate_le_next l A R h)).toAlgebra

theorem intermediateNextFacts (A R : Subring U) [Algebra l R] [IsScalarTower l R U] (h : A ≤ R) :
    letI := intermediateNextAlgebra l A R h
    IsScalarTower l (Stage l A) R ∧ FaithfulSMul (Stage l A) R ∧
      ∀ a : Stage l A, (algebraMap (Stage l A) R a : U) = a := by
  let := intermediateNextAlgebra l A R h
  refine ⟨IsScalarTower.of_algebraMap_eq fun a => Subtype.ext
    (IsScalarTower.algebraMap_apply l R U a).symm, ?_, fun _ => rfl⟩
  exact (faithfulSMul_iff_algebraMap_injective ..).mpr (Subring.inclusion_injective _)

variable (k : Type*) [Field k] [Algebra k l] [Algebra k Ω] [Algebra k U]
    [IsScalarTower k l Ω] [IsScalarTower k l U] [IsScalarTower k Ω U]
    [Algebra.IsIntegral k l] [Algebra.IsIntegral k Ω] [Algebra.IsIntegral l Ω]

attribute [local instance] FractionRing.liftAlgebra in
/-- At actual selected coefficients, old geometric integrality and the
normal open force geometric integrality of the next literal arithmetic
subring, as well as its own normality and the relative fraction degree. -/
theorem selected_tensor {τ K V : Type*} [Fintype τ] (A R : Subring U)
    [Algebra k A] [IsScalarTower k A U] [IsDomain (Ω ⊗[k] A)]
    [Algebra (Stage l A) (Stage Ω A)] [IsScalarTower l (Stage l A) (Stage Ω A)]
    (hg : ∀ a : Stage l A, (algebraMap (Stage l A) (Stage Ω A) a : U) = a)
    [Algebra (Stage l A) R] [FaithfulSMul (Stage l A) R] [Algebra l R]
    [IsScalarTower l (Stage l A) R] [IsScalarTower l R U]
    (hRmap : ∀ a : Stage l A, (algebraMap (Stage l A) R a : U) = a)
    [Field K] [Algebra (Stage Ω A) K] [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]
    {p : ℕ} (hp : p.Prime) [CharP (FractionRing (Stage l A)) p]
    (D : Data (Stage l A) τ) (ha : D.Admissible p) (he : D.e ≠ 0) (c : Fin 4 → l)
    (v : HeightOneSpectrum V)
    (hn : (D.map (algebraMap (Stage l A) (Stage Ω A))).NormalStep (K := K) v (algebraMap l Ω ∘ c))
    (x y : U) (hxy : x*y = (D.e : U)) (hrel : x^D.m+y^D.n+(D.tail c).aeval y =
      ((D.b^D.N : Stage l A) : U))
    (hR : R = Subring.closure (((A : Set U) ∪ Set.range (algebraMap l U)) ∪ {x,y})) :
    IsDomain (Ω ⊗[l] R) ∧ IsIntegrallyClosed (Ω ⊗[l] R) ∧ IsIntegrallyClosed R ∧
      Module.Finite (Stage l A) R ∧ Module.Free (Stage l A) R ∧
      Module.finrank (FractionRing (Stage l A)) (FractionRing R) = D.m+D.n ∧
      Algebra.IsSeparable (FractionRing (Stage l A)) (FractionRing R) := by
  let : IsDomain (l ⊗[k] A) := intermediate_domain k l Ω A
  let : Algebra.IsPushout l Ω (Stage l A) (Stage Ω A) := isPushout_after_field Ω l A k hg
  obtain ⟨step,hdom,hnorm⟩ := D.arithmeticStep_of_geometric (Ω := Ω) v c hn ha he
  obtain ⟨e,hx,hy⟩ := step.realization x y hxy hrel
  have hT : (Algebra.adjoin (Stage l A) ({x,y} : Set U)).toSubring = R := by
    rw [hR]
    exact arithmetic_coordinates l A _
  let E := e.toRingEquiv.trans (RingEquiv.subringCongr hT)
  let η : D.Next c ≃ₐ[Stage l A] R := AlgEquiv.ofRingEquiv (f := E) fun a =>
    Subtype.ext ((congrArg Subtype.val (e.commutes a)).trans (hRmap a).symm)
  let comp := Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω) (η.restrictScalars l)
  have hRdom : IsDomain (Ω ⊗[l] R) := comp.symm.injective.isDomain _
  have hRnormal : IsIntegrallyClosed (Ω ⊗[l] R) := IsIntegrallyClosed.of_equiv
    (R := Ω ⊗[l] D.Next c) comp.toRingEquiv
  let := step.normal
  let := step.free
  let := step.finite
  have hfin : Module.Finite (Stage l A) R := Module.Finite.equiv η.toLinearEquiv
  have hr : Module.finrank (Stage l A) R = D.m+D.n := η.toLinearEquiv.finrank_eq.symm.trans step.rank
  exact ⟨hRdom,hRnormal,IsIntegrallyClosed.of_equiv (R := D.Next c) η.toRingEquiv,hfin,
    Module.Free.of_equiv η.toLinearEquiv,
    Data.fraction_separable_and_degree (A := Stage l A) (B := R) hp hr ha.prime ha.ne_char⟩

attribute [local instance] FractionRing.liftAlgebra in
/-- Finite separable constant extension gives a finite separable extension
of the old affine fraction field, including when its degree equals the
positive characteristic. -/
theorem fraction_constant_change (k l A B : Type*) [Field k] [Field l] [Algebra k l]
    [FiniteDimensional k l] [Algebra.IsSeparable k l] [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra k A] [Algebra k B] [Algebra l B] [Algebra A B]
    [FaithfulSMul A B] [IsScalarTower k A B] [IsScalarTower k l B] [Algebra.IsPushout k l A B] :
    Module.Finite A B ∧ Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
  have : Algebra.IsPushout k A l B := Algebra.IsPushout.symm inferInstance
  let e := Algebra.IsPushout.equiv k A l B
  have hf : Module.Finite A B := Module.Finite.equiv e.toLinearEquiv
  have : Algebra.FormallyUnramified k l := Algebra.FormallyUnramified.of_isSeparable k l
  have : Algebra.FormallyUnramified A B := Algebra.FormallyUnramified.of_equiv e
  exact ⟨hf,(StepanovSeparableChart.generic_finite_separable A B (FractionRing A) (FractionRing B)).2⟩

attribute [local instance] FractionRing.liftAlgebra in
/-- Compose the arithmetic constant step and its selected ordinary
successor. The resulting separability is between the fraction fields
of the actual arithmetic stages before and after the combined move. -/
theorem adjacent_arithmetic_separable
    (k l A B R : Type*) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l] [Algebra.IsSeparable k l]
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k B] [Algebra l B] [Algebra A B] [FaithfulSMul A B]
    [IsScalarTower k A B] [IsScalarTower k l B] [Algebra.IsPushout k l A B]
    [Algebra B R] [FaithfulSMul B R] [Algebra A R] [FaithfulSMul A R] [IsScalarTower A B R]
    (hr : Algebra.IsSeparable (FractionRing B) (FractionRing R)) :
    Algebra.IsSeparable (FractionRing A) (FractionRing R) := by
  have := (fraction_constant_change k l A B).2
  exact .trans (FractionRing A) (FractionRing B) (FractionRing R)

end HereditaryAtomicity.PrimeCounterexample.MixedCommonImage

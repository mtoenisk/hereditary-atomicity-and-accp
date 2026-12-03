import HereditaryAtomicity.PrimeCounterexample.MixedGeometricSubgroup
import HereditaryAtomicity.PrimeCounterexample.MixedOrderedRootIntegral

/-! # Geometric monodromy from joint arithmetic monodromy and geometric inertia

All the maps in the normal-subgroup argument are realized on the roots in
one algebraically closed overfield. An embedding of each splitting field
identifies its joint action with the action on those same roots.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedVerticalGroupTransfer

open Polynomial MixedJointSymmetric
open scoped Polynomial

variable {k Ω I : Type*} [Field k] [Field Ω] [Algebra k Ω] [Fintype I]

private def ambient (F : I → k[X]) : (Ω ≃ₐ[k] Ω) →* ∀ i, Equiv.Perm ((F i).rootSet Ω) :=
  MonoidHom.pi fun i => MulAction.toPermHom _ ((F i).rootSet Ω)

section Compare

variable (F : I → k[X]) (hn : ∀ i, F i ≠ 0)
variable [Algebra (JointField F) Ω] [IsScalarTower k (JointField F) Ω]

private def sheets (i : I) : (F i).rootSet (JointField F) ≃ (F i).rootSet Ω :=
  MixedOrderedRootAlgebra.rootsAlong
    ((SplittingField.splits (∏ j, F j)).of_dvd
      (map_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hn j))
      ((map_dvd_map' _).mpr (Finset.dvd_prod_of_mem F (Finset.mem_univ i))))
    (IsScalarTower.toAlgHom k (JointField F) Ω)

private theorem commute (g : Ω ≃ₐ[k] Ω) (i : I) :
    (ambient F g) i =
      (sheets (Ω := Ω) F hn i).permCongr ((jointAction F (g.restrictNormal (JointField F))) i) := by
  ext x
  obtain ⟨z,rfl⟩ := (sheets (Ω := Ω) F hn i).surjective x
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact (g.restrictNormal_commutes (JointField F) (z : JointField F)).symm

end Compare

/-- Surjectivity of the labelled joint action is unchanged upon realizing
its roots in an algebraic closure. -/
theorem ambient_surjective_iff [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
    (F : I → k[X]) (hn : ∀ i, F i ≠ 0) :
    Function.Surjective (ambient (Ω := Ω) F) ↔ Function.Surjective (jointAction F) := by
  let : IsAlgClosure k Ω := ⟨inferInstance,inferInstance⟩
  let j : JointField F →ₐ[k] Ω := IsAlgClosed.lift
  let := j.toRingHom.toAlgebra
  let : IsScalarTower k (JointField F) Ω := IsScalarTower.of_algebraMap_eq
    (R := k) (S := JointField F) (A := Ω) fun a => (j.commutes a).symm
  let b := sheets (Ω := Ω) F hn
  constructor
  · intro h t
    obtain ⟨g,hg⟩ := h (fun i => (b i).permCongr (t i))
    refine ⟨g.restrictNormal _, funext fun i => (b i).permCongr.injective ?_⟩
    exact (commute F hn g i).symm.trans (congrFun hg i)
  · intro h t
    obtain ⟨s,hs⟩ := h (fun i => (b i).permCongr.symm (t i))
    obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective Ω s
    refine ⟨g, funext fun i => ?_⟩
    rw [commute F hn g i]
    change (b i).permCongr ((jointAction F ((AlgEquiv.restrictNormalHom (JointField F)) g)) i) = _
    rw [hg,hs,Equiv.apply_symm_apply]

private theorem isSwap_congr {U V : Type*} [DecidableEq U] [DecidableEq V] (b : U ≃ V)
    {s : Equiv.Perm U} (hs : s.IsSwap) : (b.permCongr s).IsSwap := by
  obtain ⟨x,y,hxy,rfl⟩ := hs
  refine ⟨b x,b y,b.injective.ne hxy,?_⟩
  ext z
  obtain ⟨u,rfl⟩ := b.surjective z
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  exact b.injective.map_swap x y u

open Classical in
/-- For a normal enlargement B of the coefficient field within an algebraic
closure, geometric isolated swaps and full arithmetic monodromy yield full
joint monodromy in the actual splitting field over B. -/
theorem geometric_surjective_of_swaps [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
    (B : IntermediateField k Ω) [Normal k B] (F : I → k[X]) (hn : ∀ i, F i ≠ 0)
    (hall : Function.Surjective (jointAction F)) :
    let P (i : I) := (F i).map (algebraMap k B)
    let E := JointField P
    (∀ i, ∃ t : E ≃ₐ[B] E,
      (MulAction.toPermHom (E ≃ₐ[B] E) ((P i).rootSet E) t).IsSwap ∧
      ∀ j ≠ i, MulAction.toPermHom (E ≃ₐ[B] E) ((P j).rootSet E) t = 1) →
      Function.Surjective (jointAction P) := by
  classical
  intro P E hs
  let : Algebra.IsAlgebraic B Ω := Algebra.IsAlgebraic.tower_top (K := k) B
  let : IsAlgClosure B Ω := ⟨inferInstance,inferInstance⟩
  have hn' (i : I) : P i ≠ 0 := map_ne_zero (hn i)
  let eqv (i : I) : (P i).rootSet Ω ≃ (F i).rootSet Ω :=
    Equiv.subtypeEquivRight (fun y => Set.ext_iff.mp (rootSet_map Ω B (F i)) y)
  have compat (t : Ω ≃ₐ[B] Ω) (i : I) :
      ambient F (t.restrictScalars k) i = (eqv i).permCongr (ambient P t i) := by
    ext y
    obtain ⟨x,rfl⟩ := (eqv i).surjective y
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  have hgeo : Function.Surjective (fun t : Ω ≃ₐ[B] Ω => ambient F (t.restrictScalars k)) := by
    apply MixedGeometricSubgroup.surjective_over_normal_constants B (ambient F)
      ((ambient_surjective_iff F hn).mpr hall)
    intro i
    obtain ⟨s,hs,hfix⟩ := hs i
    let j : E →ₐ[B] Ω := IsAlgClosed.lift
    let := j.toRingHom.toAlgebra
    let : IsScalarTower B E Ω := IsScalarTower.of_algebraMap_eq
      (R := B) (S := E) (A := Ω) fun a => (j.commutes a).symm
    obtain ⟨t,ht⟩ := AlgEquiv.restrictNormalHom_surjective Ω s
    let b := sheets (Ω := Ω) P hn'
    have hact (l : I) : ambient F (t.restrictScalars k) l =
        (eqv l).permCongr ((b l).permCongr (jointAction P s l)) := by
      rw [compat,commute P hn' t l]
      change (eqv l).permCongr ((b l).permCongr (jointAction P ((AlgEquiv.restrictNormalHom E) t) l)) = _
      rw [ht]
    refine ⟨t,_,isSwap_congr (eqv i) (isSwap_congr (b i) hs), funext fun l => ?_⟩
    by_cases hli : l = i
    · subst l
      rw [Pi.mulSingle_eq_same]
      exact hact i
    · rw [Pi.mulSingle_eq_of_ne hli,hact,show jointAction P s l = 1 from hfix l hli]
      ext x
      simp
  apply (ambient_surjective_iff (Ω := Ω) P hn').mp
  intro t
  obtain ⟨g,hg⟩ := hgeo (fun i => (eqv i).permCongr (t i))
  refine ⟨g,funext fun i => (eqv i).permCongr.injective ?_⟩
  exact (compat g i).symm.trans (congrFun hg i)

end HereditaryAtomicity.PrimeCounterexample.MixedVerticalGroupTransfer

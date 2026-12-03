import HereditaryAtomicity.PrimeCounterexample.MixedTangentInertia

/-! # Transpositions in the splitting field of a transverse parameter line

Specialization at the origin of a polynomial parameter line isolates the
permutation of the marked factor on the actual field roots. -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedTangentInertia

open Polynomial
open scoped Polynomial
attribute [local instance] scalarComm

section JointSplitting
variable {R L : Type*} [CommRing R] [Field L] [Algebra R L]
local notation "S" => integralClosure R L

/-- The integral roots and field roots of a split monic family are the
same sheets with the same action. -/
private noncomputable def integralRootEquiv (f : R[X]) (hm : f.Monic)
    (hs : (f.map (algebraMap R S)).Splits) : f.rootSet S ≃ f.rootSet L := by
  let ι := IsScalarTower.toAlgHom R S L
  have h := hs.image_rootSet_of_map_ne_zero ι (hm.map _).ne_zero
  let g (x : f.rootSet S) : f.rootSet L := ⟨ι x.val, h ▸ ⟨x.val, x.property, rfl⟩⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro a b he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : f.rootSet L => (z : L)) he))
  · intro b
    have hb : (b : L) ∈ ι '' f.rootSet S := by rw [h]; exact b.property
    obtain ⟨a,ha,he⟩ := hb
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩

open Classical in
private theorem isSwap_of_equivariant {A B H : Type*} [Group H] [MulAction H A] [MulAction H B]
    [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (σ : H) (he : ∀ x, e (σ • x) = σ • e x)
    (h : (MulAction.toPermHom H A σ).IsSwap) : (MulAction.toPermHom H B σ).IsSwap := by
  obtain ⟨a,b,hab,hs⟩ := h
  refine ⟨e a,e b, e.injective.ne hab, ?_⟩
  ext x
  obtain ⟨z,rfl⟩ := e.surjective x
  change σ • e z = _
  rw [← he, ← e.injective.map_swap a b z]
  exact congrArg e (Equiv.congr_fun hs z)

end JointSplitting

section Line

variable {k F L I : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k[X] F]
  [IsFractionRing k[X] F] [Field L] [Algebra F L] [Algebra k[X] L] [IsScalarTower k[X] F L] [Fintype I]

/-- The degree-one prime cut out by a specified value of the parameter. -/
private noncomputable abbrev parameterIdeal (t : k) := (Ideal.span {X - C t} : Ideal k[X])

private instance parameterMaximal (t : k) : (parameterIdeal t).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C t)

private instance parameterPerfect (t : k) : PerfectField (parameterIdeal t).ResidueField :=
  PerfectField.of_ringEquiv ((quotientSpanXSubCAlgEquiv t).symm.toRingEquiv.trans
    (RingEquiv.ofBijective _ (parameterIdeal t).bijective_algebraMap_quotient_residueField))

open Classical in
/-- A transverse collision at the chosen parameter of an actual polynomial parameter
line acts on the roots in the joint splitting field by a transposition on
the chosen component and the identity on every other component. -/
theorem exists_isolated_transposition_at_parameter (P : I → k[X][X]) (hm : ∀ j, (P j).Monic)
    [IsSplittingField F L (∏ j, (P j).map (algebraMap k[X] F))]
    (hsep : (∏ j, (P j).map (algebraMap k[X] F)).Separable)
    (i : I) (a t : k) (ht : Associated ((P i).eval (C a)) (X - C t))
    (hd : ((P i).map (evalRingHom t)).rootMultiplicity a = 2)
    (hsimple : ∀ x ≠ a, ((P i).map (evalRingHom t)).rootMultiplicity x ≤ 1)
    (hothers : ∀ j ≠ i, ((P j).map (evalRingHom t)).Separable) :
    ∃ σ : L ≃ₐ[F] L, (MulAction.toPermHom (L ≃ₐ[F] L) ((P i).rootSet L) σ).IsSwap ∧
      ∀ j ≠ i, MulAction.toPermHom (L ≃ₐ[F] L) ((P j).rootSet L) σ = 1 := by
  classical
  let : FiniteDimensional F L := IsSplittingField.finiteDimensional L (∏ j, (P j).map (algebraMap k[X] F))
  let : IsGalois F L := IsGalois.of_separable_splitting_field hsep
  let T := integralClosure k[X] L
  let : Module.IsTorsionFree k[X] L := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq k[X] F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective k[X] F))
  let : Module.IsTorsionFree k[X] T := IsIntegralClosure.isTorsionFree k[X] L
  obtain ⟨Q,hQ⟩ := Classical.choice (Ideal.nonempty_primesOver (S := T) (parameterIdeal t))
  let : Q.IsPrime := hQ.1
  let : Q.LiesOver (parameterIdeal t) := hQ.2
  let ρ : k →+* (T ⧸ Q) := (algebraMap k[X] (T ⧸ Q)).comp C
  have hx : algebraMap k[X] (T ⧸ Q) X = ρ t := by
    apply sub_eq_zero.mp
    change algebraMap k[X] (T ⧸ Q) X - algebraMap k[X] (T ⧸ Q) (C t) = 0
    rw [← map_sub]
    change Ideal.Quotient.mk Q (algebraMap k[X] T (X - C t)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change X - C t ∈ Q.under k[X]
    rw [← Q.over_def (parameterIdeal t)]
    exact Ideal.subset_span (Set.mem_singleton _)
  have he : ρ.comp (evalRingHom t) = algebraMap k[X] (T ⧸ Q) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [ρ]
    · simpa using hx.symm
  let g (j : I) := (P j).map (evalRingHom t)
  have hred (j : I) : (g j).map ρ = (P j).map (algebraMap k[X] (T ⧸ Q)) := by
    dsimp only [g]
    rw [Polynomial.map_map, he]
  let b := algebraMap k[X] T (C a)
  have hb : Ideal.Quotient.mk Q b = ρ a := rfl
  have htrans : (parameterIdeal t).map (algebraMap k[X] T) ≤ Ideal.span {((P i).map (algebraMap k[X] T)).eval b} := by
    rw [parameterIdeal, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton,
      show b = algebraMap k[X] T (C a) from rfl, eval_map_apply]
    exact map_dvd _ ht.dvd
  have hdeg : ((P i).map (algebraMap k[X] (T ⧸ Q))).rootMultiplicity (Ideal.Quotient.mk Q b) = 2 := by
    rw [← hred i, hb, ← eq_rootMultiplicity_map ρ.injective]
    exact hd
  have hsingle (x : T ⧸ Q) (hxa : x ≠ Ideal.Quotient.mk Q b) :
      ((P i).map (algebraMap k[X] (T ⧸ Q))).rootMultiplicity x ≤ 1 := by
    rw [← hred]
    by_cases hr : ((g i).map ρ).IsRoot x
    · obtain ⟨t,rfl⟩ := (IsAlgClosed.splits (g i)).mem_range_of_isRoot ((hm i).map _).ne_zero hr
      rw [← eq_rootMultiplicity_map ρ.injective]
      exact hsimple t (fun e => hxa (hb ▸ congrArg ρ e))
    · simp [rootMultiplicity_eq_zero hr]
  have hrest (j : I) (hj : j ≠ i) (x : T ⧸ Q) :
      ((P j).map (algebraMap k[X] (T ⧸ Q))).rootMultiplicity x ≤ 1 := by
    rw [← hred]
    exact rootMultiplicity_le_one_of_separable (hothers j hj).map x
  have hn : parameterIdeal t ≠ ⊥ := by simp [parameterIdeal, X_sub_C_ne_zero]
  obtain ⟨σ,_,hswap,hfix⟩ := isolated_transposition_in_joint_normalization (K := F) (L := L)
    P hm (parameterIdeal t) hn Q i b htrans hdeg hsingle hrest
  have hs := splits_in_joint_normalization (K := F) (L := L) P hm
  let e j := integralRootEquiv (L := L) (P j) (hm j) (hs j)
  have equivariant (j : I) (x : (P j).rootSet T) : e j (σ • x) = σ • e j x := rfl
  refine ⟨σ, isSwap_of_equivariant (e i) σ (equivariant i) hswap, ?_⟩
  intro j hj
  apply Equiv.ext
  intro x
  obtain ⟨z,rfl⟩ := (e j).surjective x
  change σ • e j z = e j z
  rw [← equivariant]
  exact congrArg (e j) (Equiv.congr_fun (hfix j hj) z)

open Classical in
/-- A transverse collision at the origin of an actual polynomial parameter
line acts on the roots in the joint splitting field by a transposition on
the chosen component and the identity on every other component. -/
theorem exists_isolated_transposition_on_line (P : I → k[X][X]) (hm : ∀ j, (P j).Monic)
    [IsSplittingField F L (∏ j, (P j).map (algebraMap k[X] F))]
    (hsep : (∏ j, (P j).map (algebraMap k[X] F)).Separable)
    (i : I) (a : k) (ht : Associated ((P i).eval (C a)) X)
    (hd : ((P i).map (evalRingHom (0:k))).rootMultiplicity a = 2)
    (hsimple : ∀ x ≠ a, ((P i).map (evalRingHom (0:k))).rootMultiplicity x ≤ 1)
    (hothers : ∀ j ≠ i, ((P j).map (evalRingHom (0:k))).Separable) :
    ∃ σ : L ≃ₐ[F] L, (MulAction.toPermHom (L ≃ₐ[F] L) ((P i).rootSet L) σ).IsSwap ∧
      ∀ j ≠ i, MulAction.toPermHom (L ≃ₐ[F] L) ((P j).rootSet L) σ = 1 := by
  exact exists_isolated_transposition_at_parameter P hm hsep i a 0 (by simpa using ht) hd hsimple hothers

end Line
end HereditaryAtomicity.PrimeCounterexample.MixedTangentInertia

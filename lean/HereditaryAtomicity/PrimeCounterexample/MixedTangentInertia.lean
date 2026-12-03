import HereditaryAtomicity.PrimeCounterexample.MixedSimpleTangency
import HereditaryAtomicity.CharTwoCounterexample.InertiaOrbits

/-! # Inertia at a transverse double root

In a splitting model, the factors whose roots reduce to the marked root
contribute one power of the prime ideal each. On a transverse parameter line
the value of the polynomial at the marked coordinate generates the parameter
ideal. A double root therefore forces ramification in the joint splitting
field, including in characteristic two.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedTangentInertia

open Polynomial
open scoped Polynomial

private theorem prod_sub_mem_pow_count {S : Type*} [CommRing S] (Q : Ideal S)
    [DecidableEq (S ⧸ Q)] (a : S) (s : Multiset S) :
    (s.map (a - ·)).prod ∈ Q ^ ((s.map (Ideal.Quotient.mk Q)).count (Ideal.Quotient.mk Q a)) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    by_cases hx : Ideal.Quotient.mk Q a = Ideal.Quotient.mk Q x
    · rw [← hx, Multiset.count_cons_self, pow_succ']
      exact Ideal.mul_mem_mul ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hx) ih
    · rw [Multiset.count_cons_of_ne hx]
      exact Ideal.mul_mem_left _ _ ih

/-- A split polynomial evaluated at a lift of a multiple residual root
belongs to the corresponding power of the prime ideal. -/
theorem eval_mem_pow_rootMultiplicity {S : Type*} [CommRing S] [IsDomain S]
    {F : S[X]} (hF : F.Monic) (hs : F.Splits) (Q : Ideal S) [Q.IsPrime] (a : S) :
    F.eval a ∈ Q ^ ((F.map (Ideal.Quotient.mk Q)).rootMultiplicity (Ideal.Quotient.mk Q a)) := by
  classical
  rw [hs.eval_eq_prod_roots_of_monic hF, ← count_roots,
    hs.roots_map_of_ne_zero ((hF.map _).ne_zero)]
  exact prod_sub_mem_pow_count Q a F.roots

/-- When the marked evaluation generates the parameter ideal after mapping
to the splitting model, the residual multiplicity bounds the inertia index
from below. -/
theorem rootMultiplicity_le_ramificationIdx {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.IsTorsionFree R S]
    (p : Ideal R) (hp : p ≠ ⊥) (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p]
    {F : S[X]} (hF : F.Monic) (hs : F.Splits) (a : S)
    (hparam : p.map (algebraMap R S) ≤ Ideal.span {F.eval a}) :
    (F.map (Ideal.Quotient.mk Q)).rootMultiplicity (Ideal.Quotient.mk Q a) ≤ Q.ramificationIdx R := by
  have hne := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver Q hp
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx p Q hp]
  apply le_csSup (not_not.mp fun h => hne (Nat.sSup_of_not_bddAbove h))
  apply hparam.trans
  rw [Ideal.span_singleton_le_iff_mem]
  exact eval_mem_pow_rootMultiplicity hF hs Q a


section JointSplitting

variable {R K L I : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Field L]
  [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [Fintype I]

local notation "S" => integralClosure R L
local notation "G" => L ≃ₐ[K] L

local instance scalarComm : SMulCommClass G R L :=
  ⟨fun σ r x => (σ.restrictScalars R).toLinearEquiv.map_smul r x⟩

omit [IsDedekindDomain R] [IsFractionRing R K] in
/-- The factors of a joint monic splitting polynomial already split in the
integral closure of its coefficient ring. -/
theorem splits_in_joint_normalization (F : I → R[X]) (hm : ∀ i, (F i).Monic)
    [IsSplittingField K L (∏ i, (F i).map (algebraMap R K))] (i : I) :
    ((F i).map (algebraMap R S)).Splits := by
  classical
  let hF := ∏ j, (F j).map (algebraMap R K)
  have hprod : (hF.map (algebraMap K L)).Monic :=
    (monic_prod_of_monic _ _ fun j _ => (hm j).map _).map _
  have hs := IsSplittingField.splits L hF
  have hd : (F i).map (algebraMap R L) ∣ hF.map (algebraMap K L) := by
    dsimp only [hF]
    rw [Polynomial.map_prod]
    simp_rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R K L]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hsi := hs.of_dvd hprod.ne_zero hd
  apply Splits.of_splits_map_of_injective (i := algebraMap S L) Subtype.val_injective
  · simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R S L] using hsi
  · intro x hx
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R S L] at hx
    have he : (F i).aeval x = 0 := by
      rw [← eval_map_algebraMap]
      exact (mem_roots ((hm i).map _).ne_zero).mp hx
    exact ⟨⟨x, F i, hm i, he⟩, rfl⟩

open Classical in
/-- In the actual normalization in the joint splitting field, a transverse
double root gives an isolated inertia transposition. The only fibre data
are the multiplicities and the evaluation at the marked lift. -/
theorem isolated_transposition_in_joint_normalization
    [FiniteDimensional K L] [IsGalois K L]
    (F : I → R[X]) (hm : ∀ i, (F i).Monic)
    [IsSplittingField K L (∏ i, (F i).map (algebraMap R K))]
    (p : Ideal R) [p.IsPrime] (hp : p ≠ ⊥) [PerfectField p.ResidueField]
    (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p] (i : I) (a : S)
    (htrans : p.map (algebraMap R S) ≤ Ideal.span {((F i).map (algebraMap R S)).eval a})
    (hd : ((F i).map (algebraMap R (S ⧸ Q))).rootMultiplicity (Ideal.Quotient.mk Q a) = 2)
    (hrest : ∀ x : S ⧸ Q, x ≠ Ideal.Quotient.mk Q a →
      ((F i).map (algebraMap R (S ⧸ Q))).rootMultiplicity x ≤ 1)
    (hothers : ∀ j ≠ i, ∀ x : S ⧸ Q,
      ((F j).map (algebraMap R (S ⧸ Q))).rootMultiplicity x ≤ 1) :
    ∃ σ : G, σ ∈ Q.inertia G ∧ (MulAction.toPermHom G ((F i).rootSet S) σ).IsSwap ∧
      ∀ j ≠ i, MulAction.toPermHom G ((F j).rootSet S) σ = 1 := by
  classical
  let : IsDedekindDomain S := integralClosure.isDedekindDomain R K L
  let : Module.Finite R S := IsIntegralClosure.finite R K L S
  let : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  let : Module.IsTorsionFree R L := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K))
  let : Module.IsTorsionFree R S := IsIntegralClosure.isTorsionFree R L
  let : IsGaloisGroup G R S := IsGaloisGroup.of_isFractionRing G R S K L
  have hs := splits_in_joint_normalization (K := K) (L := L) F hm
  have he := rootMultiplicity_le_ramificationIdx p hp Q ((hm i).map _) (hs i) a htrans
  rw [Polynomial.map_map, Ideal.Quotient.mk_comp_algebraMap, hd] at he
  let : Q.LiesOver Q := ⟨by ext; rfl⟩
  obtain ⟨σ,hne,hσ,_⟩ := CharTwoCounterexample.exists_nontrivial_inertia_of_ramified_subextension
    R S S G p Q Q (by omega)
  exact CharTwoCounterexample.exists_isolated_transposition_of_one_double F hm hs Q i
    (Ideal.Quotient.mk Q a) hd.le hrest hothers
    (CharTwoCounterexample.eq_one_of_fixes_roots_of_joint_splitting_field
      (K := K) (L := L) F hm hs (fun _ _ => rfl)) ⟨σ,hσ,hne⟩


end JointSplitting
end HereditaryAtomicity.PrimeCounterexample.MixedTangentInertia

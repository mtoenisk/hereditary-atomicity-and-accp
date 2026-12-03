import HereditaryAtomicity.CharTwoCounterexample.Monodromy
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-! # Joint permutations in the splitting field of a polynomial family -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedJointSymmetric

open Polynomial MulAction
open scoped Polynomial

variable {k : Type*} [Field k]

private theorem two_pretransitive_over_normal (f : k[X]) (E : Type*) [Field E] [Algebra k E]
    [Normal k E] (hs : (f.map (algebraMap k E)).Splits)
    (ht : IsMultiplyPretransitive f.Gal (f.rootSet f.SplittingField) 2) :
    IsMultiplyPretransitive (E ≃ₐ[k] E) (f.rootSet E) 2 := by
  have : Fact ((f.map (algebraMap k E)).Splits) := ⟨hs⟩
  let e := Gal.rootsEquivRootsAux f E
  apply is_two_pretransitive_iff.mpr
  intro a b c d hab hcd
  obtain ⟨s, hsa, hsb⟩ := is_two_pretransitive_iff.mp ht (e.symm.injective.ne hab)
    (e.symm.injective.ne hcd)
  obtain ⟨g, hg⟩ := Gal.restrict_surjective f E s
  have act (x : f.rootSet E) : g • x = e (s • e.symm x) := by
    apply Subtype.ext
    rw [← hg]
    exact (Gal.restrict_smul g x).symm
  exact ⟨g, by rw [act, hsa, Equiv.apply_symm_apply], by rw [act, hsb, Equiv.apply_symm_apply]⟩

variable {ι : Type*} [Fintype ι] (F : ι → k[X])

/-- The common splitting field of the labelled factors. -/
abbrev JointField := (∏ i, F i).SplittingField

/-- One joint field automorphism acts simultaneously on each labelled root set. -/
def jointAction : (JointField F ≃ₐ[k] JointField F) →* ∀ i, Equiv.Perm ((F i).rootSet (∏ j, F j).SplittingField) :=
  MonoidHom.pi fun i => toPermHom (JointField F ≃ₐ[k] JointField F) ((F i).rootSet (∏ j, F j).SplittingField)

open Classical in
/-- Two-transitivity of the individual Galois groups and one isolated branch
transposition per label yield every tuple of root permutations over the base. -/
theorem surjective_jointAction (hn : ∀ i, F i ≠ 0)
    (ht : ∀ i, IsMultiplyPretransitive (F i).Gal ((F i).rootSet (F i).SplittingField) 2)
    (hi : ∀ i, ∃ g : (JointField F ≃ₐ[k] JointField F),
      (toPermHom (JointField F ≃ₐ[k] JointField F) ((F i).rootSet (∏ j, F j).SplittingField) g).IsSwap ∧
      ∀ j ≠ i, toPermHom (JointField F ≃ₐ[k] JointField F) ((F j).rootSet (∏ j, F j).SplittingField) g = 1) :
    Function.Surjective (jointAction F) := by
  let E := (∏ j, F j).SplittingField
  let S (i : ι) : Type _ := (F i).rootSet E
  let ρ (i : ι) := toPermHom (E ≃ₐ[k] E) (S i)
  have hprod : ∏ i, F i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  have htwo (i : ι) : IsMultiplyPretransitive (E ≃ₐ[k] E) (S i) 2 := by
    apply two_pretransitive_over_normal (F i) E _ (ht i)
    exact (SplittingField.splits (∏ j, F j)).of_dvd (map_ne_zero hprod)
      ((map_dvd_map' _).mpr (Finset.dvd_prod_of_mem F (Finset.mem_univ i)))
  apply MonoidHom.range_eq_top.mp
  apply CharTwoCounterexample.Monodromy.product_eq_top_of_isolated_transpositions S (jointAction F).range
  · intro i π
    have hr : IsMultiplyPretransitive (ρ i).range (S i) 2 := by
      apply is_two_pretransitive_iff.mpr
      intro a b c d hab hcd
      obtain ⟨g, hga, hgb⟩ := is_two_pretransitive_iff.mp (htwo i) hab hcd
      exact ⟨⟨ρ i g, g, rfl⟩, hga, hgb⟩
    obtain ⟨g, hg, _⟩ := hi i
    have htop := Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem
      (isPreprimitive_of_is_two_pretransitive hr) (ρ i g) hg ⟨g, rfl⟩
    obtain ⟨s, hs⟩ := MonoidHom.range_eq_top.mp htop π
    exact ⟨jointAction F s, ⟨s, rfl⟩, hs⟩
  · intro i
    obtain ⟨g, hg, hrest⟩ := hi i
    refine ⟨ρ i g, hg, g, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      simp [jointAction, ρ]
    · rw [Pi.mulSingle_eq_of_ne hj]
      change ρ j g = 1
      exact hrest j hj

end HereditaryAtomicity.PrimeCounterexample.MixedJointSymmetric

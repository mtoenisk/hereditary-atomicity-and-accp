import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Permutations of labelled geometric sheets -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

variable {A B : Type*}

/-- The geometric deck group of a labelled frame preserves each label fibre. -/
def verticalPerm (lab : A → B) : Subgroup (Equiv.Perm A) where
  carrier := {g | ∀ a, lab (g a) = lab a}
  one_mem' _ := rfl
  mul_mem' {x y} hx hy a := (hx (y a)).trans (hy a)
  inv_mem' {g} hg a := by
    simpa using (hg (g.symm a)).symm

/-- The stabilizer of a twisted labelled frame in the geometric deck group. -/
def frameCentralizer (lab : A → B) (τ : Equiv.Perm A) : Subgroup (Equiv.Perm A) :=
  verticalPerm lab ⊓ Subgroup.centralizer {τ}

end HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

import HereditaryAtomicity.PrimeCounterexample.MixedRotationCentralizer
import HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

/-! # Twisted Frobenius frames on disjoint residue orbits

On the union of residue orbits the vertical conjugacy condition holds exactly
when it holds separately in every orbit. The number of twisted frames over
each parameter in a simultaneous transitive class is the product of its
geometric sheet degrees.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

open MixedFrobeniusDensity

/-- Distinct residue orbits retain their index under all label-preserving
permutations, so their arithmetic conjugacy classes can be tested separately. -/
theorem sigmaPerm_verticallyConjugate_iff {I : Type*} {A S : I → Type*}
    (lab : (i : I) → A i → S i) (τ g : (i : I) → Equiv.Perm (A i)) :
    VerticallyConjugate (sigmaLabel lab)
      (Equiv.Perm.sigmaCongrRight τ) (Equiv.Perm.sigmaCongrRight g) ↔
      ∀ i, VerticallyConjugate (lab i) (τ i) (g i) := by
  classical
  constructor
  · rintro ⟨h, hv, he⟩
    obtain ⟨c, rfl⟩ := exists_sigmaPerm h fun a => congrArg (Sigma.fst (β := S)) (hv a)
    intro i
    refine ⟨c i, (sigmaPerm_vertical_iff lab c).mp hv i, ?_⟩
    apply Equiv.ext
    intro a
    exact sigma_mk_injective (Equiv.congr_fun he ⟨i, a⟩)
  · intro H
    choose c hv he using H
    refine ⟨Equiv.Perm.sigmaCongrRight c, (sigmaPerm_vertical_iff lab c).mpr hv, ?_⟩
    apply Equiv.ext
    rintro ⟨i, a⟩
    exact congrArg (Sigma.mk i) (Equiv.congr_fun (he i) a)

end HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

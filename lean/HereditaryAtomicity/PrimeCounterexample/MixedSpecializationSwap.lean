import HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots

/-! # Lifting an isolated transposition on a family of specialized roots -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots

open Polynomial MulAction
open scoped Polynomial

variable {A B K E G H I : Type*} [CommRing A] [CommRing B] [IsDomain B]
  [Field K] [Field E] [Algebra A B] [Algebra A K] [Algebra A E]
  [Group G] [MulSemiringAction G B] [MulSemiringAction G K] [SMulCommClass G A B] [SMulCommClass G A K]
  [Group H] [MulSemiringAction H E] [SMulCommClass H A E]

open Classical in
/-- A single lift through the prime stabilizer induces the specialized
transposition on its marked component and fixes every other generic sheet. -/
theorem lift_isolated_transposition (P : I → A[X]) (hm : ∀ i, (P i).Monic)
    (hs : ∀ i, ((P i).map (algebraMap A B)).Splits)
    (ι : B →ₐ[A] K) (hι : Function.Injective ι) (r : B →ₐ[A] E)
    (hsep : ∀ i, ((P i).map (algebraMap A E)).Separable)
    (τ : H) (g : G) (hred : ∀ b : B, r (g • b) = τ • r b)
    (hgen : ∀ b : B, ι (g • b) = g • ι b)
    (i : I) (ht : (toPermHom H ((P i).rootSet E) τ).IsSwap)
    (hrest : ∀ j ≠ i, toPermHom H ((P j).rootSet E) τ = 1) :
    (toPermHom G ((P i).rootSet K) g).IsSwap ∧
      ∀ j ≠ i, toPermHom G ((P j).rootSet K) g = 1 := by
  let red j := rootsEquiv (P j) (hm j) (hs j) r (injOn_of_separable_map (P j) (hm j) (hs j) r (hsep j))
  let gen j := rootsEquiv (P j) (hm j) (hs j) ι hι.injOn
  let e j := (red j).symm.trans (gen j)
  have equivariant (j) (x : (P j).rootSet E) : e j (τ • x) = g • e j x := by
    obtain ⟨b,rfl⟩ := (red j).surjective x
    have h1 : red j (g • b) = τ • red j b := Subtype.ext (hred b)
    have h2 : gen j (g • b) = g • gen j b := Subtype.ext (hgen b)
    change gen j ((red j).symm (τ • red j b)) = g • gen j ((red j).symm (red j b))
    rw [← h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h2]
  exact ⟨isSwap_of_intertwines (e i) _ _ (equivariant i) ht,
    fun j hj => eq_one_of_intertwines (e j) _ _ (equivariant j) (hrest j hj)⟩

end HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots

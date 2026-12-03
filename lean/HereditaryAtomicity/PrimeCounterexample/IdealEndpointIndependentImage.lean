import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Detecting the generic fibre of the base-changed marked algebra

A nonzero kernel vector would add an independent vector to any lifted
family with linearly independent image. This permits a comparison of
projective marked coefficient modules without a global free basis.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

variable {R M N : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] [Module.IsTorsionFree R M] [Module.Finite R M]

/-- A family of the full possible size remains independent after the map,
so torsion-freeness forces its kernel to vanish. -/
theorem injective_of_independent_image_of_finrank_le (f : M →ₗ[R] N) {n : ℕ}
    (c : Fin n → M) (hi : LinearIndependent R (f ∘ c)) (hb : Module.finrank R M ≤ n) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  by_contra hx₀
  have hc : LinearIndependent R (Fin.cons x c : Fin (n+1) → M) := by
    apply Fintype.linearIndependent_iff.mpr
    intro z hz j
    rw [Fin.sum_univ_succ] at hz
    simp only [Fin.cons_zero,Fin.cons_succ] at hz
    have hm := congrArg f hz
    simp only [map_add,map_smul,map_sum,hx,smul_zero,zero_add,map_zero] at hm
    have hs : ∀ t : Fin n, z t.succ = 0 := Fintype.linearIndependent_iff.mp hi (fun t => z t.succ) hm
    have h0 : z 0 = 0 := (smul_eq_zero_iff_left hx₀).mp (by simpa only [hs,zero_smul,
      Finset.sum_const_zero,add_zero] using hz)
    exact Fin.cases h0 hs j
  have hh := hc.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  omega

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

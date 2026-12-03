import HereditaryAtomicity.PrimeCounterexample.MixedConstantOrbits
import HereditaryAtomicity.PrimeCounterexample.MixedOrbitSeparation

/-! # Degrees and orbit polynomials on a fixed coordinate progression -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

open Polynomial Module IntermediateField
open MixedSpecialization
open scoped Polynomial

variable {A k Ω : Type*} [CommRing A] [Field k] [Finite k] [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] (P : Labels A Ω)

omit [Finite k] in
/-- The old coordinate degree for any sublist survives each allowed change of constants. -/
theorem coords_finrank_eq (K : IntermediateField k Ω) [FiniteDimensional k K]
    (U : Finset (A →+* Ω)) (hu : U ⊆ P.points)
    (h : finrank k K ≡ 1 [MOD finrank k (coords P k P.points)]) :
    finrank K (coords P K U) = finrank k (coords P k U) := by
  classical
  let E := coords P k U
  let : FiniteDimensional k E := finite_coords P k U
  have inc : E ≤ coords P k P.points := by
    apply adjoin_le_iff.mpr
    intro x hx
    obtain ⟨u,hu',hx'⟩ := Finset.mem_biUnion.mp hx
    exact subset_adjoin _ _ (Finset.mem_biUnion.mpr ⟨u,hu hu',hx'⟩)
  have hc : (finrank k K).Coprime (finrank k E) := by
    apply Nat.coprime_of_mul_modEq_one 1
    simpa using h.of_dvd (finrank_dvd_of_le_right inc)
  have ld : K.LinearDisjoint E := IntermediateField.LinearDisjoint.of_finrank_coprime hc
  let incK : K ≤ K ⊔ E := le_sup_left
  have eq : extendScalars incK = coords P K U := by
    apply restrictScalars_injective k
    rw [extendScalars_restrictScalars, coords, restrictScalars_adjoin_eq_sup]
    rfl
  rw [← eq]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < finrank k K from finrank_pos)
  exact (finrank_mul_finrank k K (extendScalars incK)).trans ld.finrank_sup

section Frobenius

variable {F L T : Type*} [Field F] [Fintype F] [Field L] [Finite L] [Algebra F L]
  [Field T] [Algebra F T] [Algebra L T] [IsScalarTower F L T]

/-- After a common scalar extension the bivariate orbit polynomial is the
product indexed by the first d iterates of Frobenius in the residue field. -/
theorem image_orbitPolynomial_frobenius (G : L[X][X]) :
    (orbitPolynomial F G).map (mapRingHom (algebraMap F T)) =
      ∏ j : Fin (finrank F L), G.map (mapRingHom
        ((algebraMap L T).comp ((FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ j.val).toRingHom))) := by
  classical
  rw [baseChange_orbitPolynomial]
  let e := Equiv.ofBijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F L)
  exact (e.prod_comp (fun σ : L ≃ₐ[F] L => G.map (mapRingHom ((algebraMap L T).comp σ.toRingHom)))).symm

end Frobenius

end HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

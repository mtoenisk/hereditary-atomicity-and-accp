import HereditaryAtomicity.PrimeCounterexample.HayesAffineStepanov
import HereditaryAtomicity.PrimeCounterexample.HayesAffineDomain
import HereditaryAtomicity.PrimeCounterexample.HayesRationalSection

/-! # A uniform twisted point estimate for each Hayes curve

For each pair of coefficient windows one finite extension of the constants
gives a rational point. Over that field the affine curve is integral, and the
same Stepanov constant bounds its points for all deck transformations.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.HayesKummerChart

universe u v

/-- After extending constants once, the curve defined with the original field
size has a uniform upper bound for its Frobenius-twisted geometric points. -/
theorem exists_model_twisted_bound (k : Type u) [Field k] [Fintype k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (l r : ℕ) :
    ∃ E : IntermediateField k (AlgebraicClosure k), FiniteDimensional k E ∧
      let q := Fintype.card k
      let A := HayesAffineCoordinateRing E q l r
      let _ := hayesAffineBaseAlgebra E q l r
      let _ := (affineMap E q l r).toAlgebra
      ∃ g : ℕ, ∀ e : ℕ, g^2 + 3*g + 1 < p^e →
        ∀ (Ω : Type v) [Field Ω] [Algebra E Ω] [Algebra.IsAlgebraic E Ω] (τ : A ≃ₐ[Base E] A),
          let S := {f : A →ₐ[E] Ω | ∀ a, f (τ a) = f a ^ (p^e*p^e)}
          S.Finite ∧ S.ncard ≤ p^e*p^e + (2*g+1)*p^e := by
  obtain ⟨j, hp, hq⟩ := FiniteField.card k p
  rw [hq]
  obtain ⟨E, hE, φ, -⟩ := exists_hayes_model_rational_section k (p^(j : ℕ))
    (Nat.one_lt_pow j.property.ne' hp.one_lt) l r
  have : Finite E := Module.finite_of_finite k
  let : Fintype E := Fintype.ofFinite E
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  have hdomE : IsDomain (HayesAffineCoordinateRing E (p^(j : ℕ)) l r) := hayesAffineCoordinateRing_isDomain E j.property l r
  exact ⟨E, hE, @exists_affine_twisted_point_bound E _ _ p (j : ℕ) _ _ j.property l r hdomE φ⟩

end HereditaryAtomicity.PrimeCounterexample.HayesKummerChart

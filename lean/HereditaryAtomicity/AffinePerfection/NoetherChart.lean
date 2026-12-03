import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Noether normalization in the ordinary function field

The polynomial base maps into the actual affine algebra, and the corresponding
finite field extension uses the fraction field of this same algebra. This
identifies which functions to test at extensions of the total-degree place.
-/

noncomputable section

namespace HereditaryAtomicity.AffinePerfection

/-- A finite polynomial normalization together with its finite fraction-field
embedding, which agrees on polynomials with the original affine chart. -/
theorem exists_finite_polynomial_chart
    (k B : Type*) [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] :
    ∃ (n : ℕ) (g : MvPolynomial (Fin n) k →ₐ[k] B),
      Function.Injective g ∧ g.Finite ∧
      ∃ j : FractionRing (MvPolynomial (Fin n) k) →ₐ[k] FractionRing B, j.Finite ∧
        ∀ f : MvPolynomial (Fin n) k,
          j (algebraMap _ _ f) = algebraMap B (FractionRing B) (g f) := by
  obtain ⟨n, g, hg, hfinite⟩ := exists_finite_inj_algHom_of_fg k B
  refine ⟨n, g, hg, hfinite, ?_⟩
  let P := MvPolynomial (Fin n) k
  let : Algebra P B := g.toRingHom.toAlgebra
  let : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective P B).2 hg
  let : Module.Finite P B := hfinite
  let : Algebra (FractionRing P) (FractionRing B) := FractionRing.liftAlgebra P (FractionRing B)
  let j := IsScalarTower.toAlgHom k (FractionRing P) (FractionRing B)
  refine ⟨j, ?_, ?_⟩
  · exact inferInstanceAs (Module.Finite (FractionRing P) (FractionRing B))
  · intro f
    exact (IsScalarTower.algebraMap_apply P (FractionRing P) (FractionRing B) f).symm.trans
      (IsScalarTower.algebraMap_apply P B (FractionRing B) f)

end HereditaryAtomicity.AffinePerfection

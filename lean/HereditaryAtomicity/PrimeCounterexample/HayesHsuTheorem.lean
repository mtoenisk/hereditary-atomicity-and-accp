import HereditaryAtomicity.PrimeCounterexample.HayesAffineFrobenius
import HereditaryAtomicity.PrimeCounterexample.HayesModelStepanov
import HereditaryAtomicity.PrimeCounterexample.HayesStepanovProgression

/-! # Hsu's estimate for irreducibles with two coefficient windows -/

namespace HereditaryAtomicity.PrimeCounterexample

universe u

/-- The finite field of definition of a rational point on the Hayes curve embeds
in every extension whose degree is a multiple of its degree. On this progression
the Stepanov bound applies simultaneously to all translates of the Lang fibre. -/
theorem hayesSquarePointEstimate (k : Type u) [Field k] [Fintype k]
    (p : ℕ) [Fact p.Prime] [CharP k p] : HayesSquarePointEstimate k p := by
  intro l r
  obtain ⟨K, hK, g, H⟩ := HayesKummerChart.exists_model_twisted_bound.{u, 0} k p l r
  refine ⟨Module.finrank k K, Module.finrank_pos, g, ?_⟩
  intro N e hN hdiv hsquare hbound
  let _ : NeZero N := ⟨hN.ne'⟩
  let F := FiniteField.Extension k p N
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (show Module.finrank k K ∣ Module.finrank k F by
      rwa [FiniteField.finrank_extension k p N])
  let _ := ι.toRingHom.toAlgebra
  have : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  have : Algebra.IsAlgebraic K (AlgebraicClosure F) := Algebra.IsAlgebraic.trans K F _
  have hcard : Fintype.card F = Fintype.card k ^ N := by
    simpa only [Fintype.card_eq_nat_card] using FiniteField.natCard_extension k p N
  let _ := hayesAffineBaseAlgebra K (Fintype.card k) l r
  let _ := (HayesKummerChart.affineMap K (Fintype.card k) l r).toAlgebra
  change ∀ a : Additive (HayesClassGroup k l r),
    hayesTranslatedLangPointCount k F N l r a ≤ p ^ e * p ^ e + (2*g + 1) * p ^ e
  intro a
  have hgeom := H e hbound (AlgebraicClosure F) (hayesAffineDeckAutOverBase K a.toMul)
  have hQ : Fintype.card F = p ^ e * p ^ e := hcard.trans hsquare
  have hinc := hayesTranslatedLangPointCount_le_card_affine_frobenius k K F hcard l r a
  dsimp only at hinc
  rw [hQ] at hinc
  exact (hinc hgeom.1).trans hgeom.2

/-- Uniform prescribed-coefficient prime polynomial estimate over every finite field. -/
theorem hsuCoefficientEstimate (k : Type*) [Field k] [Fintype k] : HsuCoefficientEstimate k := by
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  exact hsuCoefficientEstimate_of_squarePointEstimate k (ringChar k)
    (hayesSquarePointEstimate k (ringChar k))

end HereditaryAtomicity.PrimeCounterexample

import HereditaryAtomicity.PrimeCounterexample.HayesAffineDeck
import HereditaryAtomicity.PrimeCounterexample.HayesTranslatedFrobenius

/-! # Translated Frobenius points as maps from the affine Hayes coordinate ring -/

namespace HereditaryAtomicity.PrimeCounterexample

universe u v w

/-- A map intertwines a deck automorphism with an endomorphism of its target exactly
when its Artin–Schreier point satisfies the corresponding translated fixed-point equation. -/
noncomputable def hayesAffineDeckFixedEquiv {k : Type u} [Field k] [Fintype k]
    (K : Type v) [Field K] [Algebra k K] (S : Type w) [CommRing S] [Algebra K S]
    [Algebra k S] [IsScalarTower k K S] (φ : S →ₐ[K] S) {l r : ℕ}
    (a : HayesClassGroup k l r) :
    let _ := hayesAffineBaseAlgebra K (Fintype.card k) l r
    {f : HayesAffineCoordinateRing K (Fintype.card k) l r →ₐ[K] S //
      ∀ b, f (hayesAffineDeckAut K a b) = φ (f b)} ≃
      {z : HayesArtinSchreierPoints S (Fintype.card k) l r //
        hayesArtinSchreierPointsMap φ.toRingHom z = hayesDeckPoint a z} := by
  let _ := hayesAffineBaseAlgebra K (Fintype.card k) l r
  let e := hayesAffineHomEquiv K S (Fintype.card k) l r
  apply e.subtypeEquiv
  intro f
  change (∀ b, f (hayesAffineDeckAut K a b) = φ (f b)) ↔
    hayesArtinSchreierPointsMap φ.toRingHom (e f) = hayesDeckPoint a (e f)
  have hφ : hayesArtinSchreierPointsMap φ.toRingHom (e f) = e (φ.comp f) :=
    (hayesAffineHomEquiv_natural K φ (Fintype.card k) l r f).symm
  have ha : hayesDeckPoint a (e f) = e (f.comp (hayesAffineDeckAut K a).toAlgHom) :=
    (hayesAffineDeckAut_comp_point K a f).symm
  rw [hφ, ha, e.injective.eq_iff]
  exact ⟨fun h => AlgHom.ext fun b => (h b).symm, fun h b => (DFunLike.congr_fun h b).symm⟩

/-- The finite twisted locus of affine maps bounds the corresponding translated Lang count. -/
theorem hayesTranslatedLangPointCount_le_card_affine_frobenius
    (k K F : Type*) [Field k] [Fintype k] [Field K] [Field F] [Fintype F]
    [Algebra k K] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
    {N : ℕ} (hcard : Fintype.card F = Fintype.card k ^ N) (l r : ℕ)
    (a : Additive (HayesClassGroup k l r)) :
    let _ := hayesAffineBaseAlgebra K (Fintype.card k) l r
    let S := {f : HayesAffineCoordinateRing K (Fintype.card k) l r →ₐ[K] AlgebraicClosure F |
      ∀ b, f (hayesAffineDeckAut K a.toMul b) = (f b) ^ Fintype.card F}
    S.Finite → hayesTranslatedLangPointCount k F N l r a ≤ S.ncard := by
  let _ := hayesAffineBaseAlgebra K (Fintype.card k) l r
  dsimp only
  intro hs
  let φ := (FiniteField.frobeniusAlgHom F (AlgebraicClosure F)).restrictScalars K
  let e := hayesAffineDeckFixedEquiv K (AlgebraicClosure F) φ a.toMul
  have : Finite {f : HayesAffineCoordinateRing K (Fintype.card k) l r →ₐ[K] AlgebraicClosure F //
      ∀ b, f (hayesAffineDeckAut K a.toMul b) = φ (f b)} := hs.to_subtype
  have hfin := Finite.of_injective e.symm e.symm.injective
  exact (hayesTranslatedLangPointCount_le_deck_fixed k F hcard l r a hfin).trans_eq
    (Nat.card_congr e.symm)

end HereditaryAtomicity.PrimeCounterexample

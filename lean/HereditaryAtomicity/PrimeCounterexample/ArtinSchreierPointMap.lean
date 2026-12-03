import HereditaryAtomicity.PrimeCounterexample.ArtinSchreierChains
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Ring.Hom.Defs

/-! # Scalar extension of the affine Artin–Schreier point coordinates -/

namespace HereditaryAtomicity.PrimeCounterexample

private theorem map_artinSchreierChain {S T : Type*} [CommRing S] [CommRing T]
    (ψ : S →+* T) {q n : ℕ} {c : S} {u : Fin n → S} (hu : HayesArtinSchreierChain q c u) :
    HayesArtinSchreierChain q (ψ c) (ψ ∘ u) := by
  intro i
  have hpred : ψ (Fin.cons (α := fun _ => S) 1 u i.castSucc) = Fin.cons (α := fun _ => T) 1 (ψ ∘ u) i.castSucc := by
    simpa only [Function.comp_apply, map_one] using
      congrFun (Fin.comp_cons (ψ : S → T) 1 u) i.castSucc
  simpa only [Function.comp_apply, map_sub, map_pow, map_mul, hpred] using congrArg ψ (hu i)

/-- Apply a ring homomorphism to the unit and each of the two lists of coordinates. -/
def hayesArtinSchreierPointsMap {S T : Type*} [CommRing S] [CommRing T] (ψ : S →+* T)
    {q l r : ℕ} (p : HayesArtinSchreierPoints S q l r) : HayesArtinSchreierPoints T q l r :=
  ⟨(Units.map ψ.toMonoidHom p.val.1, ψ ∘ p.val.2.1, ψ ∘ p.val.2.2),
    by
      change HayesArtinSchreierChain q (ψ (p.val.1 : S) ^ (q-1)) (ψ ∘ p.val.2.1)
      simpa only [map_pow] using map_artinSchreierChain ψ p.property.1,
    by
      change HayesArtinSchreierChain q (ψ ((p.val.1⁻¹ : Sˣ) : S) ^ (q-1)) (ψ ∘ p.val.2.2)
      simpa only [map_pow] using map_artinSchreierChain ψ p.property.2⟩

@[simp] theorem hayesArtinSchreierPointsMap_id {S : Type*} [CommRing S] {q l r : ℕ}
    (p : HayesArtinSchreierPoints S q l r) : hayesArtinSchreierPointsMap (RingHom.id S) p = p :=
  Subtype.ext rfl

theorem hayesArtinSchreierPointsMap_comp {S T U : Type*} [CommRing S] [CommRing T] [CommRing U]
    (ψ : S →+* T) (φ : T →+* U) {q l r : ℕ} (p : HayesArtinSchreierPoints S q l r) :
    hayesArtinSchreierPointsMap (φ.comp ψ) p = hayesArtinSchreierPointsMap φ (hayesArtinSchreierPointsMap ψ p) :=
  Subtype.ext rfl

end HereditaryAtomicity.PrimeCounterexample

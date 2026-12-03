import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees
import HereditaryAtomicity.PrimeCounterexample.MixedHeightOne

/-! # Protected residue conditions at the closed point of a divisor DVR

Localization at a prime induces an isomorphism on its residue field. The
choice of branch, the protected polynomial, and its arithmetic tests all
commute with this isomorphism.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees

open Polynomial OrdinaryPresentation IdealEndpointGluing MixedHeightOne AffinePerfection
open scoped Polynomial

noncomputable section

variable {k L : Type*} [Field k] [Field L]

/-- The active protected polynomial commutes with embeddings of fields. -/
theorem map_protectedPolynomial (i : k →+* L) (e H w : k) (F : k[X]) (m n q : ℕ) :
    (protectedPolynomial e H w F m n q).map i =
      protectedPolynomial (i e) (i H) (i w) (F.map i) m n q := by
  classical
  by_cases he : e = 0 <;>
    simp [protectedPolynomial, he, endpointZeroPolynomial, eliminant]

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]

/-- The residue field at a global height-one point is canonically isomorphic
to the residue field at the closed point of its DVR. -/
def closedResidueEquiv (P : HeightOnePoint A) :
    P.1.asIdeal.ResidueField ≃+* (closedPoint P).asIdeal.ResidueField :=
  let h : P.1.asIdeal = (closedPoint P).asIdeal.under A :=
    Localization.AtPrime.under_maximalIdeal.symm
  RingEquiv.ofBijective (Ideal.ResidueField.map _ _ (algebraMap A (Base P)) h)
    ((RingHom.surjectiveOnStalks_of_isLocalization P.1.asIdeal.primeCompl (Base P)).residueFieldMap_bijective _ _ h)

/-- Both ways of reducing an element of the global ring give its same coefficient. -/
theorem closedResidueEquiv_algebraMap (P : HeightOnePoint A) (a : A) :
    closedResidueEquiv P (algebraMap A P.1.asIdeal.ResidueField a) =
      algebraMap (Base P) (closedPoint P).asIdeal.ResidueField (algebraMap A (Base P) a) :=
  Ideal.ResidueField.map_algebraMap _ _ _ _ a

/-- The canonical comparison as an algebra equivalence over the global ring. -/
def closedResidueAlgEquiv (P : HeightOnePoint A) :
    P.1.asIdeal.ResidueField ≃ₐ[A] (closedPoint P).asIdeal.ResidueField :=
  AlgEquiv.ofRingEquiv (f := closedResidueEquiv P) fun a =>
    (closedResidueEquiv_algebraMap P a).trans
      (IsScalarTower.algebraMap_apply A (Base P) (closedPoint P).asIdeal.ResidueField a).symm

/-- All the arithmetic tests for a protected chart can be checked at the
global divisor before passing to its DVR. -/
theorem protected_residue_tests_iff (P : HeightOnePoint A) (H W : A) (F : A[X]) (m n q : ℕ) :
    let k₀ := P.1.asIdeal.ResidueField
    let k₁ := (closedPoint P).asIdeal.ResidueField
    let f := algebraMap A k₀
    let g := (algebraMap (Base P) k₁).comp (algebraMap A (Base P))
    let G := protectedPolynomial (f H) (f H) (f W) (F.map f) m n q
    let G' := protectedPolynomial (g H) (g H) (g W) (F.map g) m n q
    ((f H = 0 → f W - (F.map f).coeff 0 ≠ 0 ∧ (m : k₀) ≠ 0) ∧
      Irreducible G ∧ G.Separable) ↔
    ((g H = 0 → g W - (F.map g).coeff 0 ≠ 0 ∧ (m : k₁) ≠ 0) ∧
      Irreducible G' ∧ G'.Separable) := by
  let φ := closedResidueEquiv P
  let f := algebraMap A P.1.asIdeal.ResidueField
  let g := (algebraMap (Base P) (closedPoint P).asIdeal.ResidueField).comp (algebraMap A (Base P))
  let G := protectedPolynomial (f H) (f H) (f W) (F.map f) m n q
  let G' := protectedPolynomial (g H) (g H) (g W) (F.map g) m n q
  have hcomp : φ.toRingHom.comp f = g := RingHom.ext (closedResidueEquiv_algebraMap P)
  have hra (a : A) : φ.toRingHom (f a) = g a := closedResidueEquiv_algebraMap P a
  have hpoly : G.map φ.toRingHom = G' := by
    dsimp only [G, G']
    rw [map_protectedPolynomial, Polynomial.map_map, hcomp, hra, hra]
  have hdeg : Irreducible G' ↔ Irreducible G := by
    rw [← hpoly]
    exact MulEquiv.irreducible_iff (Polynomial.mapEquiv φ)
  have hsep : G'.Separable ↔ G.Separable := by
    rw [← hpoly, Polynomial.separable_map]
  have hdiff : φ (f W - (F.map f).coeff 0) = g W - (F.map g).coeff 0 := by
    rw [map_sub, coeff_map, coeff_map]
    exact congrArg₂ (· - ·) (hra W) (hra _)
  change ((_ → _) ∧ Irreducible G ∧ G.Separable) ↔ ((_ → _) ∧ Irreducible G' ∧ G'.Separable)
  rw [hdeg, hsep]
  apply and_congr_left'
  change (f H = 0 → _ ∧ _) ↔ (g H = 0 → _ ∧ _)
  rw [← show φ (f H) = g H from closedResidueEquiv_algebraMap P H,
    ← hdiff, ← show φ (m : P.1.asIdeal.ResidueField) = (m : (closedPoint P).asIdeal.ResidueField) from map_natCast φ m]
  simp only [ne_eq, EmbeddingLike.map_eq_zero_iff]
  exact Iff.rfl

end
end HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees

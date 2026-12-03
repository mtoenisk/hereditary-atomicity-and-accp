import HereditaryAtomicity.PrimeCounterexample.IdealEndpointTaggedSpecialization
import HereditaryAtomicity.PrimeCounterexample.MixedFullPoints

/-! # Reserved marked degrees at conjugate geometric points

A point may act on old constants through an arbitrary Frobenius embedding.
The splitting field of the marked polynomial contains all conjugates of its
root, and every later reserved index is prime to its degree.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointPoints

open CharTwoCounterexample Module IntermediateField Polynomial MixedSpecialization MixedPoints
open IdealEndpointFibreDegrees IdealEndpointGluing OrdinaryPresentation
open scoped Polynomial Classical

variable {p : ℕ} [Fact p.Prime]

/-- Transport an irreducible registered polynomial and its root by any ambient
automorphism before applying the reserved-degree bound over the final constants. -/
theorem degree_conjugate_reserved (C : ℕ → IntermediateField (ZMod p) (Geometry p))
    (hc : Monotone C) (i : ℕ) [FiniteDimensional (ZMod p) (C i)]
    (J L E : IntermediateField (C i) (Geometry p)) [FiniteDimensional (C i) J]
    (hLE : L ≤ E) (hEJ : E ≤ J) (σ : Geometry p ≃ₐ[ZMod p] Geometry p)
    (P : L[X]) (hmon : P.Monic) (hirr : Irreducible P) (r : Geometry p) (hz : aeval r P = 0)
    (hroot : r ∈ J) (bound : ℕ) (hlarge : relativeDegree hLE * bound < P.natDegree)
    (reserved : ∀ n ≥ i, let d := relativeDegree (hc (Nat.le_succ n))
      d.Prime ∧ d ∉ (finrank (C i) J).primeFactors) :
    bound < (minpoly (adjoin (⨆ n, constantsFrom C hc i n : IntermediateField (C i) (Geometry p)) (E : Set (Geometry p))) (σ r)).natDegree := by
  let : Finite (C i) := Module.finite_of_finite (ZMod p)
  let : Finite J := Module.finite_of_finite (C i)
  let : Finite L := Finite.of_injective (inclusion (hLE.trans hEJ)) (inclusion (hLE.trans hEJ)).injective
  let B := L.restrictScalars (ZMod p)
  let Z := J.restrictScalars (ZMod p)
  let : Finite B := inferInstanceAs (Finite L)
  let : Finite Z := inferInstanceAs (Finite J)
  let τ := σ.restrictNormal B
  let P' := P.map τ.toRingHom
  have hr : σ r ∈ J := by
    let z : Z := ⟨r,hroot⟩
    exact (σ.restrictNormal_commutes Z z) ▸ (σ.restrictNormal Z z).property
  have he := map_aeval_eq_aeval_map (φ := τ.toRingHom) (ψ := σ.toRingHom)
    (RingHom.ext (σ.restrictNormal_commutes B)) P r
  have hz' : aeval (σ r) P' = 0 := he.symm.trans ((congrArg σ hz).trans (map_zero σ))
  have hirr' : Irreducible P' :=
    (MulEquiv.irreducible_iff (f := Polynomial.mapEquiv τ.toRingEquiv)).mpr hirr
  exact (preserve_from_registration C hc i J L E hLE hEJ hr (hmon.map _) hirr' hz' bound
    (hlarge.trans_eq (show P'.natDegree = P.natDegree from hmon.natDegree_map _).symm) reserved).2.2.2

/-- The numerical bound for the marked sheet depends only on its guaranteed
nonzero-ratio degree n and the common coordinate field. It holds on either
branch of H=0 after switching to a conjugate point. -/
theorem degree_marked_sheet (C : ℕ → IntermediateField (ZMod p) (Geometry p))
    (hc : Monotone C) (i : ℕ) [FiniteDimensional (ZMod p) (C i)]
    (J L E : IntermediateField (C i) (Geometry p)) [FiniteDimensional (C i) J]
    (hLE : L ≤ E) (hEJ : E ≤ J) (σ : Geometry p ≃ₐ[ZMod p] Geometry p)
    (H W : L) (F : L[X]) {m n q : ℕ} (hF : F.natDegree < n) (r : Geometry p)
    (hz : aeval r (protectedPolynomial H H W F m n q) = 0)
    (hirr : Irreducible (protectedPolynomial H H W F m n q))
    (hroots : ∀ z : Geometry p, aeval z (protectedPolynomial H H W F m n q) = 0 → z ∈ J)
    (bound : ℕ) (hlarge : relativeDegree hLE * bound < n)
    (reserved : ∀ j ≥ i, let d := relativeDegree (hc (Nat.le_succ j))
      d.Prime ∧ d ∉ (finrank (C i) J).primeFactors) :
    bound < (minpoly (adjoin (⨆ j, constantsFrom C hc i j : IntermediateField (C i) (Geometry p)) (E : Set (Geometry p))) (σ r)).natDegree := by
  apply degree_conjugate_reserved C hc i J L E hLE hEJ σ _ _ hirr r hz (hroots _ hz) bound _ reserved
  · by_cases h : H=0
    · simpa only [protectedPolynomial,ite_eq_left h] using endpointZeroPolynomial_monic W F hF
    · simpa only [protectedPolynomial,ite_eq_right h] using monic_eliminant H W F (m := m) (q := q) hF
  · rw [protectedPolynomial_degree _ _ _ _ hF]
    split <;> omega

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointPoints

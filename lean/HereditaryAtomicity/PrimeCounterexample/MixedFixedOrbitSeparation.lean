import HereditaryAtomicity.PrimeCounterexample.MixedFixedOrbitEstimate

/-! # Geometric separation of the fixed representatives of a scheduled request -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

open Polynomial Module IntermediateField MixedSpecialization
open scoped Polynomial

variable {A k Ω : Type*} [CommRing A] [Field k] [Finite k] [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] (P : Labels A Ω)

omit [Finite k] in
theorem point_generates_coordinates (u : A →+* Ω) :
    Algebra.adjoin k (Set.range (fun j : P.slots => point P k u (P.tags j))) = ⊤ := by
  classical
  let L := coords P k {u}
  apply Subalgebra.map_injective (f := L.val) L.val.injective
  rw [AlgHom.map_adjoin, Algebra.map_top, range_val]
  have im : L.val '' Set.range (fun j : P.slots => point P k u (P.tags j)) =
      (P.slots.image (u ∘ P.tags) : Set Ω) := by
    ext x
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact Finset.mem_image.mpr ⟨j,j.property,rfl⟩
    · intro hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨_,⟨⟨j,hj⟩,rfl⟩,rfl⟩
  rw [im, ← adjoin_toSubalgebra_of_isAlgebraic (fun x _ =>
    (Algebra.IsIntegral.isIntegral (R := k) x).isAlgebraic)]
  simp [L, coords, values]

private theorem coords_conjugate_le (u : A →+* Ω) (σ : Ω ≃ₐ[k] Ω) :
    coords P k {σ.toRingHom.comp u} ≤ coords P k {u} := by
  classical
  let L := coords P k {u}
  let : FiniteDimensional k L := finite_coords P k {u}
  let : Finite L := Module.finite_of_finite k
  apply adjoin_le_iff.mpr
  simp only [values, Finset.singleton_biUnion, Finset.coe_image, Set.image_subset_iff]
  intro j _
  let x := point P k u (P.tags j)
  have eq : (σ.restrictNormal L x : Ω) = σ (u (P.tags j)) := σ.restrictNormal_commutes L x
  change σ (u (P.tags j)) ∈ L
  rw [← eq]
  exact (σ.restrictNormal L x).property

theorem coords_conjugate (u : A →+* Ω) (σ : Ω ≃ₐ[k] Ω) :
    coords P k {σ.toRingHom.comp u} = coords P k {u} := by
  apply le_antisymm (coords_conjugate_le P u σ)
  have hc : σ.symm.toRingHom.comp (σ.toRingHom.comp u) = u :=
    RingHom.ext fun x => σ.symm_apply_apply (u x)
  simpa only [hc] using coords_conjugate_le P (σ.toRingHom.comp u) σ.symm

/-- Applying a constant-field automorphism to the point leaves its entire
descended graph unchanged, including the endpoint-zero case. -/
theorem pointOrbitPolynomial_conjugate (m n : ℕ) (u : A →+* Ω) (σ : Ω ≃ₐ[k] Ω) :
    pointOrbitPolynomial P k m n (σ.toRingHom.comp u) = pointOrbitPolynomial P k m n u := by
  classical
  apply Polynomial.map_injective (f := mapRingHom (algebraMap k Ω))
    (Polynomial.map_injective (algebraMap k Ω) (algebraMap k Ω).injective)
  let O := pointOrbitPolynomial P k m n u
  have fix : (O.map (mapRingHom (algebraMap k Ω))).map (mapRingHom σ.toRingHom) =
      O.map (mapRingHom (algebraMap k Ω)) := by
    rw [Polynomial.map_map, mapRingHom_comp]
    rw [show σ.toRingHom.comp (algebraMap k Ω) = algebraMap k Ω from
      RingHom.ext (fun x => σ.commutes x)]
  change _ = O.map _
  rw [← fix, image_pointOrbitPolynomial, coords_conjugate P u σ]
  unfold O
  rw [image_pointOrbitPolynomial, Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_taggedGraph]
  simp only [RingHom.comp_apply, map_pow, Function.comp_def]

/-- Representatives of distinct descended graphs are geometrically
nonconjugate as evaluations of the entire old stage. -/
theorem fixedRepresentatives_separate (m n : ℕ)
    (i j : fixedRepresentatives (k := k) P m n) (σ : Ω ≃ₐ[k] Ω)
    (he : σ.toRingHom.comp i.val.val = j.val.val) : i = j := by
  apply Subtype.ext
  apply representatives_injOn (fun u : P.points => pointOrbitPolynomial P k m n u.val)
    i.property j.property
  exact (pointOrbitPolynomial_conjugate P m n i.val.val σ).symm.trans
    (congrArg (pointOrbitPolynomial P k m n) he)

end HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

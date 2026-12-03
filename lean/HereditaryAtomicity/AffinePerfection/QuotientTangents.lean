import HereditaryAtomicity.AffinePerfection.TangentSections

/-!
# Tangents of the actual marked intersection

At a rational point of a common zero scheme, the injection on tangent spaces
identifies its image with the common kernel of the differentials of the
defining equations. This applies to the equations constructed in
`TangentSections` for the marked intersections in the affine slicing construction.
-/

open Module

namespace HereditaryAtomicity.AffinePerfection

/-- The tangent map at a marked point of a closed affine subscheme. -/
noncomputable def closedTangentMap {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (I M : Ideal A) : Dual k (M.map (Ideal.Quotient.mk I)).Cotangent →ₗ[k] Dual k M.Cotangent :=
  ((Ideal.mapCotangent M (M.map (Ideal.Quotient.mk I)) (Algebra.ofId A (A ⧸ I))
    Ideal.le_comap_map).restrictScalars k).dualMap

theorem closedTangentMap_injective {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (I M : Ideal A) : Function.Injective (closedTangentMap (k := k) I M) := by
  have hs : Function.Surjective (algebraMap A (A ⧸ I)) := Ideal.Quotient.mk_surjective
  have heq := (Ideal.comap_map_of_surjective' _ hs M).trans (sup_comm ..)
  apply LinearMap.dualMap_injective_of_surjective
  exact Ideal.mapCotangent_surjective_of_comap_eq hs heq

theorem mem_range_closedTangentMap {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {I M : Ideal A} (hle : I ≤ M) (δ : Dual k M.Cotangent) :
    δ ∈ (closedTangentMap I M).range ↔ ∀ (f : M), (f : A) ∈ I → δ (M.toCotangent f) = 0 := by
  have hs : Function.Surjective (algebraMap A (A ⧸ I)) := Ideal.Quotient.mk_surjective
  have heq := (Ideal.comap_map_of_surjective' _ hs M).trans (sup_comm ..)
  let C := Ideal.mapCotangent M (M.map (Ideal.Quotient.mk I)) (Algebra.ofId A (A ⧸ I))
    Ideal.le_comap_map
  have hC : Function.Surjective C := Ideal.mapCotangent_surjective_of_comap_eq hs heq
  have hk : C.ker = (Submodule.comap M.subtype I).map M.toCotangent := by
    have h := Ideal.mapCotangent_ker_of_surjective hs heq
    simpa only [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker, inf_eq_left.mpr hle] using h
  change δ ∈ (C.restrictScalars k).dualMap.range ↔ _
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective (C.restrictScalars k) hC,
    Submodule.mem_dualAnnihilator]
  constructor
  · intro hδ f hf
    apply hδ
    change M.toCotangent f ∈ C.ker
    rw [hk]
    exact Submodule.mem_map_of_mem hf
  · intro hδ u hu
    change u ∈ C.ker at hu
    rw [hk] at hu
    obtain ⟨f, hf, rfl⟩ := hu
    exact hδ f hf

private theorem cotangent_smul_at_rational_point {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] (x : A →ₐ[k] k) (a : A) (m : (RingHom.ker x.toRingHom).Cotangent) :
    a • m = x a • m := by
  have ha : a - algebraMap k A (x a) ∈ RingHom.ker x.toRingHom := by
    change x _ = 0
    simp
  have h := m.smul_eq_zero_of_mem ha
  rw [sub_smul, sub_eq_zero] at h
  exact h.trans (IsScalarTower.algebraMap_smul A (x a) m)

/-- Tangents to the common zero scheme of the equations are precisely the
ambient tangent directions that annihilate the differentials of the generators. -/
theorem mem_range_closedTangentMap_span {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]
    (x : A →ₐ[k] k) (f : ι → A) (hf : ∀ i, f i ∈ RingHom.ker x.toRingHom)
    (δ : Dual k (RingHom.ker x.toRingHom).Cotangent) :
    δ ∈ (closedTangentMap (Ideal.span (Set.range f)) (RingHom.ker x.toRingHom)).range ↔
      ∀ i, δ ((RingHom.ker x.toRingHom).toCotangent ⟨f i, hf i⟩) = 0 := by
  let M := RingHom.ker x.toRingHom
  let I := Ideal.span (Set.range f)
  have hIM : I ≤ M := Ideal.span_le.mpr (fun _ ⟨i, hi⟩ => hi ▸ hf i)
  rw [mem_range_closedTangentMap hIM]
  constructor
  · intro h i
    exact h ⟨f i, hf i⟩ (Ideal.subset_span ⟨i, rfl⟩)
  · intro h a ha
    refine Submodule.span_induction (p := fun a ha => δ (M.toCotangent ⟨a, hIM ha⟩) = 0)
      ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      exact h i
    · change δ (M.toCotangent 0) = 0
      exact (congrArg δ (map_zero M.toCotangent)).trans δ.map_zero
    · intro a b ha hb h₁ h₂
      change δ (M.toCotangent (⟨a, hIM ha⟩ + ⟨b, hIM hb⟩)) = 0
      rw [map_add, map_add, h₁, h₂, add_zero]
    · intro r a ha ih
      change δ (M.toCotangent (r • ⟨a, hIM ha⟩)) = 0
      rw [map_smul, cotangent_smul_at_rational_point x, map_smul, ih, smul_zero]

/-- If the differentials of the defining equations give the map `Q`, then
its kernel is the actual tangent space of the closed subscheme. -/
theorem range_closedTangentMap_eq_ker {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]
    (x : A →ₐ[k] k) (f : ι → A) (hf : ∀ i, f i ∈ RingHom.ker x.toRingHom)
    (Q : Dual k (RingHom.ker x.toRingHom).Cotangent →ₗ[k] (ι → k))
    (heq : ∀ i δ, δ ((RingHom.ker x.toRingHom).toCotangent ⟨f i, hf i⟩) = Q δ i) :
    (closedTangentMap (Ideal.span (Set.range f)) (RingHom.ker x.toRingHom)).range = Q.ker := by
  ext δ
  rw [mem_range_closedTangentMap_span x f hf, LinearMap.mem_ker, funext_iff]
  simp only [heq, Pi.zero_apply]

/-- The sections induce exactly the dimension prescribed by their joint
differential on the Zariski tangent space of their common zero scheme. -/
theorem finrank_closedTangent_eq_ker {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]
    (x : A →ₐ[k] k) (f : ι → A) (hf : ∀ i, f i ∈ RingHom.ker x.toRingHom)
    (Q : Dual k (RingHom.ker x.toRingHom).Cotangent →ₗ[k] (ι → k))
    (heq : ∀ i δ, δ ((RingHom.ker x.toRingHom).toCotangent ⟨f i, hf i⟩) = Q δ i) :
    finrank k (Dual k ((RingHom.ker x.toRingHom).map
      (Ideal.Quotient.mk (Ideal.span (Set.range f)))).Cotangent) = finrank k Q.ker := by
  rw [← range_closedTangentMap_eq_ker x f hf Q heq]
  exact (LinearEquiv.ofInjective _ (closedTangentMap_injective _ _)).finrank_eq

end HereditaryAtomicity.AffinePerfection

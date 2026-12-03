import HereditaryAtomicity.PrimeCounterexample.MixedTaggedSheetTransport

/-! # Separation of the tag tuples numbered by conjugate residue embeddings -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedTaggedSheetTransport

open MixedOrbitRootFrobenius

variable {K E I J : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
    (r : I → ℕ) (L : I → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, Finite (L i)] [∀ i, Algebra (L i) E] [∀ i, IsScalarTower K (L i) E]
    (hr : ∀ i, Module.finrank K (L i) = r i + 1)

/-- Tags generating each residue field distinguish its embeddings. Tags in
different residue-field orbits remain distinct in a common splitting field. -/
theorem injective_conjugate_tags (h : (i : I) → J → L i)
    (hgen : ∀ i, Algebra.adjoin K (Set.range (h i)) = ⊤)
    (hsep : ∀ (i j : I) (σ : E ≃ₐ[K] E),
      (∀ z, σ (algebraMap (L i) E (h i z)) = algebraMap (L j) E (h j z)) → i = j) :
    Function.Injective (fun (s : Label r) (z : J) =>
      conjugate (E := E) r L hr (fun i => h i z) s) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  let u := frobeniusLabelsOfRank K (L i) (hr i) a
  let v := frobeniusLabelsOfRank K (L j) (hr j) b
  have eq (z : J) : algebraMap (L i) E (u (h i z)) = algebraMap (L j) E (v (h j z)) :=
    congrFun he z
  have hij : i = j := by
    apply hsep i j ((u.liftNormal E).trans (v.symm.liftNormal E))
    intro z
    change v.symm.liftNormal E (u.liftNormal E (algebraMap (L i) E (h i z))) = _
    rw [AlgEquiv.liftNormal_commutes,eq,AlgEquiv.liftNormal_commutes,v.symm_apply_apply]
  subst j
  have huv : (frobeniusLabelsOfRank K (L i) (hr i) a).toAlgHom =
      (frobeniusLabelsOfRank K (L i) (hr i) b).toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top (hgen i)
    rintro _ ⟨z,rfl⟩
    exact (algebraMap (L i) E).injective (congrFun he z)
  exact congrArg (Sigma.mk i) ((frobeniusLabelsOfRank K (L i) (hr i)).injective
    (AlgEquiv.ext fun x => DFunLike.congr_fun huv x))

/-- If the tagged elements generate the old ring, the orbit condition on
closed points implies the tag-orbit condition required by the previous theorem. -/
theorem injective_conjugate_point_tags {R : Type*} [CommRing R] (x : J → R)
    (hx : Algebra.adjoin ℤ (Set.range x) = ⊤) (u : (i : I) → R →+* L i)
    (hgen : ∀ i, Algebra.adjoin K (Set.range (u i ∘ x)) = ⊤)
    (hreps : ∀ (i j : I) (σ : E ≃ₐ[K] E),
      σ.toRingHom.comp ((algebraMap (L i) E).comp (u i)) =
        (algebraMap (L j) E).comp (u j) → i = j) :
    Function.Injective (fun (s : Label r) (z : J) =>
      conjugate (E := E) r L hr (fun i => u i (x z)) s) := by
  refine injective_conjugate_tags r L hr (fun i => u i ∘ x) hgen ?_
  intro i j σ he
  apply hreps i j σ
  apply RingHom.toIntAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top hx
  rintro _ ⟨z,rfl⟩
  exact he z


/-- Geometric point-orbit representatives may be checked in the common
algebraic closure, independently of the chosen finite splitting field. -/
theorem injective_conjugate_tags_of_geometric_representatives {R Ω : Type*} [CommRing R] [Field Ω]
    [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω] [Normal K Ω]
    [∀ i, Algebra (L i) Ω] [∀ i, IsScalarTower (L i) E Ω]
    (x : J → R) (hx : Algebra.adjoin ℤ (Set.range x) = ⊤)
    (u : (i : I) → R →+* L i)
    (hgen : ∀ i, Algebra.adjoin K (Set.range (u i ∘ x)) = ⊤)
    (hreps : ∀ (i j : I) (σ : Ω ≃ₐ[K] Ω),
      σ.toRingHom.comp ((algebraMap (L i) Ω).comp (u i)) =
        (algebraMap (L j) Ω).comp (u j) → i = j) :
    Function.Injective (fun (s : Label r) (z : J) =>
      conjugate (E := E) r L hr (fun i => u i (x z)) s) := by
  refine injective_conjugate_point_tags r L hr x hx u hgen ?_
  intro i j σ he
  apply hreps i j (σ.liftNormal Ω)
  ext a
  change σ.liftNormal Ω (algebraMap (L i) Ω (u i a)) = algebraMap (L j) Ω (u j a)
  rw [IsScalarTower.algebraMap_apply (L i) E Ω, IsScalarTower.algebraMap_apply (L j) E Ω,
    AlgEquiv.liftNormal_commutes]
  exact congrArg (algebraMap E Ω) (DFunLike.congr_fun he a)

end HereditaryAtomicity.PrimeCounterexample.MixedTaggedSheetTransport

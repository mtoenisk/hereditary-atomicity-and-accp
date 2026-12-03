import HereditaryAtomicity.PrimeCounterexample.MixedTaggedTwistCount

/-! # Tagged root frames in a common finite overfield

After a separable specialization splits, embeddings into larger fields induce
bijections on all its roots. They preserve the vanishing conjugate factor
and all power equations. Consequently the arithmetic twist over the cubic
chart can be counted using a single overfield for every orbit and parameter.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

open Polynomial Module MixedOrbitRootLabels MixedOrbitRootFrobenius MixedSpecialization
open scoped Polynomial
noncomputable section

section RootEmbeddings

variable {K L E Ω : Type*} [Field K] [Fintype K] [Field L] [Field E] [Field Ω]
  [Algebra K L] [FiniteDimensional K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
  [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]

/-- An embedding between two splitting fields transports every geometric root
of the separable specialization bijectively. -/
def splitRootEquiv {P : K[X]} (hsep : P.Separable) (j : E →ₐ[L] Ω)
    (hE : (P.map (algebraMap K E)).Splits) (hΩ : (P.map (algebraMap K Ω)).Splits) :
    P.rootSet E ≃ P.rootSet Ω := by
  classical
  let f (x : P.rootSet E) : P.rootSet Ω :=
    ⟨j (x : E), rootSet_mapsTo (j.restrictScalars K) x.property⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · exact fun x y h => Subtype.ext (j.injective (congrArg Subtype.val h))
  · rw [card_rootSet_eq_natDegree hsep hE, card_rootSet_eq_natDegree hsep hΩ]

omit [Fintype K] [FiniteDimensional K L] in
@[simp] theorem splitRootEquiv_val {P : K[X]} (hs : P.Separable) (j : E →ₐ[L] Ω)
    (hE : (P.map (algebraMap K E)).Splits) (hΩ : (P.map (algebraMap K Ω)).Splits) (x : P.rootSet E) :
    (splitRootEquiv hs j hE hΩ x : Ω) = j (x : E) := rfl

omit [Fintype K] in
/-- The label of a transported root is its original conjugate-factor label. -/
theorem residueLabel_splitRootEquiv {P : K[X]} {Q : L[X]} (hf : IsOrbitProduct P Q)
    (hs : P.Separable) (j : E →ₐ[L] Ω)
    (hE : (P.map (algebraMap K E)).Splits) (hΩ : (P.map (algebraMap K Ω)).Splits)
    (x : P.rootSet E) :
    residueLabel hf hs (splitRootEquiv hs j hE hΩ x) = residueLabel hf hs x := by
  apply (residueLabel_eq_iff hf hs _ _).mpr
  rw [splitRootEquiv_val, aeval_algHom_apply]
  rw [(residueLabel_eq_iff hf hs x _).mp rfl, map_zero]

/-- The numerical residue label may be tested directly by the equation
of the indicated geometric factor. -/
theorem numberedLabel_eq_iff_aeval [Fintype E] {P : K[X]} {Q : L[X]} (hf : IsOrbitProduct P Q)
    (hs : P.Separable) {r : ℕ} (hr : finrank K L = r+1) (x : P.rootSet E) (v : Fin (r+1)) :
    numberedLabel hf hs hr x = v ↔
      aeval (x : E) (Q.map ((letI : Finite L := Module.finite_of_finite K
        frobeniusLabelsOfRank K L hr v)).toRingHom) = 0 := by
  let : Finite L := Module.finite_of_finite K
  exact (Equiv.symm_apply_eq (frobeniusLabelsOfRank K L hr)).trans (residueLabel_eq_iff hf hs x _)

variable [Fintype E] [Fintype Ω]

omit [FiniteDimensional K L] in
/-- Field extension also commutes with the actual arithmetic Frobenius on roots. -/
theorem splitRootEquiv_frobenius {P : K[X]} (hs : P.Separable) (j : E →ₐ[L] Ω)
    (hE : (P.map (algebraMap K E)).Splits) (hΩ : (P.map (algebraMap K Ω)).Splits) (x : P.rootSet E) :
    splitRootEquiv hs j hE hΩ (MixedFrobeniusDensity.rootFrobenius P x) =
      MixedFrobeniusDensity.rootFrobenius P (splitRootEquiv hs j hE hΩ x) := by
  apply Subtype.ext
  exact map_pow j (x : E) (Fintype.card K)

/-- Transport of a rooted numbering along an embedding preserves the labels
and reflects and preserves the equations for every Frobenius iterate. -/
def twistedRootFrameCongr {P : K[X]} {A S : Type*} {lab : A → S} {μ : P.rootSet E → S}
    {ν : P.rootSet Ω → S} (j : E →ₐ[L] Ω) (e : P.rootSet E ≃ P.rootSet Ω)
    (hval : ∀ x, (e x : Ω) = j (x : E)) (hlabel : ∀ x, ν (e x) = μ x) (τ : Equiv.Perm A) (n : ℕ) :
    TwistedRootFrame P lab μ τ n ≃ TwistedRootFrame P lab ν τ n := by
  let fr : Frame lab μ ≃ Frame lab ν :=
    { toFun := fun u => ⟨u.val.trans e, fun a => (hlabel _).trans (u.property a)⟩
      invFun := fun u => ⟨u.val.trans e.symm, fun a => by
        rw [Equiv.trans_apply, ← hlabel, e.apply_symm_apply, u.property]⟩
      left_inv := fun _ => Subtype.ext (by ext; simp)
      right_inv := fun _ => Subtype.ext (by ext; simp) }
  apply fr.subtypeEquiv
  intro u
  constructor
  · intro h a
    change (e (u.val a) : Ω) ^ _ = (e (u.val (τ a)) : Ω)
    rw [hval, hval, ← map_pow, h a]
  · intro h a
    have ha : (e (u.val a) : Ω) ^ (Nat.card K ^ n) = (e (u.val (τ a)) : Ω) := h a
    rw [hval, hval] at ha
    exact j.injective ((map_pow j (u.val a : E) _).trans ha)

end RootEmbeddings

section CommonRoots

variable {K L Ω : Type*} [Field K] [Fintype K] [Field L] [Field Ω] [Fintype Ω]
  [Algebra K L] [FiniteDimensional K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]

/-- The orbit twist in a fixed overfield, expressed by labelled root frames
satisfying the power equations there. -/
abbrev commonOrbitRootTwist {P : K[X]} {Q : L[X]} (hf : IsOrbitProduct P Q) (hs : P.Separable)
    (d : ℕ) :=
  let r := finrank K L - 1
  let hr : finrank K L = r+1 := (Nat.sub_add_cancel finrank_pos).symm
  TwistedRootFrame P Prod.fst (numberedLabel hf hs (E := Ω) hr) (cyclicRotation d r).val 1

/-- Replace the canonical splitting field by any fixed finite overfield
containing the label field and splitting the descended polynomial. -/
def orbitRootTwistEquivCommon {P : K[X]} {Q : L[X]} (hf : IsOrbitProduct P Q) (hs : P.Separable)
    (d : ℕ) (hΩ : (P.map (algebraMap K Ω)).Splits) :
    orbitRootTwist hf hs d ≃ commonOrbitRootTwist (Ω := Ω) hf hs d := by
  let E := (P.map (algebraMap K L)).SplittingField
  let : Finite L := Module.finite_of_finite K
  let : Finite E := Module.finite_of_finite L
  let : Fintype E := Fintype.ofFinite E
  have hE : (P.map (algebraMap K E)).Splits := by
    rw [IsScalarTower.algebraMap_eq K L E, ← map_map]
    exact SplittingField.splits _
  have hΩ' : ((P.map (algebraMap K L)).map (algebraMap L Ω)).Splits := by
    rwa [map_map, ← IsScalarTower.algebraMap_eq]
  let j := SplittingField.lift (P.map (algebraMap K L)) hΩ'
  apply twistedRootFrameCongr j (splitRootEquiv hs j hE hΩ) (splitRootEquiv_val hs j hE hΩ)
  intro x
  exact congrArg _ (residueLabel_splitRootEquiv hf hs j hE hΩ x)

end CommonRoots

section Cubics

variable {K I : Type*} [Field K] [Fintype K] [Fintype I] (L : I → Type*) [∀ i, Field (L i)]
  [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)] [∀ i, IsGalois K (L i)]
  (Ω : Type*) [Field Ω] [Fintype Ω] [Algebra K Ω]
  [∀ i, Algebra (L i) Ω] [∀ i, IsScalarTower K (L i) Ω]

/-- Simultaneous root frames for all cubic parameters in one finite field. -/
abbrev commonOrbitCubicTwist (G : (i : I) → (L i)[X][X]) (d : I → ℕ) :=
  let O i := orbitPolynomial K (G i)
  (c : SquarefreeCubics O) × ((i : I) →
    commonOrbitRootTwist (Ω := Ω) (specialization_isOrbitProduct (G i) (polynomial c.val))
      (c.property.2 i) (d i))

/-- The equivalence keeps the cubic parameter and the ordering of all sheets.
Each coordinate is mapped into the common overfield. -/
def orbitCubicTwistEquivCommon (G : (i : I) → (L i)[X][X]) (d : I → ℕ)
    (hΩ : ∀ (c : SquarefreeCubics (fun i => orbitPolynomial K (G i))) (i : I),
      (((orbitPolynomial K (G i)).eval (polynomial c.val)).map (algebraMap K Ω)).Splits) :
    orbitCubicTwist (K := K) L G d ≃ commonOrbitCubicTwist (K := K) L Ω G d :=
  Equiv.sigmaCongrRight fun c => Equiv.piCongrRight fun i =>
    orbitRootTwistEquivCommon _ (c.property.2 i) _ (hΩ c i)

end Cubics
end
end HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

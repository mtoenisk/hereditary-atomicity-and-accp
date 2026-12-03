import HereditaryAtomicity.PrimeCounterexample.MixedLabelledChartPointCoordinates
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedSheetTransport

/-! # Affine sheet coordinates as orderings of specialized factors -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedSemilinearLabelledChart

open Polynomial MixedTaggedSheetTransport
open scoped Polynomial

variable {E R Ω J : Type*} [CommRing E] [CommRing R] [Algebra E R]
  [Field Ω] [Algebra E Ω] (P : J → R[X]) (c : R →ₐ[E] Ω)
  (L : J → Type*) [∀ j, Field (L j)] [∀ j, Algebra (L j) Ω] (Q : (j : J) → (L j)[X])
  (spec : ∀ j, (P j).map c.toRingHom = (Q j).map (algebraMap (L j) Ω))
  (hm : ∀ j, (Q j).Monic) (hd : ∀ j, (Q j).natDegree = (P j).natDegree)

include spec in
private theorem specialized_eval (j : J) (a : Ω) :
    (P j).eval₂ c.toRingHom a = aeval a (Q j) := by
  change (P j).eval₂ c.toRingHom a = (Q j).eval₂ (algebraMap (L j) Ω) a
  rw [← eval_map, spec, eval_map]

/-- All entries of a chart point are roots. Distinctness already forces the
list to exhaust the root set, by its degree bound. -/
def rootValuesEquivOrderings : RootValues P c ≃
    ((j : J) → Fin (P j).natDegree ≃ (Q j).rootSet Ω) where
  toFun x j := by
    let f (a : Fin (P j).natDegree) : (Q j).rootSet Ω :=
      ⟨x.val ⟨j,a⟩, (hm j).mem_rootSet.mpr ((specialized_eval P c L Q spec j _).symm.trans
        (x.property.1 ⟨j,a⟩))⟩
    have hi : Function.Injective f := fun a b hab => x.property.2 j (congrArg Subtype.val hab)
    apply Equiv.ofBijective f
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨hi, Nat.le_antisymm (Fintype.card_le_of_injective _ hi) ?_⟩
    rw [Set.fintypeCard_eq_ncard, Fintype.card_fin, ← hd]
    exact (Q j).ncard_rootSet_le Ω
  invFun e := ⟨fun s => e s.1 s.2, fun s => (specialized_eval P c L Q spec s.1 _).trans
    (aeval_eq_zero_of_mem_rootSet (e s.1 s.2).property),
    fun j => Subtype.val_injective.comp (e j).injective⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ => Equiv.ext fun _ => Subtype.ext rfl

@[simp] theorem rootValuesEquivOrderings_apply (x : RootValues P c) (j : J)
    (a : Fin (P j).natDegree) :
    (rootValuesEquivOrderings P c L Q spec hm hd x j a : Ω) = x.val ⟨j,a⟩ := rfl

section Numbered

variable {I K : Type*} [CommRing K] [Algebra K R]
    (r d : I → ℕ) (A : Label r → R[X]) (degree : ∀ j, (A j).natDegree = d j.1)
    (φ : R ≃ₐ[K] R) (hφ : ∀ j, (A j).map φ.toRingHom = A (nextLabel r j))
    (w : ∀ i, MixedFrobeniusDensity.Coset (d i) (r i))
    (H : I → Type*) [∀ i, Field (H i)] [∀ i, Algebra (H i) Ω]
    (B : (j : Label r) → (H j.1)[X])
    (hspec : ∀ j, (A j).map c.toRingHom = (B j).map (algebraMap (H j.1) Ω))
    (hmon : ∀ j, (B j).Monic) (hdeg : ∀ j, (B j).natDegree = (A j).natDegree)

/-- Compatible raw sheet coordinates are bijective orderings of all the
roots of each conjugate factor, with the chosen arithmetic permutation. -/
def numberedRootOrderingsEquiv (G : Ω → Ω) :
    {x : RootValues A c // ∀ s, x.val ((transport r d A degree φ hφ w).nextSheet s) = G (x.val s)} ≃
      {u : (j : Label r) → Fin (d j.1) ≃ (B j).rootSet Ω //
        ∀ (i : I) (j : Fin (r i+1)) (a : Fin (d i)),
          G (u ⟨i,j⟩ a : Ω) = (u ⟨i,j+1⟩ (w i j a) : Ω)} := by
  let t := rootValuesEquivOrderings A c (fun j => H j.1) B hspec hmon hdeg
  let e : RootValues A c ≃ ((j : Label r) → Fin (d j.1) ≃ (B j).rootSet Ω) :=
    t.trans (Equiv.piCongrRight fun j => Equiv.equivCongr (finCongr (degree j)) (Equiv.refl _))
  refine e.subtypeEquiv fun x => ?_
  constructor
  · intro hx i j a
    exact (hx ((number r d A degree).symm ⟨i,j,a⟩)).symm
  · intro hu s
    obtain ⟨⟨i,j⟩,a⟩ := s
    exact (hu i j (Fin.cast (degree ⟨i,j⟩) a)).symm

/-- A parameter bijection and specialization of the actual polynomials
identify the entire affine fixed locus with the corresponding family of
twisted factor orderings. -/
def numberedCoordinatesEquiv {T : Type*} (G : Ω →+* Ω)
    (b : {c : R →ₐ[E] Ω // ∀ a, c (φ a) = G (c a)} ≃ T)
    (Q : T → (j : Label r) → (H j.1)[X])
    (hc : ∀ (a : {c : R →ₐ[E] Ω // ∀ t, c (φ t) = G (c t)}) j,
      (A j).map a.val.toRingHom = (Q (b a) j).map (algebraMap (H j.1) Ω))
    (hm : ∀ t j, (Q t j).Monic) (hd : ∀ t j, (Q t j).natDegree = (A j).natDegree) :
    FrobeniusCoordinates (E := E) A φ.toRingHom (transport r d A degree φ hφ w).nextSheet G ≃
      ((t : T) × {u : (j : Label r) → Fin (d j.1) ≃ (Q t j).rootSet Ω //
        ∀ (i : I) (j : Fin (r i+1)) (a : Fin (d i)),
          G (u ⟨i,j⟩ a : Ω) = (u ⟨i,j+1⟩ (w i j a) : Ω)}) :=
  (Equiv.subtypeSigmaEquivSigma (β := RootValues A)
    (p := fun c => ∀ a, c (φ a) = G (c a))
    (q := fun _ x => ∀ s, x.val ((transport r d A degree φ hφ w).nextSheet s) = G (x.val s))).trans
    (Equiv.sigmaCongr b fun a =>
    numberedRootOrderingsEquiv a.val r d A degree φ hφ w H (Q (b a))
      (hc a) (hm (b a)) (hd (b a)) G)

end Numbered

end HereditaryAtomicity.PrimeCounterexample.MixedSemilinearLabelledChart

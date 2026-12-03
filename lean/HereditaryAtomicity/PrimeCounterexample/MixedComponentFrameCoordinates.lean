import HereditaryAtomicity.PrimeCounterexample.MixedCommonRootFrames

/-! # Coordinates of tagged frames on the individual conjugate factors

A numbering of all the roots that preserves the residue label is the same as
an ordering of the roots of each conjugate factor. The correspondence preserves
the elements of the common field, so it restricts to the same power equations.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

open Polynomial Module MixedOrbitRootLabels MixedOrbitRootFrobenius
open scoped Polynomial
noncomputable section

section Fibres

variable {S A Y : Type*} {μ : Y → S}

private def frameFibre (u : Frame (@Prod.fst S A) μ) (s : S) : A ≃ {y : Y // μ y = s} where
  toFun a := ⟨u.val (s,a), u.property (s,a)⟩
  invFun y := (u.val.symm y.val).2
  left_inv a := by change (u.val.symm (u.val (s,a))).2 = _; rw [u.val.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    have h : (u.val.symm y.val).1 = s := by
      rw [← u.property (u.val.symm y.val), u.val.apply_symm_apply, y.property]
    have he : (s, (u.val.symm y.val).2) = u.val.symm y.val := Prod.ext h.symm rfl
    exact (congrArg u.val he).trans (u.val.apply_symm_apply y.val)

/-- A frame over a given labelling is precisely a choice of ordering in
each individual label fibre. -/
def frameFibreEquiv (μ : Y → S) : Frame (@Prod.fst S A) μ ≃ ((s : S) → A ≃ {y : Y // μ y = s}) where
  toFun u := frameFibre u
  invFun es := ⟨((Equiv.sigmaEquivProd S A).symm.trans (Equiv.sigmaCongrRight es)).trans
    (Equiv.sigmaFiberEquiv μ), fun a => (es a.1 a.2).property⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv _ := funext fun _ => Equiv.ext fun _ => rfl

end Fibres

section Factors

variable {K L Ω : Type*} [Field K] [Fintype K] [Field L] [Finite L] [Field Ω] [Fintype Ω]
  [Algebra K L] [FiniteDimensional K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  {P : K[X]} {Q : L[X]} (hf : IsOrbitProduct P Q) (hs : P.Separable)
  {r d : ℕ} (hr : finrank K L = r+1)

/-- The roots lying over the numbered residue label are the roots of the
corresponding conjugate polynomial. -/
def numberedFibreEquivRoots (v : Fin (r+1)) :
    {x : P.rootSet Ω // numberedLabel hf hs hr x = v} ≃
      (Q.map (frobeniusLabelsOfRank K L hr v).toRingHom).rootSet Ω :=
  (Equiv.subtypeEquivRight (fun x : P.rootSet Ω => Equiv.symm_apply_eq (frobeniusLabelsOfRank K L hr)
    (x := residueLabel hf hs x) (y := v))).trans (fibreEquivRoots hf hs _)

/-- Ordered roots on each conjugate factor, in the shared field Ω. -/
abbrev factorRootOrderings (Q : L[X]) (hr : finrank K L = r+1) (d : ℕ) :=
  (v : Fin (r+1)) → Fin d ≃ (Q.map (frobeniusLabelsOfRank K L hr v).toRingHom).rootSet Ω

/-- Restrict a labelled frame to each conjugate factor. -/
def frameEquivFactorRoots :
    Frame (@Prod.fst (Fin (r+1)) (Fin d)) (numberedLabel hf hs (E := Ω) hr) ≃
      factorRootOrderings (Ω := Ω) Q hr d :=
  (frameFibreEquiv _).trans (Equiv.piCongrRight fun v =>
    Equiv.equivCongr (Equiv.refl _) (numberedFibreEquivRoots hf hs hr v))

omit [Fintype Ω] in
@[simp] theorem frameEquivFactorRoots_apply
    (u : Frame (@Prod.fst (Fin (r+1)) (Fin d)) (numberedLabel hf hs (E := Ω) hr))
    (v : Fin (r+1)) (a : Fin d) :
    (frameEquivFactorRoots hf hs hr u v a : Ω) = (u.val (v,a) : Ω) := rfl

/-- Tuples of orderings of the actual conjugate factors, subject to the raw
coordinatewise power equations for n iterations of the twisted Frobenius. -/
abbrev twistedFactorRootOrderings (Q : L[X]) (hr : finrank K L = r+1)
    (τ : Equiv.Perm (Fin (r+1) × Fin d)) (n : ℕ) :=
  {e : factorRootOrderings (Ω := Ω) Q hr d // ∀ a : Fin (r+1) × Fin d,
    (e a.1 a.2 : Ω) ^ (Nat.card K ^ n) = (e (τ a).1 (τ a).2 : Ω)}

/-- The factor-by-factor root coordinates have the same Frobenius equations
as the full labelled frame, even when τ exchanges residue fibres. -/
def twistEquivFactorRootOrderings (τ : Equiv.Perm (Fin (r+1) × Fin d)) (n : ℕ) :
    TwistedRootFrame P Prod.fst (numberedLabel hf hs (E := Ω) hr) τ n ≃
      twistedFactorRootOrderings (Ω := Ω) Q hr τ n :=
  (frameEquivFactorRoots hf hs hr).subtypeEquiv (fun _ => Iff.rfl)

end Factors

section Cubics

open MixedSpecialization

variable {K I : Type*} [Field K] [Fintype K] [Fintype I] (L : I → Type*) [∀ i, Field (L i)]
  [∀ i, Finite (L i)] [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)] [∀ i, IsGalois K (L i)]
  (Ω : Type*) [Field Ω] [Fintype Ω] [Algebra K Ω]
  [∀ i, Algebra (L i) Ω] [∀ i, IsScalarTower K (L i) Ω]

/-- Independent root orderings of every conjugate factor of a specified cubic
in Ω, with the canonical twisted Frobenius acting on their indices. -/
abbrev factorCubicFibre (G : (i : I) → (L i)[X][X]) (d : I → ℕ)
    (c : SquarefreeCubics (fun i => orbitPolynomial K (G i))) :=
  (i : I) → let r := finrank K (L i) - 1
    let hr : finrank K (L i) = r+1 := (Nat.sub_add_cancel finrank_pos).symm
    twistedFactorRootOrderings (Ω := Ω) ((G i).eval ((polynomial c.val).map (algebraMap K (L i))))
      hr (cyclicRotation (d i) r).val 1

/-- The total family of ordered factor roots over the squarefree cubic chart. -/
abbrev factorCubicTwist (G : (i : I) → (L i)[X][X]) (d : I → ℕ) :=
  (c : SquarefreeCubics (fun i => orbitPolynomial K (G i))) × factorCubicFibre L Ω G d c

/-- Count the original arithmetic twist by the independent conjugate-factor
root coordinates of all the cubics simultaneously in Ω. -/
def orbitCubicTwistEquivFactorRoots (G : (i : I) → (L i)[X][X]) (d : I → ℕ)
    (hΩ : ∀ (c : SquarefreeCubics (fun i => orbitPolynomial K (G i))) (i : I),
      (((orbitPolynomial K (G i)).eval (polynomial c.val)).map (algebraMap K Ω)).Splits) :
    orbitCubicTwist (K := K) L G d ≃ factorCubicTwist (K := K) L Ω G d :=
  (orbitCubicTwistEquivCommon L Ω G d hΩ).trans <| Equiv.sigmaCongrRight fun c =>
    Equiv.piCongrRight fun i => twistEquivFactorRootOrderings
      (specialization_isOrbitProduct (G i) (polynomial c.val)) (c.property.2 i)
      (Nat.sub_add_cancel finrank_pos).symm _ 1

end Cubics
end
end HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

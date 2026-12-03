import HereditaryAtomicity.PrimeCounterexample.HayesFixedDescent
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Frobenius rational parameters on a principal open of cubic coefficient space -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedTaggedBaseRationalPoints

variable {ι E : Type*} [Field E]
variable (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [Algebra E Ω]
variable (g : MvPolynomial ι E)

/-- A tuple in the rational parameter field on which the open parameter evaluates nonzero. -/
abbrev OpenTuple :=
  {a : ι → F // MvPolynomial.aeval (R := E) (fun i => algebraMap F Ω (a i)) g ≠ 0}

/-- A point of the open parameter scheme compatible with the two Frobenius maps. -/
abbrev Compatible (β : Localization.Away g →+* Localization.Away g) :=
  {c : Localization.Away g →ₐ[E] Ω // ∀ b, c (β b) = (c b) ^ Fintype.card F}

/-- The image of a variable on the principal open. -/
abbrev parameterCoord (i : ι) : Localization.Away g :=
  algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i)

private theorem ext_coords {c t : Localization.Away g →ₐ[E] Ω}
    (h : ∀ i, c (parameterCoord g i) = t (parameterCoord g i)) : c = t := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers g)
  apply MvPolynomial.ringHom_ext
  · intro a
    exact (c.commutes a).trans (t.commutes a).symm
  · exact h

private theorem eval_polynomial (c : Localization.Away g →ₐ[E] Ω) (s : MvPolynomial ι E) :
    MvPolynomial.aeval (R := E) (fun i => c (parameterCoord g i)) s =
      c (algebraMap (MvPolynomial ι E) _ s) := by
  let f := c.comp (IsScalarTower.toAlgHom E (MvPolynomial ι E) (Localization.Away g))
  have e : MvPolynomial.aeval (R := E) (fun i => c (parameterCoord g i)) = f :=
    MvPolynomial.algHom_ext (fun i => MvPolynomial.aeval_X _ _)
  exact DFunLike.congr_fun e s

/-- Evaluation of a rational tuple on the principal open. -/
def specialize (a : OpenTuple F Ω g) : Localization.Away g →ₐ[E] Ω :=
  IsLocalization.Away.liftAlgHom g (isUnit_iff_ne_zero.mpr a.property)

omit [Fintype F] in
@[simp] theorem specialize_x (a : OpenTuple F Ω g) (i : ι) :
    specialize F Ω g a (parameterCoord g i) = algebraMap F Ω (a.val i) := by
  let ev := MvPolynomial.aeval (R := E) (fun i => algebraMap F Ω (a.val i))
  have hu : IsUnit (ev.toRingHom g) := isUnit_iff_ne_zero.mpr a.property
  change IsLocalization.Away.lift g hu (algebraMap (MvPolynomial ι E) (Localization.Away g) (MvPolynomial.X i)) = _
  rw [IsLocalization.Away.lift_eq]
  exact MvPolynomial.aeval_X _ _

private theorem compatible_iff
    (β : Localization.Away g →+* Localization.Away g)
    (hC : ∀ a : E, β (algebraMap E _ a) = algebraMap E _ (a ^ Fintype.card F))
    (hX : ∀ i, β (parameterCoord g i) = parameterCoord g i)
    (c : Localization.Away g →ₐ[E] Ω) :
    (∀ b, c (β b) = (c b) ^ Fintype.card F) ↔
      ∀ i, (c (parameterCoord g i)) ^ Fintype.card F = c (parameterCoord g i) := by
  constructor
  · intro h i
    simpa only [hX] using (h (parameterCoord g i)).symm
  · intro h
    let φ := (FiniteField.frobeniusAlgHom F Ω).toRingHom
    have he : c.toRingHom.comp β = φ.comp c.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers g)
      apply MvPolynomial.ringHom_ext
      · intro r
        change c (β (algebraMap E _ r)) = (c (algebraMap E _ r)) ^ Fintype.card F
        rw [hC, c.commutes, c.commutes, map_pow]
      · intro i
        change c (β (parameterCoord g i)) = (c (parameterCoord g i)) ^ Fintype.card F
        rw [hX, h]
    exact DFunLike.congr_fun he

private def tupleOfPoint (β : Localization.Away g →+* Localization.Away g)
    (hX : ∀ i, β (parameterCoord g i) = parameterCoord g i)
    (c : Compatible F Ω g β) (i : ι) : F :=
  Classical.choose ((pow_card_eq_self_iff_mem_range F _).mp
    (by simpa only [hX] using (c.property (parameterCoord g i)).symm))

private theorem tupleOfPoint_spec (β : Localization.Away g →+* Localization.Away g)
    (hX : ∀ i, β (parameterCoord g i) = parameterCoord g i) (c : Compatible F Ω g β) (i : ι) :
    algebraMap F Ω (tupleOfPoint F Ω g β hX c i) = c.val (parameterCoord g i) :=
  Classical.choose_spec ((pow_card_eq_self_iff_mem_range F _).mp
    (by simpa only [hX] using (c.property (parameterCoord g i)).symm))

/-- Equivariant geometric points correspond to the rational tuples on the same principal open. -/
def rationalPointsEquiv (β : Localization.Away g →+* Localization.Away g)
    (hC : ∀ a : E, β (algebraMap E _ a) = algebraMap E _ (a ^ Fintype.card F))
    (hX : ∀ i, β (parameterCoord g i) = parameterCoord g i) :
    Compatible F Ω g β ≃ OpenTuple F Ω g where
  toFun c := ⟨tupleOfPoint F Ω g β hX c, by
    simp only [tupleOfPoint_spec, eval_polynomial]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map c.val).ne_zero⟩
  invFun a := ⟨specialize F Ω g a, (compatible_iff F Ω g β hC hX _).mpr (fun i => by
    rw [specialize_x, ← map_pow, FiniteField.pow_card])⟩
  left_inv c := by
    apply Subtype.ext
    apply ext_coords
    intro i
    exact (specialize_x F Ω g _ i).trans (tupleOfPoint_spec F Ω g β hX c i)
  right_inv a := by
    apply Subtype.ext
    funext i
    apply (algebraMap F Ω).injective
    exact (tupleOfPoint_spec F Ω g β hX _ i).trans (specialize_x F Ω g a i)

theorem rationalPointsEquiv_coord (β : Localization.Away g →+* Localization.Away g)
    (hC : ∀ a : E, β (algebraMap E _ a) = algebraMap E _ (a ^ Fintype.card F))
    (hX : ∀ i, β (parameterCoord g i) = parameterCoord g i) (c : Compatible F Ω g β) (i : ι) :
    algebraMap F Ω ((rationalPointsEquiv F Ω g β hC hX c).val i) =
      c.val (parameterCoord g i) :=
  tupleOfPoint_spec F Ω g β hX c i

/-- An iterate of a coefficient automorphism acts on scalar constants by the
same iterate and fixes all variables. -/
def rationalPointsEquivPow (β : Localization.Away g ≃+* Localization.Away g)
    (α : E ≃+* E) (N : ℕ) (hα : ∀ a, (α ^ N) a = a ^ Fintype.card F)
    (hC : ∀ a : E, β (algebraMap E _ a) = algebraMap E _ (α a))
    (hX : ∀ i, β (parameterCoord g i) = parameterCoord g i) :
    Compatible F Ω g (β ^ N).toRingHom ≃ OpenTuple F Ω g := by
  apply rationalPointsEquiv
  · intro a
    change (β ^ N) (algebraMap E _ a) = algebraMap E _ (a ^ Fintype.card F)
    rw [← hα]
    clear hα
    induction N with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', RingAut.mul_apply, RingAut.mul_apply, ih, hC]
  · intro i
    change (β ^ N) (parameterCoord g i) = parameterCoord g i
    clear hα
    induction N with
    | zero => rfl
    | succ n ih => rw [pow_succ', RingAut.mul_apply, ih, hX]

end HereditaryAtomicity.PrimeCounterexample.MixedTaggedBaseRationalPoints

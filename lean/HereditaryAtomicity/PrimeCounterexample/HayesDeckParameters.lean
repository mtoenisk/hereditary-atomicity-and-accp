import HereditaryAtomicity.PrimeCounterexample.HayesBaseChange
import Mathlib.FieldTheory.Finite.Basic

/-!
# Rational parameters of deck translations on the affine Lang curve

A finite jet separates into its invertible constant and a principal unit.
The former multiplies the Laurent coordinate, and the latter acts on the
normalized trailing chain.
-/

namespace HereditaryAtomicity.PrimeCounterexample

variable {k F : Type*} [Field k] [Field F]

/-- Embed a scalar unit in the truncated unit group. -/
noncomputable def constantTruncatedUnit (k : Type*) [Field k] (r : ℕ) :
    kˣ →* (TruncatedCoefficients k r)ˣ :=
  Units.map (AdjoinRoot.of _).toMonoidHom

theorem truncatedConstant_constantUnit (r : ℕ) (a : kˣ) :
    Units.map (truncatedConstant k r).toMonoidHom (constantTruncatedUnit k r a) = a := by
  apply Units.ext
  change truncatedConstant k r (AdjoinRoot.of _ a.val) = a.val
  simp [truncatedConstant]

/-- Remove the constant coefficient from a truncated unit. -/
noncomputable def principalPart (k : Type*) [Field k] (r : ℕ) :
    (TruncatedCoefficients k r)ˣ →* (Units.map (truncatedConstant k r).toMonoidHom).ker :=
  let ε := Units.map (truncatedConstant k r).toMonoidHom
  let u : (TruncatedCoefficients k r)ˣ →* (TruncatedCoefficients k r)ˣ :=
    MonoidHom.id _ / (constantTruncatedUnit k r).comp ε
  { toFun := fun a => ⟨u a, by
      change ε (a / constantTruncatedUnit k r (ε a)) = 1
      rw [_root_.map_div, truncatedConstant_constantUnit, div_self']⟩
    map_one' := Subtype.ext (map_one u)
    map_mul' := fun a b => Subtype.ext (map_mul u a b) }

theorem constantUnit_mul_principalPart (r : ℕ) (a : (TruncatedCoefficients k r)ˣ) :
    constantTruncatedUnit k r (Units.map (truncatedConstant k r).toMonoidHom a) *
      (principalPart k r a).val = a := by
  change _ * (a / _) = a
  exact mul_div_cancel _ _

theorem map_constantTruncatedUnit (φ : k →+* F) (r : ℕ) (a : kˣ) :
    Units.map (truncatedCoefficientsMap φ r).toMonoidHom (constantTruncatedUnit k r a) =
      constantTruncatedUnit F r (Units.map φ.toMonoidHom a) := by
  apply Units.ext
  change truncatedCoefficientsMap φ r (AdjoinRoot.of _ a.val) = AdjoinRoot.of _ (φ a.val)
  exact AdjoinRoot.map_of φ _ _ _ _

theorem map_truncatedUnitConstant (φ : k →+* F) (r : ℕ) (u : (TruncatedCoefficients k r)ˣ) :
    Units.map (truncatedConstant F r).toMonoidHom (Units.map (truncatedCoefficientsMap φ r).toMonoidHom u) =
      Units.map φ.toMonoidHom (Units.map (truncatedConstant k r).toMonoidHom u) :=
  Units.ext (truncatedConstant_map φ r u.val)

theorem map_principalPart (φ : k →+* F) (r : ℕ) (u : (TruncatedCoefficients k r)ˣ) :
    Units.map (truncatedCoefficientsMap φ r).toMonoidHom (principalPart k r u).val =
      (principalPart F r (Units.map (truncatedCoefficientsMap φ r).toMonoidHom u)).val := by
  let f := Units.map (truncatedCoefficientsMap φ r).toMonoidHom
  change f (u / constantTruncatedUnit k r (Units.map (truncatedConstant k r).toMonoidHom u)) =
    f u / constantTruncatedUnit F r (Units.map (truncatedConstant F r).toMonoidHom (f u))
  rw [_root_.map_div f, map_constantTruncatedUnit, map_truncatedUnitConstant]

/-- The scalar by which a deck element multiplies the distinguished torus variable. -/
noncomputable def hayesDeckConstant (k : Type*) [Field k] (l r : ℕ) :
    HayesClassGroup k l r →* kˣ :=
  (Units.map (truncatedConstant k r).toMonoidHom).comp (MonoidHom.snd _ _)

theorem hayesDeckConstant_pow [Fintype k] (l r : ℕ) (a : HayesClassGroup k l r) :
    hayesDeckConstant k l r a ^ (Fintype.card k - 1) = 1 := by
  classical
  simpa only [Fintype.card_units] using (pow_card_eq_one (x := hayesDeckConstant k l r a))

end HereditaryAtomicity.PrimeCounterexample

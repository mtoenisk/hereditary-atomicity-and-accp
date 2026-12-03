import HereditaryAtomicity.PrimeCounterexample.ArtinSchreierPointMap
import HereditaryAtomicity.PrimeCounterexample.HayesDeckParameters
import HereditaryAtomicity.PrimeCounterexample.HayesChainDeck

/-!
# Action of the rational Hayes group on the affine equations

Translation multiplies the Laurent variable by the constant of the finite
jet. Its two principal parts multiply the truncated series encoding the two
Artin–Schreier chains. Both powers of the Laurent variable appearing in the
equations are fixed by the rational constant.
-/

namespace HereditaryAtomicity.PrimeCounterexample

variable {k R S : Type*} [Field k] [Fintype k] [CommRing R] [Algebra k R]
variable [CommRing S] [Algebra k S] {l r : ℕ}

/-- The action in the normalized affine coordinates, before imposing the equations. -/
noncomputable def hayesDeckCoordinates (a : HayesClassGroup k l r)
    (z : Rˣ × (Fin l → R) × (Fin r → R)) : Rˣ × (Fin l → R) × (Fin r → R) :=
  (Units.map (algebraMap k R).toMonoidHom (hayesDeckConstant k l r a) * z.1,
    hayesChainDeckTransform a.1 z.2.1, hayesChainDeckTransform (principalPart k r a.2) z.2.2)

private theorem translated_power_eq (d x : Rˣ) (n : ℕ) (hd : d ^ n = 1) :
    ((d * x : Rˣ) : R) ^ n = (x : R) ^ n := by
  rw [Units.val_mul, mul_pow, ← Units.val_pow_eq_pow_val, hd, Units.val_one, one_mul]

/-- A rational Hayes translation preserves both affine chain equations over
every algebra of the coefficient field. -/
noncomputable def hayesDeckPoint (a : HayesClassGroup k l r)
    (z : HayesArtinSchreierPoints R (Fintype.card k) l r) :
    HayesArtinSchreierPoints R (Fintype.card k) l r :=
  ⟨hayesDeckCoordinates a z.val, by
    let d := Units.map (algebraMap k R).toMonoidHom (hayesDeckConstant k l r a)
    let n := Fintype.card k - 1
    have hd : d ^ n = 1 := by
      change (Units.map _ _) ^ n = 1
      rw [← map_pow, show (hayesDeckConstant k l r a) ^ n = 1 from hayesDeckConstant_pow l r a, map_one]
    have hinv : (d⁻¹) ^ n = 1 := by rw [inv_pow, hd, inv_one]
    constructor
    · change HayesArtinSchreierChain _ (((d * z.val.1 : Rˣ) : R)^n) _
      rw [translated_power_eq d _ n hd]
      exact hayesChainDeckTransform_preserves a.1 z.property.1
    · change HayesArtinSchreierChain _ ((((d * z.val.1)⁻¹ : Rˣ) : R)^n) _
      rw [mul_inv, translated_power_eq d⁻¹ _ n hinv]
      exact hayesChainDeckTransform_preserves (principalPart k r a.2) z.property.2⟩

theorem hayesDeckPoint_one (z : HayesArtinSchreierPoints R (Fintype.card k) l r) :
    hayesDeckPoint (k := k) 1 z = z := by
  apply Subtype.ext
  rcases z with ⟨⟨x,u,v⟩, h⟩
  change (Units.map (algebraMap k R).toMonoidHom (hayesDeckConstant k l r 1) * x,
    hayesChainDeckTransform (k := k) 1 u, hayesChainDeckTransform (principalPart k r 1) v) = _
  rw [map_one, map_one, one_mul, hayesChainDeckTransform_one, map_one, hayesChainDeckTransform_one]

theorem hayesDeckPoint_mul (a b : HayesClassGroup k l r)
    (z : HayesArtinSchreierPoints R (Fintype.card k) l r) :
    hayesDeckPoint (a*b) z = hayesDeckPoint a (hayesDeckPoint b z) := by
  apply Subtype.ext
  change hayesDeckCoordinates (a*b) z.val = hayesDeckCoordinates a (hayesDeckCoordinates b z.val)
  simp only [hayesDeckCoordinates, map_mul, mul_assoc, Prod.fst_mul, Prod.snd_mul,
    hayesChainDeckTransform_mul]

/-- Rational deck translations commute with evaluation in every coefficient algebra. -/
theorem hayesDeckPoint_map (ψ : R →ₐ[k] S) (a : HayesClassGroup k l r)
    (z : HayesArtinSchreierPoints R (Fintype.card k) l r) :
    hayesArtinSchreierPointsMap ψ.toRingHom (hayesDeckPoint a z) =
      hayesDeckPoint a (hayesArtinSchreierPointsMap ψ.toRingHom z) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change ψ (algebraMap k R (hayesDeckConstant k l r a).val * z.val.1.val) =
      algebraMap k S (hayesDeckConstant k l r a).val * ψ z.val.1.val
    rw [_root_.map_mul, ψ.commutes]
  · exact Prod.ext (hayesChainDeckTransform_map ψ a.1 z.val.2.1)
      (hayesChainDeckTransform_map ψ (principalPart k r a.2) z.val.2.2)

/-- Translation is invertible, with the inverse supplied by the inverse class. -/
noncomputable def hayesDeckPointEquiv (a : HayesClassGroup k l r) :
    HayesArtinSchreierPoints R (Fintype.card k) l r ≃ HayesArtinSchreierPoints R (Fintype.card k) l r where
  toFun := hayesDeckPoint a
  invFun := hayesDeckPoint a⁻¹
  left_inv z := by rw [← hayesDeckPoint_mul, inv_mul_cancel, hayesDeckPoint_one]
  right_inv z := by rw [← hayesDeckPoint_mul, mul_inv_cancel, hayesDeckPoint_one]

end HereditaryAtomicity.PrimeCounterexample

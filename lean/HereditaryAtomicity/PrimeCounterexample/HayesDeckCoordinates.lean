import HereditaryAtomicity.PrimeCounterexample.HayesChainDeck
import HereditaryAtomicity.PrimeCounterexample.HayesDeckParameters
import HereditaryAtomicity.PrimeCounterexample.HayesArtinSchreierPoints

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial

variable {k F : Type*} [Field k] [Field F]

/-- Scalar truncated units multiply every coefficient by that scalar. -/
theorem truncatedCoeffVector_constantUnit_mul (r : ℕ) (a : Fˣ) (z : TruncatedCoefficients F r)
    (i : Fin (r+1)) :
    truncatedCoeffVector F r ((constantTruncatedUnit F r a).val * z) i =
      (a : F) * truncatedCoeffVector F r z i := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
  change truncatedCoeffVector F r (AdjoinRoot.mk _ (C (a : F)) * AdjoinRoot.mk _ f) i = _
  rw [← map_mul, truncatedCoeffVector_mk, truncatedCoeffVector_mk, coeff_C_mul]

/-- The torus coordinate in the normalized chain description is the deck constant. -/
theorem hayesDeckConstant_eq_normalized (l r : ℕ) (h : HayesClassGroup F l r) :
    hayesDeckConstant F l r h = (hayesNormalizedCoordinates F l r h).1 := by
  apply Units.ext
  change truncatedConstant F r h.2.val = ((hayesClassCoordinates F l r h).2.1 : F)
  rw [← truncatedCoeffVector_zero_eq_constant, hayesClassCoordinates_bottom, Fin.cons_zero]

/-- Removing the finite constant from the bottom unit gives exactly the normalized bottom chain. -/
theorem principalPart_coeffVector_eq_normalized (l r : ℕ) (h : HayesClassGroup F l r) :
    truncatedCoeffVector F r (principalPart F r h.2).val.val =
      Fin.cons 1 (hayesNormalizedCoordinates F l r h).2.2 := by
  have hfac : (principalPart F r h.2).val =
      constantTruncatedUnit F r (hayesDeckConstant F l r h)⁻¹ * h.2 := by
    change h.2 / constantTruncatedUnit F r (hayesDeckConstant F l r h) = _
    rw [div_eq_mul_inv, map_inv, mul_comm]
  rw [hfac]
  funext i
  change truncatedCoeffVector F r ((constantTruncatedUnit F r (hayesDeckConstant F l r h)⁻¹).val * h.2.val) i = _
  rw [truncatedCoeffVector_constantUnit_mul, hayesDeckConstant_eq_normalized, hayesClassCoordinates_bottom]
  refine Fin.cases ?_ (fun _ => ?_) i
  · rw [Fin.cons_zero, Fin.cons_zero, Units.val_inv_eq_inv_val]
    exact inv_mul_cancel₀ (hayesClassCoordinates F l r h).2.1.ne_zero
  · rw [Fin.cons_succ, Fin.cons_succ, Units.val_inv_eq_inv_val]
    simp only [hayesNormalizedCoordinates, Equiv.trans_apply]
    rcases hayesClassCoordinates F l r h with ⟨u, x, b⟩
    rfl

/-- Translation by a rational Hayes class on the geometric group is the deck
coordinate action on the scalar and on both normalized chains. -/
theorem hayesNormalizedCoordinates_deck_mul [Algebra k F] (l r : ℕ)
    (a : HayesClassGroup k l r) (h : HayesClassGroup F l r) :
    hayesNormalizedCoordinates F l r (hayesClassMap (algebraMap k F) l r a * h) =
      (Units.map (algebraMap k F).toMonoidHom (hayesDeckConstant k l r a) *
          (hayesNormalizedCoordinates F l r h).1,
        hayesChainDeckTransform a.1 (hayesNormalizedCoordinates F l r h).2.1,
        hayesChainDeckTransform (principalPart k r a.2) (hayesNormalizedCoordinates F l r h).2.2) := by
  let φ := algebraMap k F
  let b := hayesClassMap φ l r a * h
  apply Prod.ext
  · rw [← hayesDeckConstant_eq_normalized, map_mul, ← hayesDeckConstant_eq_normalized l r h]
    exact congrArg (· * hayesDeckConstant F l r h) (map_truncatedUnitConstant φ r a.2)
  apply Prod.ext
  · have htop (g : HayesClassGroup F l r) : truncatedCoeffVector F l g.1.val.val =
        Fin.cons 1 (hayesNormalizedCoordinates F l r g).2.1 := hayesClassCoordinates_top l r g
    have hvec := (htop b).symm.trans (truncatedCoeffVector_deckTransform a.1 h.1.val
      (hayesNormalizedCoordinates F l r h).2.1 (htop h))
    funext i
    simpa only [Fin.cons_succ] using congrFun hvec i.succ
  · let f := Units.map (truncatedCoefficientsMap φ r).toMonoidHom
    have hpart : (principalPart F r b.2).val = f (principalPart k r a.2).val * (principalPart F r h.2).val := by
      change (principalPart F r (f a.2 * h.2)).val = _
      calc
        _ = (principalPart F r (f a.2)).val * (principalPart F r h.2).val :=
          congrArg Subtype.val (map_mul (principalPart F r) (f a.2) h.2)
        _ = _ := congrArg (· * (principalPart F r h.2).val) (map_principalPart φ r a.2).symm
    have hv := principalPart_coeffVector_eq_normalized l r b
    rw [hpart] at hv
    have hvec := hv.symm.trans (truncatedCoeffVector_deckTransform (principalPart k r a.2)
      (principalPart F r h.2).val (hayesNormalizedCoordinates F l r h).2.2
      (principalPart_coeffVector_eq_normalized l r h))
    funext i
    simpa only [Fin.cons_succ] using congrFun hvec i.succ

end HereditaryAtomicity.PrimeCounterexample

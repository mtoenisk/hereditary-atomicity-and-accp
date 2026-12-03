import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

/-! # The native eliminant equation of the selected affine component

The two equalities in the embedded field recover the eliminant over
every coefficient stage carrying the actual old functions and constants.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open Polynomial MixedAdaptiveTower IdealEndpointGluing TwoEndpointProjection
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
  {S : Subring U} {ℓ i s : ℕ} {Z : Stage p S ℓ i} {u : Fin s → S} {B : Prepared Z.base u}
  {q : ℕ} {H : MvPolynomial (Fin 4) (ConstantClosure p)} (Y : Selected Z B q H)

/-- In the ambient field, the selected element is a root of the marked eliminant. -/
theorem Selected.ratio_root :
    let F := oldTagged B.T.slots (fun j => (B.T.a j : U))
      ((MixedOrdinary.cubic Y.coeff.1 Y.coeff.2.1 Y.coeff.2.2.1 Y.coeff.2.2.2).map
        ((algebraMap (ConstantClosure p) U).comp Y.K.val.toRingHom))
    aeval (Y.y : U) (eliminant (Z.base.endpoint : U) (B.P.w : U) F B.weights.m B.weights.n q) = 0 := by
  dsimp only
  simp only [eliminant,aeval_def,Algebra.algebraMap_self,eval₂_id,eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  rw [← Y.split,mul_pow,← pow_mul,← Y.m_eq,pow_add]
  linear_combination (Y.y : U)^B.weights.m * Y.ordinary

/-- Transfer to the chart carrying the actual generating functions and the chosen constants. -/
theorem Selected.ratio_root_over {D : Type*} [CommRing D] [Algebra D U] (t : Z.base.A →+* D)
    (c : Y.K →+* D) (ht : ∀ a : Z.base.A, algebraMap D U (t a) = (a : U))
    (hc : (algebraMap D U).comp c = (algebraMap (ConstantClosure p) U).comp Y.K.val.toRingHom) :
    let F := oldTagged B.T.slots (fun j => t (B.T.a j))
      ((MixedOrdinary.cubic Y.coeff.1 Y.coeff.2.1 Y.coeff.2.2.1 Y.coeff.2.2.2).map c)
    aeval (Y.y : U) (eliminant (t Z.base.endpoint) (t B.P.w) F B.weights.m B.weights.n q) = 0 := by
  dsimp only
  rw [← aeval_map_algebraMap U]
  simpa only [eliminant,oldTagged,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_sum,Polynomial.map_C,Polynomial.map_X,Polynomial.map_sub,Polynomial.map_map,
    RingHom.map_pow,ht,hc] using Y.ratio_root

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

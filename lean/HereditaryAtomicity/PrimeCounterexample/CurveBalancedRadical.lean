import HereditaryAtomicity.PrimeCounterexample.CurveBalancedModel
import HereditaryAtomicity.PrimeCounterexample.CurveStageDedekind

/-! # Reduced pullbacks of affine divisors in a balanced preparation -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open CharTwoCounterexample IsDedekindDomain

variable {p : ℕ} [Fact p.Prime] {S T : Stage (CurveSeed.Ring p) (CommonField p) p}
variable {a : S.Request}

attribute [local instance] Stage.dedekind

/-- The actual inclusion of a balanced model pulls back every nonzero
radical ideal to a radical ideal, including divisors unrelated to its
request or current endpoint. -/
theorem BalancedRoundModel.map_radical (M : BalancedRoundModel p S T a) (h : S.ring ≤ T.ring)
    (I : Ideal S.ring) (hI : I.IsRadical) (h0 : I ≠ ⊥) :
    (I.map (Subalgebra.inclusion h).toRingHom).IsRadical := by
  let : CharP S.ring p := S.ring.val.toRingHom.charP Subtype.val_injective p
  obtain ⟨hsum, _, _, _, hnd, hm, hn⟩ := M.exponents
  let := BalancedCover.etale p a.val hm hn hnd (hsum ▸ dvd_mul_right p M.auxPrime)
  let e := M.affine.toRingEquiv
  have hcomp : e.toRingHom.comp (algebraMap S.ring (FactorCover.Ring a.val M.m M.n)) =
      (Subalgebra.inclusion h).toRingHom := RingHom.ext fun x => Subtype.ext (M.fixes x)
  rw [← hcomp, ← Ideal.map_map]
  have ht := radical_map_of_unramified_curve (B := FactorCover.Ring a.val M.m M.n) hI h0
  exact (Ideal.comap_symm (I := I.map (algebraMap S.ring (FactorCover.Ring a.val M.m M.n))) e) ▸
    ht.comap (f := e.symm)

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

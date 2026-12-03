import HereditaryAtomicity.PrimeCounterexample.CurveBalancedSuccessor
import HereditaryAtomicity.PrimeCounterexample.OrdinaryProtected
import HereditaryAtomicity.PrimeCounterexample.CurveStagePoints
import Mathlib.RingTheory.Etale.Kaehler

/-! # Noncritical endpoint points in the balanced cover -/

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open TensorProduct OrdinaryPresentation

/-- A formally étale map preserves noncriticality of a base function at
every point above a noncritical geometric point. -/
theorem noncritical_of_etale {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallySmooth k A] [Algebra.FormallyEtale A B]
    (α : A →ₐ[k] AlgebraicClosure k) (β : B →ₐ[k] AlgebraicClosure k)
    (hab : ∀ x : A, β (algebraMap A B x) = α x) (e : A) (he : ¬ CriticalAt α e) :
    ¬ CriticalAt β (algebraMap A B e) := by
  let := α.toRingHom.toAlgebra
  obtain ⟨d, hd⟩ := (noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) e).mp he
  let eqv := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A B
  let g := ((AlgebraTensorModule.rid A B B).toLinearMap.comp
    (d.liftKaehlerDifferential.baseChange B)).comp eqv.symm.toLinearMap
  let D := g.compDer (KaehlerDifferential.D k B)
  have hD (x : A) : D (algebraMap A B x) = algebraMap A B (d x) := by
    change (AlgebraTensorModule.rid A B B) ((d.liftKaehlerDifferential.baseChange B)
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A B).symm
        (KaehlerDifferential.D k B (algebraMap A B x)))) = _
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.baseChange_tmul, AlgebraTensorModule.rid_tmul, Derivation.liftKaehlerDifferential_comp_D,
      Algebra.smul_def, mul_one]
  let := β.toRingHom.toAlgebra
  have : Algebra.FormallySmooth k B := Algebra.FormallySmooth.comp k A B
  apply (noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) _).mpr
  refine ⟨D, ?_⟩
  change β (D (algebraMap A B e)) ≠ 0
  rw [hD, hab]
  exact hd

/-- A noncritical geometric endpoint zero on the old stage yields a
noncritical endpoint zero on the realized balanced successor. The new
stage is smooth over the same prime field. -/
theorem balanced_point_and_smooth {p : ℕ} [hp : Fact p.Prime]
    {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] [CharP Ω p]
    (S T : Stage R Ω p) (a : S.Request)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    [Algebra (ZMod p) S.ring] [Algebra (ZMod p) T.ring]
    [Algebra.Smooth (ZMod p) S.ring]
    (ι : CharTwoCounterexample.FactorCover.Ring a.val m n ≃ₐ[R] T.ring)
    (hbase : ∀ r : S.ring, (ι (algebraMap S.ring _ r) : Ω) = r)
    (he : (T.endpoint : Ω) = S.endpoint)
    (hét : Algebra.Etale S.ring (CharTwoCounterexample.FactorCover.Ring a.val m n))
    (α : S.ring →ₐ[ZMod p] AlgebraicClosure (ZMod p))
    (hα : α S.endpoint = 0) (hs : ¬ CriticalAt α S.endpoint) :
    Algebra.Smooth (ZMod p) T.ring ∧
      ∃ β : T.ring →ₐ[ZMod p] AlgebraicClosure (ZMod p),
        β T.endpoint = 0 ∧ ¬ CriticalAt β T.endpoint := by
  let P := CharTwoCounterexample.FactorCover.Ring a.val m n
  let : CharP T.ring p := T.ring.val.toRingHom.charP Subtype.val_injective p
  let : CharP P p := ι.toRingHom.charP ι.injective p
  let : Algebra (ZMod p) P := ZMod.algebra _ _
  have := IsScalarTower.of_algebraMap_eq' (R := ZMod p) (S := S.ring) (A := P)
    (Subsingleton.elim _ _)
  let e := asPrimeAlgEquiv (p := p) ι.toRingEquiv
  have : Algebra.Smooth (ZMod p) P := Algebra.Smooth.comp (ZMod p) S.ring P
  obtain ⟨x, hx⟩ := a.property.1
  obtain ⟨l, _, hl, _, _, _, _, _⟩ := BalancedCover.zero_fibre_lifts α.toRingHom
    (f := a.val) (by change α a.val = 0; rw [hx, map_mul, hα, zero_mul]) hm hn
  let γ := asPrimeAlgHom (p := p) l
  have hγ (r : S.ring) : γ (algebraMap S.ring P r) = α r := DFunLike.congr_fun hl r
  have hnc := noncritical_of_etale α γ hγ S.endpoint hs
  have het : T.endpoint = e (algebraMap S.ring P S.endpoint) :=
    Subtype.ext (he.trans (hbase _).symm)
  refine ⟨Algebra.Smooth.of_equiv e, γ.comp e.symm.toAlgHom, ?_, ?_⟩
  · rw [het]
    change γ (e.symm (e _)) = 0
    rw [e.symm_apply_apply, hγ, hα]
  · rw [het]
    exact noncritical_transfer e γ _ hnc

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

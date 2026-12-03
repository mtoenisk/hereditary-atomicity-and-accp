import HereditaryAtomicity.PrimeCounterexample.CurveOrdinarySuccessor
import HereditaryAtomicity.PrimeCounterexample.CurveStagePoints

/-! # Propagation of a noncritical geometric zero along an ordinary cover -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open OrdinaryPresentation Polynomial
open scoped WithZero Polynomial

variable {p : ℕ} [Fact p.Prime]
variable {A K ι : Type*} [CommRing A] [Field K] [Algebra A K] [Fintype ι]
variable [Algebra (ZMod p) A] [Algebra.Smooth (ZMod p) A]
variable {e : A} {v : Valuation K ℤᵐ⁰} {I : ι ↪ Ideal A}
variable {U : Finset (AlgebraicClosure (ZMod p))ˣ} {round : ℕ}

private theorem maximal_kernel {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (α : A →ₐ[k] AlgebraicClosure k) : (RingHom.ker α.toRingHom).IsMaximal := by
  let := α.toRingHom.toAlgebra
  let : IsScalarTower k A (AlgebraicClosure k) := IsScalarTower.of_algebraMap_eq' α.comp_algebraMap.symm
  let := Algebra.IsIntegral.tower_top (S := A) (T := AlgebraicClosure k) k
  exact Algebra.ker_algebraMap_isMaximal_of_isIntegral A (AlgebraicClosure k)

/-- At the chosen old noncritical zero there is a geometric point on the new
endpoint sheet at which the endpoint again has nonzero differential. -/
theorem CurveEquation.noncritical_lift (Q : CurveEquation p e v I U round)
    (hI : ∀ i, (I i).IsMaximal) (hcover : ∀ q : Ideal A, q.IsMaximal → e ∈ q → ∃ i, q = I i)
    (α : A →ₐ[ZMod p] AlgebraicClosure (ZMod p)) (hz : α e = 0) (hc : ¬ CriticalAt α e) :
    ∃ β : Q.affine →ₐ[ZMod p] AlgebraicClosure (ZMod p),
      β.comp (IsScalarTower.toAlgHom (ZMod p) A Q.affine) = α ∧
      β (endpoint e 0 Q.lower Q.m Q.n) = 0 ∧ ¬ CriticalAt β (endpoint e 0 Q.lower Q.m Q.n) := by
  obtain ⟨ψ,hψ,hx,_⟩ := (Q.lifts α.toRingHom hz).2
  let β := asPrimeAlgHom (p := p) ψ
  have hb : β.comp (IsScalarTower.toAlgHom (ZMod p) A Q.affine) = α := by
    ext a; exact RingHom.congr_fun hψ a
  refine ⟨β,hb,hx,endpoint_not_critical_of_separable e 0 Q.lower Q.m_pos β hx (hb ▸ hc) ?_⟩
  obtain ⟨i,hi⟩ := hcover _ (maximal_kernel α) hz
  rw [hb]
  have hs := Q.specialize_separable α.toRingHom (hI i) hi
  have hz' : α.toRingHom e = 0 := hz
  rw [ordinarySpecialization, ite_eq_left hz'] at hs
  simpa using hs

/-- Transfer the smooth structure and the chosen simple endpoint zero to
the realized copy of the presentation. -/
theorem CurveEquation.smooth_simple_zero_of_equiv {B : Type*} [CommRing B] [Algebra (ZMod p) B]
    (Q : CurveEquation p e v I U round) [Algebra.Smooth (ZMod p) Q.affine]
    (hI : ∀ i, (I i).IsMaximal) (hcover : ∀ q : Ideal A, q.IsMaximal → e ∈ q → ∃ i, q = I i)
    (α : A →ₐ[ZMod p] AlgebraicClosure (ZMod p)) (hz : α e = 0) (hc : ¬ CriticalAt α e)
    (f : Q.affine ≃+* B) (x : B) (hx : f (endpoint e 0 Q.lower Q.m Q.n) = x) :
    Algebra.Smooth (ZMod p) B ∧ ∃ β : B →ₐ[ZMod p] AlgebraicClosure (ZMod p),
      β x = 0 ∧ ¬ CriticalAt β x := by
  let g := asPrimeAlgEquiv (p := p) f
  obtain ⟨ψ,_,hψ,hcrit⟩ := Q.noncritical_lift hI hcover α hz hc
  let β := ψ.comp g.symm.toAlgHom
  have hx' : g (endpoint e 0 Q.lower Q.m Q.n) = x := hx
  refine ⟨Algebra.Smooth.of_equiv g,β,?_,hx' ▸ noncritical_transfer g ψ _ hcrit⟩
  rw [← hx']
  change ψ (g.symm (g (endpoint e 0 Q.lower Q.m Q.n))) = 0
  rwa [g.symm_apply_apply]

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

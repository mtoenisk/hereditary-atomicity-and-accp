import HereditaryAtomicity.PrimeCounterexample.NonnormalOrdinarySmooth
import HereditaryAtomicity.PrimeCounterexample.CurveStagePoints

/-! # Tangent control on the realized ordinary normalization -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial OrdinaryPresentation
open scoped Polynomial

/-- On the actual normal ordinary ring each marked nonzero ratio is an
étale coordinate. The old and new points are identified by the very
isomorphism of signed presentations used for the physical extension. -/
theorem ordinary_noncritical_in_chosen_model {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.FormallySmooth k A]
    (p : ℕ) [CharP A p] (z e U : A) (G : A[X]) (m n s : ℕ)
    (hcoeff : ∀ j,∃ a : A,G.coeff j=a^p) (he : ∃ t : A,e=t^p)
    (mark : ∀ α : A →ₐ[k] AlgebraicClosure k,α z=0 → ¬ CriticalAt α U)
    [Algebra.FormallySmooth k (Ring e 0 (G+C U*X^s) m n)]
    (j : Ring e 0 (G+C U*X^s) m n ≃ₐ[A] B) (y : B)
    (hy : j (ratio e 0 (G+C U*X^s) m n)=y)
    (β : B →ₐ[k] AlgebraicClosure k) (hz : β (algebraMap A B z)=0) (hβ : β y≠0) :
    ¬CriticalAt β y := by
  let J := j.restrictScalars k
  let α := β.comp J.toAlgHom
  let t := ratio e 0 (G+C U*X^s) m n
  have hu : α t≠0 := by
    change β (j t)≠0
    rwa [hy]
  have hU := mark (α.comp (IsScalarTower.toAlgHom k A _)) (by
    change β (j (algebraMap A _ z))=0
    rwa [j.commutes])
  have hc := ratio_not_critical_of_pure_slot p e 0 U G m n s hcoeff (fun D => by
    obtain ⟨a,rfl⟩ := he
    simp [Derivation.leibniz_pow,nsmul_eq_mul]) (fun D => D.map_zero) α hu hU
  have hh := CurveSchedule.noncritical_transfer J α t hc
  have H : α.comp J.symm.toAlgHom=β := by
    ext a
    exact congrArg β (J.apply_symm_apply a)
  rw [H] at hh
  exact hy ▸ hh

end HereditaryAtomicity.PrimeCounterexample

import HereditaryAtomicity.PrimeCounterexample.OrdinarySmooth

/-! # Transporting geometric points and their noncritical endpoint zeros -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open OrdinaryPresentation

/-- Ring maps in characteristic p fix the prime field. -/
def asPrimeAlgHom {p : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] (f : A →+* B) : A →ₐ[ZMod p] B :=
  ⟨f, fun x => RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap (ZMod p) A))
    (algebraMap (ZMod p) B)) x⟩

/-- Every ring equivalence of prime-field algebras is a prime-field equivalence. -/
def asPrimeAlgEquiv {p : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] (f : A ≃+* B) : A ≃ₐ[ZMod p] B :=
  AlgEquiv.ofRingEquiv (f := f) (asPrimeAlgHom f.toRingHom).commutes

/-- Transporting a simple geometric zero along an isomorphism preserves its
nonzero cotangent differential. -/
theorem noncritical_transfer {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FormallySmooth k A]
    (f : A ≃ₐ[k] B) (α : A →ₐ[k] AlgebraicClosure k) (e : A) (h : ¬ CriticalAt α e) :
    ¬ CriticalAt (α.comp f.symm.toAlgHom) (f e) := by
  let β := α.comp f.symm.toAlgHom
  let := α.toRingHom.toAlgebra
  let := β.toRingHom.toAlgebra
  obtain ⟨d,hd⟩ := (noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) e).mp h
  let g : B →ₗ[k] B := (f.toLinearMap.comp d.toLinearMap).comp f.symm.toLinearMap
  let D : Derivation k B B := Derivation.mk' g (fun a b => by
    simp [g, Derivation.leibniz, smul_eq_mul])
  let := Algebra.FormallySmooth.of_equiv f
  apply (noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) (f e)).mpr
  refine ⟨D, ?_⟩
  change α (f.symm (f (d (f.symm (f e))))) ≠ 0
  simpa only [AlgEquiv.symm_apply_apply] using (show α (d e) ≠ 0 from hd)

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

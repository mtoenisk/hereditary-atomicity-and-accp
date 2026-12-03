import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointProbeRequests
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointReservedComponent

/-! # A single arithmetic request for the selected marked round

The finite set of requests depends on the old state and finitely many
protected equations. Every selected cubic meeting those requests controls
the generic fibre on every component over its actual final constants.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open CharTwoCounterexample Polynomial IntermediateField MixedAdaptiveTower MixedSpecialization
  IdealEndpointFibreDegrees MixedConstantChoice IdealEndpointDivisorFraction
  IdealEndpointGeometricLabel
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {ℓ s i : ℕ} (Z : Stage p S ℓ i) (u : Fin s → S)

private local instance : Algebra Z.base.k Z.base.A := (oldConstant Z.base).toAlgebra

set_option maxHeartbeats 1000000 in
/-- Use these maps in the prepared round's extraPoints. All four coefficients
and the marked power generator in the conclusion are the actual selected ones. -/
theorem exists_final_residue_requests [Algebra.FiniteType ℤ S] (fs : Finset Z.base.A) :
    ∃ pts : Finset (Z.base.A →+* ConstantClosure p), ∀ (B : Prepared Z.base u) (q : ℕ)
      (H : MvPolynomial (Fin 4) (ConstantClosure p)) (Y : Selected Z B q H),
      pts ⊆ B.P.points → ∀ (C : ℕ → IntermediateField Y.K (ConstantClosure p)) (hC : Monotone C),
      C 0 = ⊥ → (∀ j, let d := relativeDegree (hC (Nat.le_succ j))
        d.Prime ∧ d ∉ (Module.finrank Y.K (reserve B.P Y.K Y.coeff B.weights.m B.weights.n)).primeFactors) →
      let Λ := (⨆ j, C j : IntermediateField Y.K (ConstantClosure p))
      ∀ (Q : Ideal (Λ ⊗[Z.base.k] Z.base.A)) [Q.IsPrime], Q.height ≤ 1 →
        (∃ f ∈ fs, f ≠ 0 ∧ (1:Λ) ⊗ₜ[Z.base.k] f ∈ Q) →
        let t := (Algebra.TensorProduct.includeRight : Z.base.A →ₐ[Z.base.k] Λ ⊗[Z.base.k] Z.base.A).toRingHom
        let G := MixedOrdinary.taggedTail (fun j : B.T.slots => t (B.T.a j)) Subtype.val
          Y.coeff.1 Y.coeff.2.1 Y.coeff.2.2.1 Y.coeff.2.2.2
        ResidueTests (algebraMap _ Q.ResidueField) (t Z.base.endpoint) (t B.P.w) G B.weights.m B.weights.n q := by
  have : Algebra.FiniteType ℤ Z.base.A := MixedRoundPreparation.finiteType_of_inclusion Z.base.inc Z.base.finiteA
  have : Algebra.FiniteType Z.base.k Z.base.A := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ Z.base.k)
    rw [Subsingleton.elim ((algebraMap Z.base.k Z.base.A).comp (algebraMap ℤ Z.base.k)) (algebraMap ℤ Z.base.A)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : IsNoetherianRing Z.base.A := Algebra.FiniteType.isNoetherianRing Z.base.k Z.base.A
  obtain ⟨pts,available⟩ := exists_probe_requests (k := Z.base.k) (Ω := ConstantClosure p) Z.base.endpoint fs
  refine ⟨pts,?_⟩
  intro B q H Y hpts C hC h₀ hstep Λ Q hQ hheight hf
  let := Y.finiteK
  obtain ⟨probe,hprobe⟩ := available _ Q hheight hf
  apply residueTests_after_constant_union B.P Y.K Y.coeff B.six B.bound _ _ C hC h₀ hstep Q probe
    (hprobe.trans hpts)
  · exact fun hz => B.weights.tame ((CharP.cast_eq_zero_iff Z.base.k p _).mp hz)
  · intro a
    exact ⟨(Y.protected_at a).1,(Y.protected_at a).2.2⟩

/-- A deterministic point list for the actual scheduler. -/
def finalResidueRequests [Algebra.FiniteType ℤ S] (fs : Finset Z.base.A) :
    Finset (Z.base.A →+* ConstantClosure p) := (exists_final_residue_requests Z u fs).choose

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

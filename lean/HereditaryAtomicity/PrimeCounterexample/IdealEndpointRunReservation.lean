import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedReservation
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointResidueTransport
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveConstants

/-! # The actual marked divisor tests in the final constant field of a run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

open CharTwoCounterexample IntermediateField MixedAdaptiveTower MixedSpecialization MixedPoints
  MixedConstantChoice IdealEndpointFibreDegrees
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {ℓ s : ℕ} {u : Fin s → S} {hℓ : 0 < ℓ} (V : Run p u hℓ)

abbrev tailConstants (i : ℕ) : IntermediateField (V.round i).selected.K (ConstantClosure p) :=
  ⨆ n, constantsFrom V.C V.C_mono i n

/-- The ring of constants in this calculation is the literal final field of the run. -/
theorem tailConstants_final (i : ℕ) :
    (V.tailConstants i).restrictScalars (ZMod p) = FinalConstants p V.C :=
  restrictScalars_iSup_constantsFrom V.C V.C_mono i

local instance runReservationInstance1 (i : ℕ) : Algebra (V.state i).base.k (V.state i).base.A :=
  (oldConstant (V.state i).base).toAlgebra

/-- Every component of a requested old divisor has the actual marked irreducible,
separable residue polynomial after adjoining the entire final field of constants. -/
theorem finalResidueTests [Algebra.FiniteType ℤ S] (i : ℕ) (fs : Finset (V.state i).base.A)
    (hreq : finalResidueRequests (V.state i) u fs ⊆ (V.round i).B.P.points)
    (Q : Ideal ((V.tailConstants i) ⊗[(V.state i).base.k] (V.state i).base.A)) [Q.IsPrime]
    (hQ : Q.height ≤ 1)
    (hs : ∃ f ∈ fs, f ≠ 0 ∧ (1 : V.tailConstants i) ⊗ₜ[(V.state i).base.k] f ∈ Q) :
    let R := V.round i
    let A := (V.tailConstants i) ⊗[(V.state i).base.k] (V.state i).base.A
    let t := (Algebra.TensorProduct.includeRight : (V.state i).base.A →ₐ[(V.state i).base.k] A).toRingHom
    let c := R.selected.coeff
    let G := MixedOrdinary.taggedTail (fun j : R.B.T.slots => t (R.B.T.a j)) Subtype.val c.1 c.2.1 c.2.2.1 c.2.2.2
    ResidueTests (algebraMap A Q.ResidueField) (t (V.state i).base.endpoint) (t R.B.P.w)
      G R.B.weights.m R.B.weights.n R.q := by
  let R := V.round i
  let D := constantsFrom V.C V.C_mono i
  let hd := constantsFrom_mono V.C V.C_mono i
  have hb : D 0 = ⊥ := IntermediateField.extendScalars_self (V.C i)
  have ht (n : ℕ) : let e := relativeDegree (hd (Nat.le_succ n))
      e.Prime ∧ e ∉ (V.reservationDegree i).primeFactors := by
    change (relativeDegree (V.C_mono (Nat.le_succ (i+n)))).Prime ∧
      relativeDegree (V.C_mono (Nat.le_succ (i+n))) ∉ (V.reservationDegree i).primeFactors
    rw [V.C_next_degree]
    exact V.reserved (by omega)
  exact (exists_final_residue_requests (V.state i) u fs).choose_spec R.B R.q R.H R.selected
    hreq D hd hb ht Q hQ hs

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1500000 in
/-- The canonical tensor-to-subring equivalence, such as
`MixedCommonImage.stageEquiv`, transports the result to primes of the embedded ring. -/
theorem finalResidueTests_on_model [Algebra.FiniteType ℤ S] (i : ℕ) (fs : Finset (V.state i).base.A)
    (hreq : finalResidueRequests (V.state i) u fs ⊆ (V.round i).B.P.points)
    {D : Type*} [CommRing D]
    (e : ((V.tailConstants i) ⊗[(V.state i).base.k] (V.state i).base.A) ≃+* D)
    (P : Ideal D) [P.IsPrime] (hP : P.height ≤ 1)
    (hs : ∃ f ∈ fs, f ≠ 0 ∧ e ((1 : V.tailConstants i) ⊗ₜ[(V.state i).base.k] f) ∈ P) :
    let R := V.round i
    let A := (V.tailConstants i) ⊗[(V.state i).base.k] (V.state i).base.A
    let t := (Algebra.TensorProduct.includeRight : (V.state i).base.A →ₐ[(V.state i).base.k] A).toRingHom
    let c := R.selected.coeff
    let G := MixedOrdinary.taggedTail (fun j : R.B.T.slots => t (R.B.T.a j)) Subtype.val c.1 c.2.1 c.2.2.1 c.2.2.2
    ResidueTests (algebraMap D P.ResidueField) (e (t (V.state i).base.endpoint)) (e (t R.B.P.w))
      (G.map e.toRingHom) R.B.weights.m R.B.weights.n R.q := by
  exact residueTests_of_ringEquiv e P (V.finalResidueTests i fs hreq (P.comap e.toRingHom)
    ((e.height_comap P).le.trans hP) hs)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

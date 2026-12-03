import HereditaryAtomicity.PrimeCounterexample.NonnormalFixedSchedule
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalTupleCover
import HereditaryAtomicity.PrimeCounterexample.InterleavedSeededScalar
import HereditaryAtomicity.PrimeCounterexample.InterleavedPhysicalSeedChart
import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryInitial

/-! # The nonnormal hereditary weak-ACCP counterexample in prime characteristic -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField CharTwoCounterexample StageUnion PhysicalRun Factorization
open scoped Polynomial IntermediateField

attribute [local instance] ChronologicalRound.finite

variable (p : ℕ) [Fact p.Prime]
local notation "k" => ZMod p
local notation "κ" => AlgebraicClosure (ZMod p)
local notation "Ω" => AlgebraicClosure (RatFunc (AlgebraicClosure (ZMod p)))

private local instance : DecidableEq (RatFunc k) := Classical.decEq _
private local instance : DecidableEq (RatFunc κ) := Classical.decEq _
attribute [local instance 2000] Algebra.toSMul
attribute [local instance] Polynomial.algebra rationalMap rationalAmbient rationalTriangle
  polynomialAmbient polynomialTriangle geometricPolynomialAmbient geometricPolynomialTriangle
  fixedAmbientCountable arithmeticConstants geometricConstants arithmeticTriangle arithmeticRationalTriangle
  geometricRationalTriangle geometricTriangle seedGeometricTriangle

/-- In each prime characteristic there is a countable perfect field of
transcendence degree one with a nonnormal one-dimensional hereditary weak-ACCP
affine union. The displayed chain in the union has strictly increasing principal ideals. -/
theorem exists_nonnormal_hereditary_weakACCP :
    ∃ A : ℕ →o Subalgebra k[X] Ω, (∀ i,Module.Finite k[X] (A i)) ∧
      let D := ring A
      letI : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
      letI : Algebra k D := ZMod.algebra _ _
      ∃ e y : ℕ → D, (∀ i,e i=e (i+1)*y i) ∧ (∀ i,e i≠0) ∧ (∀ i,¬IsUnit (y i)) ∧
        IsHereditarilyWeakACCP D ∧ ¬WfDvdMonoid D ∧ StrictMono (fun i => Ideal.span ({e i}:Set D)) ∧
        PerfectRing (FractionRing D) p ∧ ¬IsIntegrallyClosed D ∧ ringKrullDim D=1 ∧
        Algebra.trdeg k (FractionRing D)=1 ∧ Countable (FractionRing D) ∧
        ∀ T : Subring Ω,T ≤ D.toSubring → ¬WfDvdMonoid T →
          ∀ a : D,∃ d : ℕ,(a:Ω)^(p^d)∈T := by
  classical
  obtain ⟨G,start,selected,_⟩ := exists_registered_physical_schedule p
  let S (i : ℕ) := (G i).stage
  let H (i : ℕ) := (G i).history
  let steps (i : ℕ) := (selected i).choose
  let A := completeOrders S H steps
  let D := ring A
  let e := unionEndpoint H steps
  let y := unionRatio H steps
  have initial : (S 0).ArithmeticBoundary := by
    change (G 0).stage.ArithmeticBoundary
    rw [start]
    exact physicalSeed_arithmeticBoundary p
  have moving : (S 0).HasMovingChart := by
    change (G 0).stage.HasMovingChart
    rw [start]
    exact physicalSeed_hasMovingChart p
  have signed := seeded_scalar H steps (ambientNumbering Ω) (fun i => (selected i).choose_spec.1) initial moving
  have nz := unionEndpoint_ne_zero H steps
  have nonunit := unionRatio_not_isUnit H steps initial
  have mul (i) : e i=e (i+1)*y i := (union_product H steps i).symm
  have witness := physical_union_conclusion S (fun i => (steps i).output_le) (fun i => (steps i).includes_root_field)
    e y nz nonunit mul (tuple_cover H steps initial signed)
  obtain ⟨weak,bad,strict,perfect,nonnormal,dim,trdeg,countable⟩ := witness
  exact ⟨A,fun i => (S i).order_finite,e,y,mul,nz,nonunit,weak,bad,strict,perfect,nonnormal,
    dim,trdeg,countable,returns_in_strict_subring H steps initial signed⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

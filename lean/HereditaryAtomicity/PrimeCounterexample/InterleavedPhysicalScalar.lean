import HereditaryAtomicity.PrimeCounterexample.InterleavedPhysicalChartModel
import HereditaryAtomicity.PrimeCounterexample.InterleavedMeasuredRound
import HereditaryAtomicity.PrimeCounterexample.InterleavedSignedChartDescent
import HereditaryAtomicity.PrimeCounterexample.InterleavedScalarImage
import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorOrders

/-! # Small registered divisors on the literal ordinary affine image -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField OrdinaryPresentation CharTwoCounterexample
open scoped Polynomial IntermediateField RatFunc WithZero
variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [CharP Ω p]
local notation "k" => ZMod p

variable {S T : PhysicalStage p C Ω} {i : ℕ} {H : PhysicalHistory S i} {H' : PhysicalHistory T (i+1)}
    (s : ChronologicalRound i S T H H')
private local instance registeredConstants : Fintype s.constants := s.finite

local notation "A" => s.before.raw
local notation "K" => s.before.fields.arithmetic
local notation "B" => integralClosure k[X] K
local notation "e" => PhysicalHistory.e (H.map s.pure.inclusion) (Fin.last i)
local notation "yΩ" => ((s.y:s.ordinary.fields.arithmetic):Ω)
local notation "E" => K⟮yΩ⟯
local notation "v" => s.before.arithmeticValuation
local notation "w" => simpleBoundary s.ordinaryInclusion.arithmetic yΩ s.arithmetic_field

attribute [local instance 2000] Algebra.toSMul

set_option maxHeartbeats 2400000 in
/-- A registered nonzero dividend on the post-pure raw order has
ordinary scalar descent on the selected image in the common closure. -/
theorem ChronologicalRound.registered_scalar (code : Ω ↪ ℕ)
    (cut : registeredOrdinaryCut code i s.before ≤ s.protectedChoice.round)
    (moving : s.before.HasMovingChart) (boundary : s.ordinary.ArithmeticBoundary)
    (pos : 0<S.rawSize (H.e (Fin.last i))) (large : 1≤T.rawSize (H'.e (Fin.last (i+1))))
    (f : A) {b : k[X]} (hf : f≠0) (hb : b≠0) (deg : b.natDegree ≤ i)
    (dvd : f∣algebraMap k[X] A b) (reg : f ∈ s.before.registered code i) :
    RawOrdinaryScalar s.ordinaryInclusion.raw (completeSize k)
      (s.before.rawEquiv f) s.ordinaryRatio := by
  let := s.before.rawToNormalization.toRingHom.toAlgebra
  let : IsScalarTower A B K := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower A B E := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower k[X] A B := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower k k[X] K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let : IsScalarTower k K E := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let := s.before.finiteRaw
  let : IsScalarTower k k[X] A := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let : Algebra.FiniteType k A := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  let : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  obtain ⟨finB,fracB,_,dedB⟩ := physical_normalization_geometry s.before
  let : Algebra.IsIntegral A B := Algebra.IsIntegral.tower_top (S := A) (T := B) k[X]
  let M := s.registeredChartModel
  let φ := ((E).val.restrictScalars A).comp M.raw
  obtain ⟨inj,image⟩ := s.registeredRawImage
  have φy : φ (ratio e 0 s.protectedChoice.lower s.protectedChoice.choice.m s.protectedChoice.choice.n)=(s.ordinaryRatio:Ω) := congrArg Subtype.val M.rawY
  apply rawOrdinaryScalar_of_signed s.ordinaryInclusion.raw s.before.rawEquiv (fun _ => rfl)
    φ (Subtype.val_injective.comp inj) image (completeSize k) _ _ φy
  intro g hg small
  have hs := (simpleBoundary_size s.ordinaryInclusion.arithmetic yΩ s.arithmetic_field boundary (M.raw g))
  have small' : s.ordinary.scale*(w (M.raw g)).log<1 := by exact_mod_cast (hs ▸ small)
  have regpole (a : B) : 0≤(v (a:K)).log := s.before.nonnegative
    (Subfield.inclusion s.before.fields.contains (a:K)) (a.property.map (IsScalarTower.toAlgHom k[X] K Ω))
  obtain ⟨c,d,_,dval,coord,N,hN,power⟩ := simpleBoundary_chart s.ordinaryInclusion.arithmetic yΩ
    s.arithmetic_field moving s.arithmetic_separable s.arithmetic_degree s.ordinary_ramification
  have pc : c.coordinate^N=algebraMap k[X] K X := Subtype.ext (power.trans (IsScalarTower.algebraMap_apply k[X] K Ω X))
  have raw_injective : Function.Injective (algebraMap A B) := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : B => (z : K)) h)
  exact ordinary_registered_moving_descent s.protectedChoice f hb dvd deg (s.before.registered code i) reg
    raw_injective hf s.lower_degree v (s.old_pole pos) regpole
    s.measured_newton i cut w M c d dval coord hN pc s.measured_restriction
    (s.measured_ratio s.chartY rfl) s.ordinary.scale_pos (s.measured_endpoint large s.chartX rfl) g hg small'

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

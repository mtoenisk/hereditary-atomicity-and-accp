import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalReturn
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalUnionStalk
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalScheduledSheets
import HereditaryAtomicity.PrimeCounterexample.NonnormalTupleStage

/-! # The actual common-divisor cover for every finite strict-chain tuple -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

open Polynomial CharTwoCounterexample StageUnion Factorization IsDedekindDomain
open scoped Polynomial
attribute [local instance] Polynomial.algebra

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω] [CharP Ω p] [PerfectRing Ω p]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω]
    {S : ℕ → PhysicalStage p C Ω} (H : ∀ i,PhysicalHistory (S i) i)
    (steps : ∀ i,ChronologicalRound i (S i) (S (i+1)) (H i) (H (i+1)))
local notation "A" => completeOrders S H steps
local notation "D" => ring A
local notation "y" => unionRatio H steps

/-- Every strict-chain tuple in an arbitrary subring has a concrete cover
row on the same recursively chosen tower. The analytic input here is exactly
registered ordinary scalar descent on that run. -/
theorem tuple_cover (initial : (S 0).ArithmeticBoundary)
    (signed : ∀ f : D,f≠0 → ∃ c, ∀ j ≥ c,∀ fj : (S j).order,(fj:Ω)=(f:Ω) →
      RawOrdinaryScalar (steps j).ordinaryInclusion.raw (completeSize (ZMod p))
        (Subalgebra.inclusion (steps j).pure.inclusion fj) (steps j).ordinaryRatio)
    (T : Subring Ω) (sub : T≤(D).toSubring) (F : Finset T) (hf : F.Nonempty)
    (chain : ∀ a∈F,HasStrictPrincipalIdealChainAt a) : Nonempty (RawTupleCover p T (D).toSubring F) := by
  classical
  let D' := (D).restrictScalars (ZMod p)
  let : CharP D' p := D'.val.toRingHom.charP Subtype.val_injective p
  let L := interleavedUnionLength A (completeOrders_integral S H steps)
  obtain ⟨a,ha⟩ := hf
  have ch := chain a ha
  have bad : ¬WfDvdMonoid T := by
    obtain ⟨g,_,_,mono⟩ := ch
    exact not_wfDvdMonoid_iff_exists_strictMono_principalIdealChain.mpr ⟨fun i => Ideal.span {g i},fun i => ⟨g i,rfl⟩,mono⟩
  have small (a : D) (nz : a≠0) := small_blocks_of_registered_scalar H steps initial a nz (signed a nz)
  have returns := returns_in_strict_subring H steps initial signed T sub bad
  obtain ⟨t,entry,hentry⟩ := exists_tuple_stage S A (fun _ => rfl) T sub F
  let P := S t
  let K := P.fields.arithmetic
  let E := K.restrictScalars (ZMod p)
  let B := integralClosure (ZMod p)[X] K
  let : IsScalarTower (ZMod p) (ZMod p)[X] K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨fin,frac,_,ded⟩ := physical_normalization_geometry P
  let : IsDedekindDomain B := ded
  let O : Subring E := P.raw.toSubring
  let B' : Subring E := B.toSubring
  let : Algebra B' E := Algebra.ofSubsemiring (R := E) B'
  let : IsFractionRing B' E := frac
  let : IsDedekindDomain B' := ded
  let : Module.Finite (ZMod p)[X] P.raw := P.finiteRaw
  let incl : P.raw≤B := fun z hz => (Algebra.IsIntegral.isIntegral (⟨z,hz⟩:P.raw)).map P.raw.val
  let j := Subalgebra.inclusion incl
  let old := (H t).e (Fin.last t)
  have sz := seven_lt_endpoint H steps (initial_seed_size H initial) t
  have positive : (0:ℤ)<P.rawLog old := by
    change 7<P.scale*(P.rawLog old:ℚ) at sz
    exact_mod_cast pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℚ)<7) sz) P.scale_pos.le
  have oldNZ : old≠0 := by intro h; simp [h,PhysicalStage.rawLog] at positive
  have oldNZ' : j old≠0 := (map_ne_zero_iff j (Subalgebra.inclusion_injective incl)).mpr oldNZ
  let v := P.boundary.comap (Subfield.inclusion P.fields.contains)
  have reg (b : B) : 0≤(v (algebraMap B K b)).log := P.nonnegative _ (b.property.map (IsScalarTower.toAlgHom (ZMod p)[X] K Ω))
  have zeros := normalizedEndpointZeros_nonempty (j old) oldNZ' (nonunit_of_positive_regular_pole v reg positive)
  have nf (a : T) (hf : a∈F) : j (entry a)≠0 := by
    intro eq
    apply (chain a hf).ne_zero
    apply Subtype.ext
    exact (hentry a hf).symm.trans (congrArg (fun z : B => ((z:K):Ω)) eq)
  let contains (i : ℕ) : (S i).order.toSubring ≤ (D).toSubring := le_iSup A i
  obtain ⟨term,serve⟩ := normalizedRows H steps contains (initial_seed_size H initial) F t (j old) rfl oldNZ'
    (fun a => j (entry a)) hentry nf y (fun _ => rfl)
  exact rawTupleCover_of_normalized_rows D' p T sub F E O B' incl old entry ⟨a,ha⟩ chain
    (fun a => contains t ⟨a.val,a.property,rfl⟩) oldNZ hentry zeros
    (P.old_tuple_stalk old ((H t).endpoint_dvd_seed _)) t L y (fun i => (ratio_nonzero_positive H steps initial i).2)
    (endpointSize H t) sz (union_integral H steps) (integral_of_zero_size H steps initial) small returns
    (sheetFields H steps) term (marked_stalk_of_registered_scalar H steps initial signed T sub a ch t) 0 serve

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

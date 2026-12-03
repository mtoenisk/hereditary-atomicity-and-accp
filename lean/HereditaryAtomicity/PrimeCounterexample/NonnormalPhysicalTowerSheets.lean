import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalChronologicalSheets
import HereditaryAtomicity.PrimeCounterexample.NonnormalRunHistory

/-! # Terminal and root sheets on the one scheduled physical tower -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

open Polynomial IntermediateField IsDedekindDomain
open scoped Polynomial IntermediateField

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] [CharP Ω p]
    {stage : ℕ → PhysicalStage p C Ω} (H : ∀ i, PhysicalHistory (stage i) i)
    (step : ∀ i, ChronologicalRound i (stage i) (stage (i+1)) (H i) (H (i+1)))

/-- The arithmetic fraction fields and their affine normalizations at
the ends of the actual finite batches. -/
def sheetFields : ℕ →o IntermediateField (ZMod p) Ω where
  toFun n := (stage n).fields.arithmetic.restrictScalars (ZMod p)
  monotone' := monotone_nat_of_le_succ (fun n => by
    intro a ha
    let Q := step n
    have before : a ∈ Q.before.fields.arithmetic.toSubfield := by
      rw [Q.pure.arithmetic]
      exact (stage n).fields.arithmetic.toSubalgebra.pow_mem ha _
    exact Q.path.extension.arithmetic (Q.ordinaryInclusion.arithmetic before))

def sheetRings : ℕ →o Subring Ω where
  toFun n := (PhysicalNormalImage (stage n).fields.arithmetic).toSubring
  monotone' := monotone_nat_of_le_succ (fun n =>
    (step n).pure.affineNormal_le.trans ((step n).ordinaryInclusion.affineNormal_le.trans
      (step n).path.extension.affineNormal_le))

theorem sheetRings_eq (n : ℕ) :
    sheetRings H step n=(normalizedInField (sheetFields H step n)).toSubring :=
  physicalNormal_eq_normalized _

def sheetEndpoint (n : ℕ) : sheetRings H step n :=
  (stage n).normalElement ((H n).e (Fin.last n))

def sheetRatio (n : ℕ) : sheetRings H step (n+1) :=
  Subring.inclusion (step n).path.extension.affineNormal_le ((step n).ordinary.normalElement (step n).y)

omit [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] in
theorem sheetRatio_val (n : ℕ) : (sheetRatio H step n:Ω)=ratio H step n := rfl

omit [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] in
theorem sheetProduct (n : ℕ) :
    sheetEndpoint H step (n+1)*sheetRatio H step n=affineStepMap (sheetRings H step) n (sheetEndpoint H step n) := by
  let Q := step n
  apply Subtype.ext
  change endpoint H (n+1)*ratio H step n=endpoint H n
  rw [← new_endpoint H step n]
  exact (congrArg Q.ordinary.value Q.product).symm.trans
    ((PhysicalStage.liftRaw_val _ _).trans (PhysicalStage.liftRaw_val _ _))

omit [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] in
theorem sheetBranches {κ : Type*} [Field κ] [IsAlgClosed κ] :
    ActiveContinuation.Branches (κ := κ) (sheetRings H step) (sheetEndpoint H step) (sheetRatio H step) := by
  intro n φ hz
  let Q := step n
  let W := Q.normalizedSpacer Q.path.extension
  obtain ⟨α,β,hα,hβ,αx,αy,βy,βx⟩ := W.branches φ hz
  have ex : Subring.inclusion Q.path.extension.affineNormal_le (Q.ordinary.normalElement Q.x)=
      sheetEndpoint H step (n+1) := Subtype.ext (new_endpoint H step n)
  exact ⟨α,β,hα,hβ,ex ▸ αx,αy,βy,ex ▸ βx⟩

local notation "E" => sheetFields H step
local notation "A" => sheetRings H step

/-- The terminal sheets are unconditional on the physical run. The
only tuple inputs identify the original nonzero functions in the
normalization of the selected old stage. -/
theorem terminalSheets {S : Subring Ω} (F : Finset S) (t : ℕ) [IsDedekindDomain ((integralClosure (ZMod p)[X] (stage t).fields.arithmetic))]
    (z : (integralClosure (ZMod p)[X] (stage t).fields.arithmetic)) (hz : ((z:(stage t).fields.arithmetic):Ω)=endpoint H t) (hne : z≠0)
    (f : S → (integralClosure (ZMod p)[X] (stage t).fields.arithmetic)) (ef : ∀ w ∈ F, ((f w:(stage t).fields.arithmetic):Ω)=w) (nf : ∀ w ∈ F, f w≠0) :
    ∀ w ∈ F, ∀ v ∈ normalizedEndpointZeros z, ∃ cut, ∀ i ≥ cut,
      ∃ j, NormalizedPairOrders (E j) (ratio H step i) (w:Ω) (localMultiplicity v z) (localMultiplicity v (f w)) := by
  let (n : ℕ) : IsDedekindDomain (A n) := (stage n).normalImage_dedekind
  let : IsDedekindDomain (PhysicalNormalImage (stage t).fields.arithmetic).toSubring := (stage t).normalImage_dedekind
  let η : integralClosure (ZMod p)[X] (stage t).fields.arithmetic ≃+* A t :=
    (physicalNormalEquiv (stage t).fields.arithmetic).toRingEquiv
  have ze : η z=sheetEndpoint H step t := Subtype.ext hz
  have T := terminalSheets_of_old_points E A (sheetRings_eq H step) (sheetEndpoint H step) (sheetRatio H step)
    (sheetProduct H step) (sheetBranches H step (κ := AlgebraicClosure (ZMod p))) F t (fun w => η (f w)) ef
    (ze ▸ (map_ne_zero_iff η η.injective).mpr hne) (fun w hw => (map_ne_zero_iff η η.injective).mpr (nf w hw))
    (fun v => (stage t).normalImage_point v)
  intro w hw v hv
  have out := T w hw (imagePlace η v) (ze ▸ mem_imagePlace η v hv)
  simpa only [← ze,localMultiplicity_image,sheetRatio_val] using out

attribute [local instance] Polynomial.algebra
variable [Algebra (ZMod p) C] [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω]

/-- Every physically eligible row has exactly the roots, field membership
and two prolonged sheets used by the tuple-cover assembly, in the same
numbered tower as its terminal sheets. -/
theorem servedSheets {S D : Subring Ω} (contains : ∀ i, (stage i).order.toSubring ≤ D)
    (F : Finset S) (t : ℕ) [IsDedekindDomain ((integralClosure (ZMod p)[X] (stage t).fields.arithmetic))] (z : (integralClosure (ZMod p)[X] (stage t).fields.arithmetic))
    (hz : ((z:(stage t).fields.arithmetic):Ω)=endpoint H t) (hne : z≠0)
    (f : S → (integralClosure (ZMod p)[X] (stage t).fields.arithmetic)) (ef : ∀ w ∈ F, ((f w:(stage t).fields.arithmetic):Ω)=w) (nf : ∀ w ∈ F, f w≠0)
    (i : ℕ) (r : RawRequest i) (old : r.old=t) (positive : 0<r.power)
    (ready : Nonempty (Eligible (step i).ordinary (step i).appended.requestEndpoint
      (step i).appended.requestBlock r)) :
    ∃ j ≥ i, ∃ W : ChosenRootRow p D ((z:(stage t).fields.arithmetic):Ω) (r.block (ratio H step)) r,
      W.X ∈ E j ∧ W.Y ∈ E j ∧ RootRowSheets F (normalizedEndpointZeros z)
        (fun w v => localMultiplicity v (f w)) (fun v => localMultiplicity v z) E (ratio H step)
          j (W.X^r.rootPower p) r.power := by
  let (n : ℕ) : IsDedekindDomain (A n) := (stage n).normalImage_dedekind
  let Q := step i
  obtain ⟨M,N,⟨pre⟩,⟨fire⟩,⟨tail⟩⟩ := Q.path.contains_eligible_firing r ready
  have fired : Nonempty (ServedAt r (endpoint H t) (r.block (ratio H step)) (Q.cutoff M) M N) := by
    rw [← old,← request_endpoint H step i r,← request_block H step i r]
    exact ⟨fire⟩
  let W := fired.some
  let : IsDedekindDomain (PhysicalNormalImage (stage t).fields.arithmetic).toSubring := (stage t).normalImage_dedekind
  let η : integralClosure (ZMod p)[X] (stage t).fields.arithmetic ≃+* A t :=
    (physicalNormalEquiv (stage t).fields.arithmetic).toRingEquiv
  have ze : η z=sheetEndpoint H step t := Subtype.ext hz
  have ht : t ≤ i := by rw [← old]; exact r.1.isLt.le
  let xp := Subring.inclusion pre.affineNormal_le (Q.ordinary.normalElement Q.x)
  let yp := Subring.inclusion pre.affineNormal_le (Q.ordinary.normalElement Q.y)
  have rows := W.rootRowSheets_on_history E A (sheetRings_eq H step) (sheetEndpoint H step) (sheetRatio H step)
    (sheetProduct H step) (sheetBranches H step (κ := AlgebraicClosure (ZMod p))) t i ht positive xp yp
    (Q.normalizedSpacer pre) tail rfl (new_endpoint H step i) rfl F (fun w => η (f w)) ef
    (ze ▸ (map_ne_zero_iff η η.injective).mpr hne) (fun w hw => (map_ne_zero_iff η η.injective).mpr (nf w hw))
    (fun v => (stage t).normalImage_point v)
  have result : RootRowSheets F (normalizedEndpointZeros z) (fun w v => localMultiplicity v (f w))
      (fun v => localMultiplicity v z) E (ratio H step) (i+1) (W.row.X^r.rootPower p) r.power := by
    apply RootRowSheets.of_old_model η F f z E (ratio H step) (i+1) (W.row.X^r.rootPower p) r.power
    simpa only [ze,sheetRatio_val] using rows
  have inD : N.order.toSubring ≤ D := fun _ hw => contains (i+1) (tail.raw hw)
  let row := W.row.enlarge inD
  obtain ⟨xstage,ystage⟩ := W.coordinates_after_batch tail
  rw [hz]
  exact ⟨i+1,Nat.le_succ _,row,xstage,ystage,result⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

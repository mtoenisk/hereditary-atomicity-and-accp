import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalTowerSheets
import HereditaryAtomicity.PrimeCounterexample.NonnormalEndpointBudget

/-! # Passing the local numerical firing test to both global sheet predicates -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

open Polynomial IntermediateField IsDedekindDomain
open scoped Polynomial IntermediateField

attribute [local instance] Polynomial.algebra
variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω] [CharP Ω p]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω]
    {stage : ℕ → PhysicalStage p C Ω} (H : ∀ i, PhysicalHistory (stage i) i)
    (step : ∀ i, ChronologicalRound i (stage i) (stage (i+1)) (H i) (H (i+1)))

local notation "E" => sheetFields H step

variable (eligible : ∀ (i : ℕ) (r : RawRequest i),
    0 < (step i).ordinary.rawLog (step i).x →
    6 < (r.power:ℚ)*(step i).ordinary.rawSize ((step i).appended.requestEndpoint r)/(r.rootPower p:ℚ) →
    Nonempty (Eligible (step i).ordinary (step i).appended.requestEndpoint (step i).appended.requestBlock r))

include eligible in
/-- The physical row and both prolongations are produced from the numerical
firing inequality alone. The seven-unit budget gives positivity on the actual
ordinary endpoint, and the finite batch fires the needed historical request. -/
theorem scheduledSheets_of_local_test {S D : Subring Ω} (contains : ∀ i, (stage i).order.toSubring ≤ D)
    (seed : (stage 0).rawSize ((H 0).e (Fin.last 0))=8)
    (F : Finset S) (t : ℕ) [IsDedekindDomain ((integralClosure (ZMod p)[X] (stage t).fields.arithmetic))] (z : (integralClosure (ZMod p)[X] (stage t).fields.arithmetic))
    (hz : ((z:(stage t).fields.arithmetic):Ω)=endpoint H t) (hne : z≠0)
    (f : S → (integralClosure (ZMod p)[X] (stage t).fields.arithmetic)) (ef : ∀ w ∈ F, ((f w:(stage t).fields.arithmetic):Ω)=w) (nf : ∀ w ∈ F, f w≠0)
    (i : ℕ) (r : RawRequest i) (old : r.old=t)
    (budget : 6 < (r.power:ℚ)*endpointSize H t/(r.rootPower p:ℚ)) :
    ∃ j ≥ i, ∃ W : ChosenRootRow p D ((z:(stage t).fields.arithmetic):Ω) (r.block (ratio H step)) r,
      W.X ∈ E j ∧ W.Y ∈ E j ∧ RootRowSheets F (normalizedEndpointZeros z)
        (fun w v => localMultiplicity v (f w)) (fun v => localMultiplicity v z) E (ratio H step)
          j (W.X^r.rootPower p) r.power := by
  let s := step i
  let : Fintype s.constants := s.finite
  let a := (H i).e (Fin.last i)
  have hsize : (0:ℚ) < (stage i).scale * (stage i).rawLog a :=
    lt_trans (by norm_num : (0:ℚ)<7) (seven_lt_endpoint H step seed i)
  have old_pos_q : (0:ℚ) < (stage i).rawLog a := pos_of_mul_pos_right hsize (stage i).scale_pos.le
  have old_pos : 0<(stage i).rawLog a := by exact_mod_cast old_pos_q
  have positive : 0<s.ordinary.rawLog s.x := by
    change 0<(s.ordinary.boundary (Subfield.inclusion s.ordinary.fields.contains (s.x:s.ordinary.fields.arithmetic))).log
    rw [s.endpoint_pole _ rfl]
    exact mul_pos (by exact_mod_cast (Nat.zero_le _).trans_lt s.protectedChoice.choice.degree_lt)
      (s.pure.pos_liftRaw _ old_pos)
  apply servedSheets H step contains F t z hz hne f ef nf i r old (Nat.succ_pos _)
  apply eligible i r positive
  change 6 < (r.power:ℚ)*s.ordinary.rawSize (s.appended.requestEndpoint r)/(r.rootPower p:ℚ)
  rwa [request_size H step,old]

include eligible in
/-- Both normalized-row hypotheses of the raw tuple cover, expressed with
the chosen union's actual ratio elements. The serving cutoff is zero. -/
theorem normalizedRows_of_local_test {S D : Subring Ω} (contains : ∀ i, (stage i).order.toSubring ≤ D)
    (seed : (stage 0).rawSize ((H 0).e (Fin.last 0))=8)
    (F : Finset S) (t : ℕ) [IsDedekindDomain ((integralClosure (ZMod p)[X] (stage t).fields.arithmetic))] (z : (integralClosure (ZMod p)[X] (stage t).fields.arithmetic))
    (hz : ((z:(stage t).fields.arithmetic):Ω)=endpoint H t) (hne : z≠0)
    (f : S → (integralClosure (ZMod p)[X] (stage t).fields.arithmetic)) (ef : ∀ w ∈ F, ((f w:(stage t).fields.arithmetic):Ω)=w) (nf : ∀ w ∈ F, f w≠0)
    (y : ℕ → D) (ys : ∀ i, (y i:Ω)=ratio H step i) :
    (∀ w ∈ F, ∀ v ∈ normalizedEndpointZeros z, ∃ cut, ∀ i ≥ cut, ∃ j,
      NormalizedPairOrders (E j) (y i) (w:Ω) (localMultiplicity v z) (localMultiplicity v (f w))) ∧
    (∀ i ≥ 0, ∀ r ∈ finiteRequests i, r.old=t → r.rootPower p≤r.power →
      6 < (r.power:ℚ)*endpointSize H t/(r.rootPower p:ℚ) →
      ∃ j ≥ i, ∃ W : ChosenRootRow p D ((z:(stage t).fields.arithmetic):Ω) ((r.block y:D):Ω) r,
        W.X ∈ E j ∧ W.Y ∈ E j ∧ RootRowSheets F (normalizedEndpointZeros z)
          (fun w v => localMultiplicity v (f w)) (fun v => localMultiplicity v z) E (fun n => (y n:Ω))
            j (W.X^r.rootPower p) r.power) := by
  constructor
  · intro w hw v hv
    obtain ⟨cut,later⟩ := terminalSheets H step F t z hz hne f ef nf w hw v hv
    refine ⟨cut,fun i hi => ?_⟩
    rw [ys]
    exact later i hi
  · intro i _ r _ old _ budget
    have block : ((r.block y:D):Ω)=r.block (ratio H step) := by
      change D.subtype (r.block y)=r.block (ratio H step)
      simp only [RawRequest.block,map_prod,map_pow,Subring.subtype_apply,ys]
    rw [block,funext ys]
    exact scheduledSheets_of_local_test H step eligible contains seed F t z hz hne f ef nf i r old budget

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

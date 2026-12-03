import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalNumericalSheets
import HereditaryAtomicity.PrimeCounterexample.NonnormalChronologicalEligibility

/-! # The numerical serving condition of the normalized raw tuple cover -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

open Polynomial IntermediateField IsDedekindDomain
open scoped Polynomial IntermediateField

attribute [local instance] Polynomial.algebra
variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω] [CharP Ω p] [PerfectRing Ω p]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω]
    {stage : ℕ → PhysicalStage p C Ω} (H : ∀ i, PhysicalHistory (stage i) i)
    (step : ∀ i, ChronologicalRound i (stage i) (stage (i+1)) (H i) (H (i+1)))

local notation "E" => sheetFields H step

/-- The physical row and both prolongations are produced from the numerical
firing inequality alone. The seven-unit budget gives positivity on the actual
ordinary endpoint, and the finite batch fires the needed historical request. -/
theorem scheduledSheets {S D : Subring Ω} (contains : ∀ i, (stage i).order.toSubring ≤ D)
    (seed : (stage 0).rawSize ((H 0).e (Fin.last 0))=8)
    (F : Finset S) (t : ℕ) [IsDedekindDomain ((integralClosure (ZMod p)[X] (stage t).fields.arithmetic))] (z : (integralClosure (ZMod p)[X] (stage t).fields.arithmetic))
    (hz : ((z:(stage t).fields.arithmetic):Ω)=endpoint H t) (hne : z≠0)
    (f : S → (integralClosure (ZMod p)[X] (stage t).fields.arithmetic)) (ef : ∀ w ∈ F, ((f w:(stage t).fields.arithmetic):Ω)=w) (nf : ∀ w ∈ F, f w≠0)
    (i : ℕ) (r : RawRequest i) (old : r.old=t)
    (budget : 6 < (r.power:ℚ)*endpointSize H t/(r.rootPower p:ℚ)) :
    ∃ j ≥ i, ∃ W : ChosenRootRow p D ((z:(stage t).fields.arithmetic):Ω) (r.block (ratio H step)) r,
      W.X ∈ E j ∧ W.Y ∈ E j ∧ RootRowSheets F (normalizedEndpointZeros z)
        (fun w v => localMultiplicity v (f w)) (fun v => localMultiplicity v z) E (ratio H step)
          j (W.X^r.rootPower p) r.power :=
  scheduledSheets_of_local_test H step (eligible_of_pole_test H step) contains seed F t z hz hne f ef nf i r old budget

/-- Both normalized-row hypotheses of the raw tuple cover, expressed with
the chosen union's actual ratio elements. The serving cutoff is zero. -/
theorem normalizedRows {S D : Subring Ω} (contains : ∀ i, (stage i).order.toSubring ≤ D)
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
            j (W.X^r.rootPower p) r.power) :=
  normalizedRows_of_local_test H step (eligible_of_pole_test H step) contains seed F t z hz hne f ef nf y ys

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

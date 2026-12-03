import HereditaryAtomicity.PrimeCounterexample.TwoEndpointGeometricOrdinary
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointChosenReturn
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointGeometricPreparation
import HereditaryAtomicity.PrimeCounterexample.MixedSelectedArithmeticImage
import HereditaryAtomicity.PrimeCounterexample.MixedRunGeometricFibres

/-! # Iteration of the geometrically certified alternating moves -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive

open MixedAdaptiveTower MixedRoundPreparation MixedPoints MixedConstantChoice
open MixedDivisorDegree MixedInfinityNorm IsDedekindDomain CharTwoCounterexample.SmallDivisorDescent
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeVOld
  MixedBalanced.mixedSizeOldFraction MixedBalanced.mixedSizeOldIntFinite
  MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion

variable {p : ℕ} [Fact p.Prime] {U : Type} [Field U] [IsAlgClosed U] [Countable U]
    [Algebra (ConstantClosure p) U] [CharP U p] [Algebra (ZMod p) U]
    {S : Subring U} [Algebra.FiniteType ℤ S] {s : ℕ}
    (F : FixedSeed p S s) (u : Fin s → S)
    {ρ : Type*} [Fintype ρ] (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)

local notation "Ω" => ConstantClosure p

def geometricEligible (i : ℕ) (Z : State p S i) (w : U) : Prop :=
  Eligible p Z.marked (scheduledSize F u Z) w

/-- The certificates for one completed alternating round refer to the
same prepared state, the same selected cubic, and the same balanced cover. -/
structure StepGeometry
    (marks : ∀ i (Z : MixedAdaptiveTower.State p S i), F.Witness Z u → Finset (Z.A →+* Ω))
    (V : History u (geometricEligible F u)) (i : ℕ) where
  old : F.Witness (V.stage i).toBase u
  prepared : F.Witness (V.beforeOrdinary i) u
  ordinary : F.Witness (V.choice i).chosen.next u
  requested : marks i (V.beforeOrdinary i) prepared ⊆ (V.choice i).data.request.extraPoints
  labels : (V.choice i).data.J = baseLabels a ha (V.beforeOrdinary i) (V.choice i).data.request
  open_cubic : FixedSeed.certifiesOpen F u prepared (V.choice i).data (V.choice i).openPolynomial
  balances : FixedSeed.balances F u prepared (V.choice i).chosen ordinary
  refinement : preparationModel F u (V.stage i) old (V.choice i).prepared (V.choice i).before (V.choice i).finiteBefore

omit [IsAlgClosed U] [Countable U] [Algebra (ZMod p) U] [Algebra.FiniteType ℤ S] in
private theorem arithmetic_selection_data {i : ℕ} (Z : MixedAdaptiveTower.State p S i)
    (v : F.Witness Z u) (tensor : Z.geometricallyIntegral) {B : Prepared Z u}
    {H : MvPolynomial (Fin 4) Ω} (Y : Selected B H) (gate : F.certifiesOpen u v B H) :
    B.modelData.ArithmeticStep Y.geometricCubic ∧ Y.next.geometricallyIntegral ∧ SeparableInclusion Y.inc := by
  let R := Seed (Fin (s+1)) Ω
  let A := MixedCommonImage.Stage Ω Z.A
  let := F.algebra Z
  let := F.faithful Z
  let := F.tower Z
  let : Algebra (FractionRing R) (FractionRing A) := FixedSeed.fractionAlgebra R A
  let := v.normal
  let := v.finite
  let := v.separable
  let q := above (IsDiscreteValuationRing.maximalIdeal (BoundaryBase (Fin (s+1)) Ω
    (K := FractionRing R))) v.boundary.choose
  obtain ⟨had,_,hn⟩ := gate
  have n := hn Y.geometricCubic Y.onOpen
  let : Algebra Z.A Y.A := (Subring.inclusion Y.inc).toAlgebra
  let : FaithfulSMul Z.A Y.A := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subring.inclusion_injective Y.inc)
  obtain ⟨domain,_,sep⟩ := Y.arithmetic_successor q tensor had n
  exact ⟨⟨n.domain,n.normal,n.finite,n.free,n.rank⟩,domain,separableInclusion_of_fractionAlgebra Y.inc rfl sep⟩

set_option maxHeartbeats 650000 in
/-- A finite list of point tests on the prepared ring can be prescribed
before the cubic, including tests for both seed divisors. Ordinary geometry
and both endpoint projections are then propagated by the actual choices.
The local finite-field count is the remaining numerical input. -/
theorem exists_geometric_history
    (Z₀ : State p S 0) (start : F.Witness Z₀.toBase u)
    (startTensor : Z₀.toBase.geometricallyIntegral)
    (startProj : Projected (p := p) Z₀.marked Z₀.inc u)
    (marked : ∀ i (Z : MixedAdaptiveTower.State p S i), F.Witness Z u → Finset (Z.A →+* Ω))
    (count : ∀ i (Z : MixedAdaptiveTower.State p S i) (v : F.Witness Z u) (B : Prepared Z u),
      B.request = FixedSeed.witnessRequest F u v (marked i Z v) B.T →
      B.J = baseLabels a ha Z B.request → UniformEntin B.P Z.k B.weights.m B.weights.n) :
    ∃ V : History u (geometricEligible F u), V.stage 0 = Z₀ ∧ V.IncludesSeedMarks a ha ∧
      (∀ i, V.BoundedTags i) ∧
      (∀ i, Nonempty (F.Witness (V.stage i).toBase u)) ∧
      (∀ i, (V.stage i).toBase.geometricallyIntegral) ∧ (∀ i, IsIntegrallyClosed (V.stage i).A) ∧
      (∀ i, SeparableInclusion (V.run.ordinary i).le) ∧
      ∀ i, Nonempty (StepGeometry F u a ha marked V i) := by
  classical
  let Q (i : ℕ) (Z : State p S i) :=
    { _v : F.Witness Z.toBase u // Projected (p := p) Z.marked Z.inc u ∧ Z.toBase.geometricallyIntegral }
  let record (i : ℕ) (Z : State p S i) (job : Option U) (Y : Choice Z u job) :=
    let Z' := Z.afterPreparation Y.prepared Y.before Y.finiteBefore
    SeparableInclusion (Y.before.le.trans Y.chosen.inc) ∧
      ∃ v : F.Witness Z' u, Y.data.request = FixedSeed.witnessRequest F u v (marked i Z' v) Y.data.T ∧
      Y.data.J = baseLabels a ha Z' Y.data.request ∧ FixedSeed.certifiesOpen F u v Y.data Y.openPolynomial ∧
      (∃ v' : F.Witness Y.chosen.next u, FixedSeed.balances F u v Y.chosen v') ∧
      ∃ old : F.Witness Z.toBase u, preparationModel F u Z old Y.prepared Y.before Y.finiteBefore
  obtain ⟨V,h₀,hq,hr⟩ := exists_history_with (eligible := geometricEligible F u) Q record Z₀ ⟨start,startProj,startTensor⟩ (by
    intro i Z w job valid
    obtain ⟨P,h,hf,children,⟨v⟩,tensor,sep,model⟩ := prepare_job F u Z w.1 w.2.2 job valid
    let Z' := Z.afterPreparation P h hf
    obtain ⟨d,hr,hj,H,hH,openOK⟩ := FixedSeed.prepare_witness F u a ha v (marked i Z' v)
    let plan : Plan Z u job := ⟨P,h,hf,children,d,H,hH⟩
    refine ⟨plan,count i Z' v d hr hj,fun Y => ?_⟩
    let sel : Choice Z u job := ⟨plan,Y⟩
    obtain ⟨⟨nxt⟩,proj,balances⟩ := ordinary_successor F u sel v (marked i Z' v) hr openOK w.2.1
    obtain ⟨st,htensor,hsep⟩ := arithmetic_selection_data F u Z' v tensor Y openOK
    have seq := SeparableInclusion.trans _ _ sep hsep
    exact ⟨Y.zero_lifts_of_geometric_model st,⟨seq,v,hr,hj,openOK,balances,w.1,model⟩,⟨⟨nxt,proj,htensor⟩⟩⟩)
  have normal (i : ℕ) : IsIntegrallyClosed (V.stage i).A := by
    let := F.algebra (V.stage i).toBase
    let := F.faithful (V.stage i).toBase
    let := F.tower (V.stage i).toBase
    exact (V.stage i).toBase.normal_of_geometric (hq i).some.2.2 (hq i).some.val.normal
  refine ⟨V,h₀,?_,?_,fun i => ⟨(hq i).some.val⟩,fun i => (hq i).some.2.2,normal,?_,?_⟩
  · intro i
    obtain ⟨v,-,hj,-⟩ := (hr i).2
    rw [hj]
    exact Finset.subset_union_left
  · intro i W j hj
    obtain ⟨v,hreq,-,-⟩ := (hr i).2
    let := F.algebra (V.beforeOrdinary i)
    let := F.faithful (V.beforeOrdinary i)
    let := F.tower (V.beforeOrdinary i)
    let := v.normal
    let := v.finite
    let := v.separable
    rw [show (V.choice i).data.request.generatorBound = _ from congrArg Requests.generatorBound hreq]
    exact (v.toAffine.generatorBound F _ u (V.choice i).data.T).choose_spec W j hj
  · intro i
    have move {A B C : Subring U} (eq : B=C) {h : A≤B} {j : A≤C} (sep : SeparableInclusion h) :
        SeparableInclusion j := by subst C; exact sep
    exact move (congrArg (fun Z : State p S (i+1) => Z.A) (V.next_eq i)).symm (hr i).1
  · intro i
    obtain ⟨v,hreq,hj,good,⟨nxt,balances⟩,old,model⟩ := (hr i).2
    refine ⟨⟨old,v,nxt,?_,hj,good,balances,model⟩⟩
    rw [hreq]
    exact Finset.Subset.refl _

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive

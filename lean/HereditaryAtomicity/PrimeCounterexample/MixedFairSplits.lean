import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveRepair
import HereditaryAtomicity.PrimeCounterexample.MixedRunFibres
import HereditaryAtomicity.PrimeCounterexample.CurveEndpointBudget
import HereditaryAtomicity.PrimeCounterexample.RootDepth
import HereditaryAtomicity.PrimeCounterexample.MixedPrimeAlgebra

/-! # Primitive endpoint multiples are served on the actual fair mixed run -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open MixedEndpoints TwoEndpointTower
open scoped MixedPrimeAlgebra

variable {p s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
  {S : Subring U} {u : Fin s → S} {ι : Type*} [Fintype ι] {a : ι → S}
  {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}

/-- The recorded children belong to this selected ordinary component's
actual finite refinement, so they are present in the following union stage. -/
def RefinedChildren {i : ℕ} {Z : State p S i} (R : Round u a ha Z) (z : U)
    (P : Refinement R.chosen.next) : Prop :=
  Children (ConstantClosure p) p ⟨R.chosen.A,fun _ => R.chosen.x,1⟩
    ⟨P.ring,fun _ => P.enlarge.endpoint,1⟩ P.inc z

namespace Run
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))

/-- Use the actual inclusion of adjacent arithmetic rings on the fraction fields. -/
def fractionStep (i : ℕ) : FractionRing (V.ring i) →+* FractionRing (V.ring (i+1)) :=
  IsFractionRing.lift (g := (algebraMap _ (FractionRing (V.ring (i+1)))).comp
    (Subring.inclusion (V.increasing (Nat.le_succ i))))
    ((IsFractionRing.injective _ _).comp (Subring.inclusion_injective _))

theorem fractionStep_old (i : ℕ) (b : V.ring i) : V.fractionStep i (algebraMap _ _ b) =
    algebraMap _ _ (Subring.inclusion (V.increasing (Nat.le_succ i)) b) :=
  IsFractionRing.lift_algebraMap _ _

/-- The old primitive element stays primitive at all future stages, even
after a constant extension and the finite balanced refinement. -/
theorem primitive_later [CharP U p]
    (hs : ∀ i, letI := (V.fractionStep i).toAlgebra
      Algebra.IsSeparable (FractionRing (V.ring i)) (FractionRing (V.ring (i+1))))
    {i : ℕ} (b : V.stage i) (hb : ∀ z : FractionRing (V.stage i), z^p ≠ algebraMap _ _ b)
    {j : ℕ} (hij : i ≤ j) : ∀ z : FractionRing (V.ring j),
      z^p ≠ algebraMap _ _ (Subring.inclusion (V.increasing hij) ((V.stageEquiv i).symm b)) := by
  induction j,hij using Nat.le_induction with
  | base =>
    let E := IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (V.ring i))
      (L := FractionRing (V.stage i)) (V.stageEquiv i)
    intro z hz
    apply hb (E z)
    rw [← map_pow, hz]
    change E (algebraMap _ _ ((V.stageEquiv i).symm b)) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, (V.stageEquiv i).apply_symm_apply]
  | succ j hj ih =>
    let := (V.fractionStep j).toAlgebra
    let : CharP (FractionRing (V.ring j)) p := IsFractionRing.charP_of_isFractionRing (V.ring j) p
    let : Algebra.IsSeparable (FractionRing (V.ring j)) (FractionRing (V.ring (j+1))) := hs j
    intro z
    have h := primitive_algebraMap_of_isSeparable p _ _ ih z
    change z^p ≠ V.fractionStep j (algebraMap _ _ _) at h
    rw [V.fractionStep_old] at h
    exact h

/-- The stage-dependent first exponents selected with dyadic loss keep
every actual endpoint above seven. Both the ratio and its endpoint are
measured by the supplied length on this same arithmetic union. -/
theorem endpoint_bounds (L : NonnegativeAdditiveLength V.unionRing) (hseed : L.degree (V.e 0) = 8)
    (hratio : ∀ i, L.degree (V.y i) = L.degree (V.e i) * ((V.round i).prep.weights.m : ℝ) /
      ((V.round i).prep.weights.m + (V.round i).prep.weights.n : ℕ)) (j : ℕ) :
    (7 < L.degree (V.e j) ∧ L.degree (V.e j) ≤ 8) ∧ 0 < L.degree (V.y j) ∧
      L.degree (V.y j) < 1 / (2 : ℝ)^(j+1) := by
  let m i := (V.round i).prep.weights.m
  let M i := m i + (V.round i).prep.weights.n
  have he (i : ℕ) : V.e i ≠ 0 := fun h => (V.state i).nonzero (congrArg Subtype.val h)
  have hstep (i : ℕ) : L.degree (V.e (i+1)) = L.degree (V.e i) - L.degree (V.e i) * (m i : ℝ) / (M i : ℝ) := by
    have hy := right_ne_zero_of_mul ((V.split i).symm.trans_ne (he i))
    have eq := congrArg L.degree (V.split i)
    rw [L.map_mul _ _ (he _) hy,hratio i] at eq
    linarith only [eq]
  obtain ⟨hlo,hpos,hlt⟩ := CurveSchedule.endpoint_budget m M (fun i => L.degree (V.e i))
    hseed (fun i => Nat.zero_lt_of_lt (V.round i).prep.weights.m_large)
    (fun i => (V.round i).prep.weights.loss) hstep j
  have hab : 7 < (7 : ℝ) + 1 / (2 : ℝ)^j := lt_add_of_pos_right _ (by positivity)
  exact ⟨⟨hab.trans_le hlo.1,hlo.2⟩,(hratio j).symm ▸ hpos,(hratio j).symm ▸ hlt⟩

end Run

variable {Q : (i : ℕ) → State p S i → Type*} {G : Policy u a ha Q}
  {eligible : ∀ i, State p S i → U → Prop}

/-- Actual geometric witnesses for the one balanced split needed by the
factorization criterion. The source is a primitive function divisible
by the old endpoint. Its stage may precede or follow the scheduled job. -/
theorem FairRun.split_endpoint_multiple [CharP U p]
    (T : FairRun G eligible (fun _ _ R => RefinedChildren R))
    (L : NonnegativeAdditiveLength T.unionRing)
    (qualifies : ∀ i (z : T.ring i), 5 ≤ L.degree (T.intoUnion i z) →
      (∀ b : FractionRing (T.ring i), b^p ≠ algebraMap _ _ z) → eligible i (T.state i) z)
    (sep : ∀ i, letI := (T.fractionStep i).toAlgebra
      Algebra.IsSeparable (FractionRing (T.ring i)) (FractionRing (T.ring (i+1))))
    (h5 : ∀ i, 5 ≤ L.degree (T.e i))
    (point : ∀ i, ∃ P : (T.round i).chosen.A →+* ConstantClosure p, P (T.round i).chosen.x = 0)
    (i : ℕ) (z : T.stage i) (hz : ∀ b : FractionRing (T.stage i), b^p ≠ algebraMap _ _ z)
    (hd : T.markedEndpointAt i ∣ z) :
    ∃ (b c : T.unionRing) (m n : ℕ), b*c = z ∧ ¬p ∣ m ∧ p ∣ m+n ∧ b^m+c^n=1 ∧
      Survives T.stage T.markedEndpointAt p b ∧ Survives T.stage T.markedEndpointAt p c := by
  have hne : z ≠ 0 := fun h => hz 0 (by rw [h,map_zero,zero_pow (Fact.out : p.Prime).ne_zero])
  obtain ⟨x,hx⟩ := hd
  have hxD : (z : T.unionRing) = T.e i * (x : T.unionRing) := congrArg Subtype.val hx
  have hprod : T.e i * (x : T.unionRing) ≠ 0 := hxD.symm.trans_ne (fun h => hne (Subtype.ext h))
  obtain ⟨he,hx'⟩ := mul_ne_zero_iff.mp hprod
  have hsize : 5 ≤ L.degree (z : T.unionRing) := by
    rw [hxD,L.map_mul _ _ he hx']
    linarith [h5 i,L.nonneg _ hx']
  obtain ⟨j,hj⟩ := T.fair ((z : T.unionRing) : U) ⟨i,fun j hij =>
    qualifies j (Subring.inclusion (T.increasing hij) ((T.stageEquiv i).symm z)) hsize
      (T.toRun.primitive_later sep z hz hij)⟩
  obtain ⟨P,hP⟩ := point j
  exact T.toRun.split_of_refined_children (T.repaired j _ hj) P hP

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

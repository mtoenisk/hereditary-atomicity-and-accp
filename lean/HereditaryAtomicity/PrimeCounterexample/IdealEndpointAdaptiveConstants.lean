import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveRepairs
import HereditaryAtomicity.PrimeCounterexample.MixedFullPoints

/-! # Constants and transverse arithmetic of the marked run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

open Module IntermediateField Polynomial Filter MixedAdaptiveTower
open MixedRoundPreparation MixedSpecialization MixedPoints MixedProjection TwoEndpointProjection
open scoped Classical Polynomial
open HereditaryAtomicity.CharTwoCounterexample

variable {p : ℕ} [Fact p.Prime]
variable {U : Type*} [Field U] [Algebra (ConstantClosure p) U] {S : Subring U}
variable {s ℓ : ℕ} {u : Fin s → S} {hℓ : 0 < ℓ}
variable (V : IdealEndpointAdaptiveTower.Run p u hℓ)

def constants (i : ℕ) := (V.state i).base.k

def seedIntoUnion : S →+* V.unionRing := (V.intoUnion 0).comp (Subring.inclusion (V.state 0).base.inc)

/-- Index constants by the round at which they are selected. -/
def C (i : ℕ) := (V.round i).selected.K.restrictScalars (ZMod p)

theorem C_eq (i : ℕ) : V.C i = V.constants (i+1) := by
  change _ = (V.state (i+1)).base.k
  rw [V.next_eq i]
  rfl

theorem C_mono : Monotone V.C := fun i j h => by
  rw [V.C_eq i,V.C_eq j]
  exact V.constants_increasing (Nat.succ_le_succ h)

theorem final_constants_eq : FinalConstants p V.C = ⨆ i, V.constants i := by
  apply le_antisymm
  · apply iSup_le
    intro i
    rw [V.C_eq i]
    exact le_iSup _ (i+1)
  · apply iSup_le
    intro i
    apply le_trans _ (le_iSup V.C i)
    rw [V.C_eq i]
    exact V.constants_increasing (Nat.le_succ i)

theorem C_fin (i : ℕ) : FiniteDimensional (ZMod p) (V.C i) := by
  rw [V.C_eq i]
  change FiniteDimensional (ZMod p) (V.state (i+1)).base.k
  let := (V.state (i+1)).base.finiteK
  exact Module.Finite.of_finite

theorem C_next_degree (n : ℕ) :
    relativeDegree (V.C_mono (Nat.le_succ n)) = V.extensionDegree (n+1) := by
  have mul (i : ℕ) : finrank (ZMod p) (V.state i).base.k * V.extensionDegree i = finrank (ZMod p) (V.C i) :=
    finrank_mul_finrank (ZMod p) (V.state i).base.k (V.round i).selected.K
  let := V.C_fin n
  have he : finrank (ZMod p) (V.C n) * relativeDegree (V.C_mono (Nat.le_succ n)) = finrank (ZMod p) (V.C (n+1)) :=
    finrank_mul_finrank (ZMod p) (V.C n) (extendScalars (V.C_mono (Nat.le_succ n)))
  apply mul_left_cancel₀ (show finrank (ZMod p) (V.C n) ≠ 0 from finrank_pos.ne')
  convert he.trans (mul (n+1)).symm using 2
  exact congrArg (fun K : IntermediateField (ZMod p) (ConstantClosure p) => finrank (ZMod p) K) (V.C_eq n)

def stage (i : ℕ) : Subring V.unionRing := (V.ring i).comap V.unionRing.subtype

theorem stage_mono : Monotone V.stage := fun _ _ h _ hv => V.increasing h hv

theorem stage_cover (x : V.unionRing) : ∃ i, x ∈ V.stage i :=
  (Subring.mem_iSup_of_directed V.increasing.directed_le).mp x.property

def stageEquiv (i : ℕ) : V.ring i ≃+* V.stage i where
  toFun x := ⟨V.intoUnion i x,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem seed_integral : V.seedIntoUnion.IsIntegral := by
  intro z
  obtain ⟨j,hj⟩ := V.stage_cover z
  let z' : (V.state j).base.A := ⟨(z : U),hj⟩
  change ((V.intoUnion j).comp (Subring.inclusion (V.state j).base.inc)).IsIntegralElem (V.intoUnion j z')
  exact ((V.state j).base.finiteA.to_isIntegral z').map (V.intoUnion j)

theorem intoUnion_integral (i : ℕ) : (V.intoUnion i).IsIntegral :=
  RingHom.IsIntegral.tower_top (Subring.inclusion (V.state i).base.inc) (V.intoUnion i) V.seed_integral

/-- The actual directed union contains the entire final field of constants. -/
def scalar : FinalConstants p V.C →+* V.unionRing := by
  let f := (algebraMap (ConstantClosure p) U).comp (FinalConstants p V.C).val.toRingHom
  apply f.codRestrict
  intro z
  have hz : z.val ∈ ⨆ i, V.C i := z.property
  rw [← SetLike.mem_coe,IntermediateField.coe_iSup_of_directed V.C_mono.directed_le,
    Set.mem_iUnion] at hz
  obtain ⟨i,hi⟩ := hz
  apply le_iSup V.ring (i+1)
  change _ ∈ (V.state (i+1)).base.A
  rw [V.next_eq i]
  exact (V.post i).inc ((V.round i).selected.constants ⟨_,hi⟩)

instance unionAlgebra : Algebra (FinalConstants p V.C) V.unionRing := V.scalar.toAlgebra

def e (i : ℕ) : V.unionRing := V.intoUnion i (V.state i).base.endpoint

def newEndpoint (i : ℕ) : V.unionRing := V.ordinaryIntoUnion i (V.round i).selected.H'

theorem e_next (i : ℕ) : V.newEndpoint i = V.e (i+1) := by
  apply Subtype.ext
  change ((V.round i).selected.H' : U) = ((V.state (i+1)).base.endpoint : U)
  rw [V.next_eq i]
  rfl

theorem split (i : ℕ) : V.e i = V.e (i+1) * V.ratio i ^ ℓ := by
  rw [← V.e_next i]
  exact Subtype.ext (V.round i).selected.split.symm

theorem y_prior (j i : ℕ) (h : j < i) : V.ratio j ∈ V.stage i := by
  apply V.increasing (show j+1 ≤ i from h)
  change ((V.round j).selected.y : U) ∈ (V.state (j+1)).base.A
  rw [V.next_eq j]
  exact (V.post j).inc (V.round j).selected.y.property

def θ (i : ℕ) : FinalConstants p V.C :=
  toFinal p V.C i (algebraMap (V.state i).base.k (V.round i).selected.K (V.round i).B.θ)

def N (i : ℕ) := (V.round i).B.weights.N
def constantTerm (i : ℕ) : (ConstantClosure p) := (V.round i).selected.coeff.1

private theorem history {β : Type*} (v : (i : ℕ) → Fin i → β) (seq : ℕ → β)
    (hv : ∀ i, v (i+1) = Fin.snoc (v i) (seq i)) :
    ∀ i (j : Fin i), v i j = seq j := by
  intro i
  induction i with
  | zero => exact fun j => j.elim0
  | succ i ih =>
    intro j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [hv]
    · simpa [hv] using ih l

theorem theta_injective : Function.Injective V.θ := by
  have hv := history (fun j => (V.state j).base.θ) (fun j => (V.θ j : (ConstantClosure p)))
    (fun j => by rw [V.next_eq j]; rfl)
  have distinct {j i : ℕ} (h : j < i) : V.θ j ≠ V.θ i := by
    intro he
    apply (V.round i).B.fresh
    exact ⟨⟨j,h⟩,(hv i ⟨j,h⟩).trans (congrArg Subtype.val he)⟩
  intro j i he
  obtain h|h|h := lt_trichotomy j i
  · exact False.elim (distinct h he)
  · exact h
  · exact False.elim (distinct h he.symm)

theorem slope (i : ℕ) :
    (V.round i).B.weights.m * V.N (i+1) * 4 ≤ V.N i * (V.round (i+1)).B.weights.m := by
  let W := (V.round (i+1)).B.weights
  have hv := history (fun j => (V.state j).base.m) (fun j => (V.round j).B.weights.m)
    (fun j => by rw [V.next_eq j]; rfl)
  have hm : (V.round i).B.weights.m ≤ priorPeak (V.state (i+1)).base := by
    have h := Finset.le_sup (f := (V.state (i+1)).base.m) (Finset.mem_univ (Fin.last i))
    change (V.round i).B.weights.m ≤ Finset.univ.sup (V.state (i+1)).base.m
    exact hv (i+1) (Fin.last i) ▸ h
  have hl : (V.round i).B.weights.m * V.N (i+1) * 4 ≤ 16 * W.N * priorPeak (V.state (i+1)).base := calc
    _ = 4 * W.N * (V.round i).B.weights.m := by change _ * W.N * _ = _; ring
    _ ≤ 16 * W.N * priorPeak (V.state (i+1)).base :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hm
  exact (hl.trans W.decreases.le).trans (Nat.le_mul_of_pos_left _ (V.round i).B.weights.positive)

private theorem lookup_through {i : ℕ} {β : Type*} (v : Fin i → β) (q : β) (seq : ℕ → β) (hv : ∀ j, v j = seq j)
      (hq : q = seq i) : ∀ j ≤ i, lookup v q j = seq j := by
  intro j hj
  obtain hj|rfl := hj.lt_or_eq
  · simpa [lookup,hj] using hv ⟨j,hj⟩
  · simpa using hq

theorem avoid (i : ℕ) : V.constantTerm i ∉ excludedTransverseValues (s := s)
    (fun j => (V.θ j : (ConstantClosure p))) V.N V.constantTerm i := by
  classical
  have hθ := history (fun j => (V.state j).base.θ) (fun j => (V.θ j : (ConstantClosure p)))
    (fun j => by rw [V.next_eq j]; rfl)
  have hN := history (fun j => (V.state j).base.N) V.N (fun j => by rw [V.next_eq j]; rfl)
  have hc := history (fun j => (V.state j).base.c) V.constantTerm (fun j => by rw [V.next_eq j]; rfl)
  let Z := (V.state i).base
  let B := (V.round i).B
  let θ₀ := lookup Z.θ (B.θ : (ConstantClosure p))
  let N₀ := lookup Z.N B.weights.N
  let c₀ := lookup Z.c 0
  have eq := exclusions_congr (s := s) (i := i) (θ := θ₀) (N := N₀) (c := c₀)
    (θ' := fun j => (V.θ j : ConstantClosure p)) (N' := V.N) (c' := V.constantTerm)
    (lookup_through Z.θ (B.θ : ConstantClosure p) (fun j => (V.θ j : ConstantClosure p)) (hθ i) rfl)
    (lookup_through Z.N B.weights.N V.N (hN i) rfl)
    (fun j hj => by simpa [c₀,lookup,hj] using hc i ⟨j,hj⟩)
  intro h
  apply (V.round i).selected.avoid
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_left
  let history (j : Fin i) : Past (ConstantClosure p) := ⟨Z.θ j,Z.c j,Z.N j,Z.m j⟩
  exact (finite_exclusions s history B.θ B.weights.N Z.distinct Z.positive).mem_toFinset.mpr (eq ▸ h)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

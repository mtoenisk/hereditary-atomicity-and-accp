import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveRun
import HereditaryAtomicity.PrimeCounterexample.MixedFullPoints

/-! # Tagged ordinary rounds in the actual union of the adaptive run -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

open Module IntermediateField Polynomial Filter
open scoped Classical Polynomial
open MixedRoundPreparation MixedSpecialization MixedPoints MixedProjection TwoEndpointProjection
open HereditaryAtomicity.CharTwoCounterexample

variable {p : ℕ} [Fact p.Prime]
variable {U : Type*} [Field U] [Algebra (ConstantClosure p) U] {S : Subring U} {s : ℕ} {u : Fin s → S}
variable {ρ : Type*} [Fintype ρ] {a : ρ → S} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))

/-- Index constants by the round at which they are selected. -/
def C (i : ℕ) := (V.round i).chosen.K.restrictScalars (ZMod p)

theorem C_eq (i : ℕ) : V.C i = V.constants (i+1) := by
  change _ = (V.state (i+1)).k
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
  change FiniteDimensional (ZMod p) (V.state (i+1)).k
  let := (V.state (i+1)).finiteK
  exact Module.Finite.of_finite

theorem C_next_degree (n : ℕ) :
    relativeDegree (V.C_mono (Nat.le_succ n)) = V.extensionDegree (n+1) := by
  have mul (i : ℕ) : finrank (ZMod p) (V.state i).k * V.extensionDegree i = finrank (ZMod p) (V.C i) :=
    finrank_mul_finrank (ZMod p) (V.state i).k (V.round i).chosen.K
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
  change _ ∈ (V.state (i+1)).A
  rw [V.next_eq i]
  exact (V.post i).inc ((V.round i).chosen.constants ⟨_,hi⟩)

instance unionAlgebra : Algebra (FinalConstants p V.C) V.unionRing := V.scalar.toAlgebra

def e (i : ℕ) : V.unionRing := V.intoUnion i (V.state i).endpoint

def fromNext (i : ℕ) : (V.round i).chosen.A →+* V.unionRing := Subring.inclusion (by
  apply le_trans _ (le_iSup V.ring (i+1))
  change _ ≤ (V.state (i+1)).A
  rw [V.next_eq i]
  exact (V.post i).inc)

def y (i : ℕ) : V.unionRing := V.fromNext i (V.round i).chosen.y
def x (i : ℕ) : V.unionRing := V.fromNext i (V.round i).chosen.x

theorem e_next (i : ℕ) : V.x i = V.e (i+1) := by
  apply Subtype.ext
  change ((V.round i).chosen.x : U) = ((V.state (i+1)).endpoint : U)
  rw [V.next_eq i]
  rfl

theorem split (i : ℕ) : V.e i = V.e (i+1) * V.y i := by
  rw [← V.e_next i]
  exact Subtype.ext (V.round i).chosen.split.symm

theorem y_prior (j i : ℕ) (h : j < i) : V.y j ∈ V.stage i := by
  apply V.increasing (show j+1 ≤ i from h)
  change ((V.round j).chosen.y : U) ∈ (V.state (j+1)).A
  rw [V.next_eq j]
  exact (V.post j).inc (V.round j).chosen.y.property

def θ (i : ℕ) : FinalConstants p V.C :=
  toFinal p V.C i (algebraMap (V.state i).k (V.round i).chosen.K (V.round i).prep.θ)

def N (i : ℕ) := (V.round i).prep.weights.N
def constantTerm (i : ℕ) : (ConstantClosure p) := (V.round i).chosen.coeff.1

private theorem adjoin_transport {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (s : Set A) (hg : Algebra.adjoin ℤ s = ⊤) :
    Algebra.adjoin ℤ (e '' s) = ⊤ := by
  change Algebra.adjoin ℤ (e.toIntAlgEquiv.toAlgHom '' s) = ⊤
  rw [Algebra.adjoin_image ℤ e.toIntAlgEquiv.toAlgHom, hg, Algebra.map_top]
  exact (AlgHom.range_eq_top _).mpr e.surjective

/-- The cumulative arithmetic stages, viewed inside their own union, satisfy
the exact tagged-round equations used in the comparison of geometric points. -/
def tagged (i : ℕ) : TaggedRound p V.C i (V.stage i) (V.y i) := by
  let Z := V.state i
  let B := (V.round i).prep
  let Y := (V.round i).chosen
  let E := V.stageEquiv i
  refine
    { e := E Z.endpoint
      w := E B.P.w
      x := V.x i
      m := B.weights.m
      n := B.weights.n
      H := B.T.height
      m_pos := Nat.zero_lt_of_lt B.weights.m_large
      markerBound := le_max_left _ _
      high := B.weights.slotBound
      slots := B.T.slots
      a := E ∘ B.T.a
      generate := ?_
      slotBound := fun j hj => ⟨B.T.positive j hj,B.T.le_height j hj⟩
      c₀ := Y.coeff.1
      c₁ := Y.coeff.2.1
      c₂ := Y.coeff.2.2.1
      c₃ := Y.coeff.2.2.2
      split := Subtype.ext Y.split
      ordinary := ?_ }
  · have gen := adjoin_transport E _ B.T.generate
    exact (congrArg (Algebra.adjoin ℤ) (Set.image_comp (E : Z.A → _) B.T.a (B.T.slots : Set ℕ))).trans gen
  · apply Subtype.ext
    apply Eq.trans _ Y.ordinary
    change V.unionRing.subtype (_ + _ + _) = _
    simp only [map_add, map_pow, ← Polynomial.eval_map_apply, oldTagged, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, MixedOrdinary.cubic]
    rfl

theorem tagged_rhs (i : ℕ) : ((V.tagged i).w : V.unionRing) =
    MixedOrdinary.transverse (V.θ i) (V.seedIntoUnion ∘ u) ^ V.N i := by
  apply Subtype.ext
  change (V.state i).A.subtype ((∑ j : Fin s, _ * _) ^ (V.N i)) =
    V.unionRing.subtype ((∑ j : Fin s, _ * _) ^ (V.N i))
  simp only [map_pow,map_sum,map_mul]
  rfl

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
  have hv := history (fun j => (V.state j).θ) (fun j => (V.θ j : (ConstantClosure p)))
    (fun j => by rw [V.next_eq j]; rfl)
  have distinct {j i : ℕ} (h : j < i) : V.θ j ≠ V.θ i := by
    intro he
    apply (V.round i).prep.fresh
    exact ⟨⟨j,h⟩,(hv i ⟨j,h⟩).trans (congrArg Subtype.val he)⟩
  intro j i he
  obtain h|h|h := lt_trichotomy j i
  · exact False.elim (distinct h he)
  · exact h
  · exact False.elim (distinct h he.symm)

theorem slope (i : ℕ) :
    (V.tagged i).m * V.N (i+1) * 4 ≤ V.N i * (V.tagged (i+1)).m := by
  let W := (V.round (i+1)).prep.weights
  have hv := history (fun j => (V.state j).m) (fun j => (V.round j).prep.weights.m)
    (fun j => by rw [V.next_eq j]; rfl)
  have hm : (V.tagged i).m ≤ priorPeak (V.state (i+1)) := by
    have h := Finset.le_sup (f := (V.state (i+1)).m) (Finset.mem_univ (Fin.last i))
    change (V.round i).prep.weights.m ≤ Finset.univ.sup (V.state (i+1)).m
    exact hv (i+1) (Fin.last i) ▸ h
  have hl : (V.tagged i).m * V.N (i+1) * 4 ≤ 16 * W.N * priorPeak (V.state (i+1)) := calc
    _ = 4 * W.N * (V.tagged i).m := by change _ * W.N * _ = _; ring
    _ ≤ 16 * W.N * priorPeak (V.state (i+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hm
  exact (hl.trans W.decreases.le).trans (Nat.le_mul_of_pos_left _ (V.round i).prep.weights.positive)

private theorem lookup_through {i : ℕ} {β : Type*} (v : Fin i → β) (q : β) (seq : ℕ → β) (hv : ∀ j, v j = seq j)
      (hq : q = seq i) : ∀ j ≤ i, lookup v q j = seq j := by
  intro j hj
  obtain hj|rfl := hj.lt_or_eq
  · simpa [lookup,hj] using hv ⟨j,hj⟩
  · simpa using hq

theorem avoid (i : ℕ) : V.constantTerm i ∉ excludedTransverseValues (s := s)
    (fun j => (V.θ j : (ConstantClosure p))) V.N V.constantTerm i := by
  classical
  have hθ := history (fun j => (V.state j).θ) (fun j => (V.θ j : (ConstantClosure p)))
    (fun j => by rw [V.next_eq j]; rfl)
  have hN := history (fun j => (V.state j).N) V.N (fun j => by rw [V.next_eq j]; rfl)
  have hc := history (fun j => (V.state j).c) V.constantTerm (fun j => by rw [V.next_eq j]; rfl)
  let Z := V.state i
  let B := (V.round i).prep
  let θ₀ := lookup Z.θ (B.θ : (ConstantClosure p))
  let N₀ := lookup Z.N B.weights.N
  let c₀ := lookup Z.c 0
  have eq := exclusions_congr (s := s) (i := i) (θ := θ₀) (N := N₀) (c := c₀)
    (θ' := fun j => (V.θ j : ConstantClosure p)) (N' := V.N) (c' := V.constantTerm)
    (lookup_through Z.θ (B.θ : ConstantClosure p) (fun j => (V.θ j : ConstantClosure p)) (hθ i) rfl)
    (lookup_through Z.N B.weights.N V.N (hN i) rfl)
    (fun j hj => by simpa [c₀,lookup,hj] using hc i ⟨j,hj⟩)
  intro h
  apply (V.round i).chosen.avoid
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_left
  let history (j : Fin i) : Past (ConstantClosure p) := ⟨Z.θ j,Z.c j,Z.N j,Z.m j⟩
  exact (finite_exclusions s history B.θ B.weights.N Z.distinct Z.positive).mem_toFinset.mpr (eq ▸ h)

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

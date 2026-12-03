import HereditaryAtomicity.PrimeCounterexample.TwoEndpointPreparedPoints
import HereditaryAtomicity.PrimeCounterexample.MixedFullPoints

/-! # Tagged ordinary rounds in the actual union of the adaptive run -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

open Module IntermediateField Polynomial Filter
open scoped Classical Polynomial
open MixedAdaptiveTower MixedRoundPreparation MixedSpecialization MixedPoints MixedProjection TwoEndpointProjection
open HereditaryAtomicity.CharTwoCounterexample

variable {p : ℕ} [Fact p.Prime]
variable {U : Type*} [Field U] [Algebra (ConstantClosure p) U] {S : Subring U} {s : ℕ} {u : Fin s → S}
variable {eligible : (i : ℕ) → Adaptive.State p S i → U → Prop} (V : History u eligible)

abbrev beforeOrdinary (i : ℕ) := (V.stage i).afterPreparation (V.choice i).prepared
  (V.choice i).before (V.choice i).finiteBefore

/-- Index constants by the round at which they are selected. -/
def C (i : ℕ) := (V.choice i).chosen.K.restrictScalars (ZMod p)

theorem C_eq (i : ℕ) : V.C i = (V.stage (i+1)).k := by
  rw [V.next_eq i]
  rfl

theorem C_mono : Monotone V.C := fun i j h => by
  rw [V.C_eq i,V.C_eq j]
  exact V.run.constants (Nat.succ_le_succ h)

theorem C_fin (i : ℕ) : FiniteDimensional (ZMod p) (V.C i) := by
  rw [V.C_eq i]
  let := (V.stage (i+1)).finiteK
  exact Module.Finite.of_finite

theorem C_next_degree (n : ℕ) :
    relativeDegree (V.C_mono (Nat.le_succ n)) = V.extensionDegree (n+1) := by
  have mul (i : ℕ) : finrank (ZMod p) (V.stage i).k * V.extensionDegree i = finrank (ZMod p) (V.C i) :=
    finrank_mul_finrank (ZMod p) (V.beforeOrdinary i).k (V.choice i).chosen.K
  let := V.C_fin n
  have he : finrank (ZMod p) (V.C n) * relativeDegree (V.C_mono (Nat.le_succ n)) = finrank (ZMod p) (V.C (n+1)) :=
    finrank_mul_finrank (ZMod p) (V.C n) (extendScalars (V.C_mono (Nat.le_succ n)))
  apply mul_left_cancel₀ (show finrank (ZMod p) (V.C n) ≠ 0 from finrank_pos.ne')
  convert he.trans (mul (n+1)).symm using 2
  exact congrArg (fun K : IntermediateField (ZMod p) (ConstantClosure p) => finrank (ZMod p) K) (V.C_eq n)

def scalar : FinalConstants p V.C →+* V.run.domain := by
  let f := (algebraMap (ConstantClosure p) U).comp (FinalConstants p V.C).val.toRingHom
  apply f.codRestrict
  intro z
  have hz : z.val ∈ ⨆ i, V.C i := z.property
  rw [← SetLike.mem_coe,IntermediateField.coe_iSup_of_directed V.C_mono.directed_le,
    Set.mem_iUnion] at hz
  obtain ⟨i,hi⟩ := hz
  apply (StageUnion.mem_ring V.run.rings).mpr
  refine ⟨i+1,?_⟩
  change _ ∈ (V.stage (i+1)).A
  rw [V.next_eq i]
  exact (V.choice i).chosen.constants ⟨_,hi⟩

instance unionAlgebra : Algebra (FinalConstants p V.C) V.run.domain := V.scalar.toAlgebra

theorem chosen_y (i : ℕ) : ((V.choice i).chosen.y : U) = (V.run.y i : U) := by
  change _ = ((V.stage (i+1)).lastRatio : U)
  rw [V.next_eq i]
  rfl

theorem chosen_x (i : ℕ) : ((V.choice i).chosen.x : U) = (V.run.ep (i+1) (colour i) : U) := by
  change _ = ((V.stage (i+1)).marked.endpoint (colour i) : U)
  rw [V.next_eq i,(V.choice i).coordinate]

def θ (i : ℕ) : FinalConstants p V.C :=
  toFinal p V.C i (algebraMap (V.beforeOrdinary i).k (V.choice i).chosen.K (V.choice i).data.θ)

def N (i : ℕ) := (V.choice i).data.weights.N
def constantTerm (i : ℕ) : (ConstantClosure p) := (V.choice i).chosen.coeff.1

private theorem adjoin_transport {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (s : Set A) (hg : Algebra.adjoin ℤ s = ⊤) :
    Algebra.adjoin ℤ (e '' s) = ⊤ := by
  change Algebra.adjoin ℤ (e.toIntAlgEquiv.toAlgHom '' s) = ⊤
  rw [Algebra.adjoin_image ℤ e.toIntAlgEquiv.toAlgHom, hg, Algebra.map_top]
  exact (AlgHom.range_eq_top _).mpr e.surjective

/-- The prepared arithmetic stages, viewed inside their own union, satisfy
the tagged ordinary equation at the active endpoint of each colour. -/
def tagged (i : ℕ) : TaggedRound p V.C i (V.preparedSubring i) (V.run.y i) := by
  let Z := V.beforeOrdinary i
  let B := (V.choice i).data
  let Y := (V.choice i).chosen
  let E := V.preparedEquiv i
  refine
    { e := E Z.endpoint
      w := E B.P.w
      x := V.run.ep (i+1) (colour i)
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
      split := Subtype.ext (by
        change (V.run.ep (i+1) (colour i) : U) * (V.run.y i : U) = (Z.endpoint : U)
        rw [← V.chosen_x i, ← V.chosen_y i]
        exact Y.split)
      ordinary := ?_ }
  · have gen := adjoin_transport E _ B.T.generate
    exact (congrArg (Algebra.adjoin ℤ) (Set.image_comp (E : Z.A → _) B.T.a (B.T.slots : Set ℕ))).trans gen
  · apply Subtype.ext
    apply Eq.trans _ Y.ordinary
    change V.run.domain.toSubring.subtype (_ + _ + _) = _
    simp only [map_add, map_pow, ← Polynomial.eval_map_apply, oldTagged, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, MixedOrdinary.cubic]
    have hx : V.run.domain.toSubring.subtype (V.run.ep (i+1) (colour i)) = (Y.x : U) := (V.chosen_x i).symm
    have hy : V.run.domain.toSubring.subtype (V.run.y i) = (Y.y : U) := (V.chosen_y i).symm
    rw [hx,hy]
    rfl

theorem tagged_rhs (i : ℕ) : ((V.tagged i).w : V.run.domain) =
    MixedOrdinary.transverse (V.θ i) (V.seedInDomain ∘ u) ^ V.N i := by
  apply Subtype.ext
  change (V.prepared i).subtype ((∑ j : Fin s, _ * _) ^ (V.N i)) =
    V.run.domain.toSubring.subtype ((∑ j : Fin s, _ * _) ^ (V.N i))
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
  have hv := history (fun j => (V.stage j).θ) (fun j => (V.θ j : (ConstantClosure p)))
    (fun j => by rw [V.next_eq j]; rfl)
  have distinct {j i : ℕ} (h : j < i) : V.θ j ≠ V.θ i := by
    intro he
    apply (V.choice i).data.fresh
    exact ⟨⟨j,h⟩,(hv i ⟨j,h⟩).trans (congrArg Subtype.val he)⟩
  intro j i he
  obtain h|h|h := lt_trichotomy j i
  · exact False.elim (distinct h he)
  · exact h
  · exact False.elim (distinct h he.symm)

theorem slope (i : ℕ) :
    (V.tagged i).m * V.N (i+1) * 4 ≤ V.N i * (V.tagged (i+1)).m := by
  let W := (V.choice (i+1)).data.weights
  have hv := history (fun j => (V.stage j).m) (fun j => (V.choice j).data.weights.m)
    (fun j => by rw [V.next_eq j]; rfl)
  have hm : (V.tagged i).m ≤ priorPeak (V.beforeOrdinary (i+1)) := by
    have h := Finset.le_sup (f := (V.stage (i+1)).m) (Finset.mem_univ (Fin.last i))
    change (V.choice i).data.weights.m ≤ Finset.univ.sup (V.stage (i+1)).m
    exact hv (i+1) (Fin.last i) ▸ h
  have hl : (V.tagged i).m * V.N (i+1) * 4 ≤ 16 * W.N * priorPeak (V.beforeOrdinary (i+1)) := calc
    _ = 4 * W.N * (V.tagged i).m := by change _ * W.N * _ = _; ring
    _ ≤ 16 * W.N * priorPeak (V.beforeOrdinary (i+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hm
  exact (hl.trans W.decreases.le).trans (Nat.le_mul_of_pos_left _ (V.choice i).data.weights.positive)

private theorem lookup_through {i : ℕ} {β : Type*} (v : Fin i → β) (q : β) (seq : ℕ → β) (hv : ∀ j, v j = seq j)
      (hq : q = seq i) : ∀ j ≤ i, lookup v q j = seq j := by
  intro j hj
  obtain hj|rfl := hj.lt_or_eq
  · simpa [lookup,hj] using hv ⟨j,hj⟩
  · simpa using hq

theorem avoid (i : ℕ) : V.constantTerm i ∉ excludedTransverseValues (s := s)
    (fun j => (V.θ j : (ConstantClosure p))) V.N V.constantTerm i := by
  classical
  have hθ := history (fun j => (V.stage j).θ) (fun j => (V.θ j : (ConstantClosure p)))
    (fun j => by rw [V.next_eq j]; rfl)
  have hN := history (fun j => (V.stage j).N) V.N (fun j => by rw [V.next_eq j]; rfl)
  have hc := history (fun j => (V.stage j).c) V.constantTerm (fun j => by rw [V.next_eq j]; rfl)
  let Z := V.stage i
  let B := (V.choice i).data
  let θ₀ := lookup Z.θ (B.θ : (ConstantClosure p))
  let N₀ := lookup Z.N B.weights.N
  let c₀ := lookup Z.c 0
  have eq := exclusions_congr (s := s) (i := i) (θ := θ₀) (N := N₀) (c := c₀)
    (θ' := fun j => (V.θ j : ConstantClosure p)) (N' := V.N) (c' := V.constantTerm)
    (lookup_through Z.θ (B.θ : ConstantClosure p) (fun j => (V.θ j : ConstantClosure p)) (hθ i) rfl)
    (lookup_through Z.N B.weights.N V.N (hN i) rfl)
    (fun j hj => by simpa [c₀,lookup,hj] using hc i ⟨j,hj⟩)
  intro h
  apply (V.choice i).chosen.avoid
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_left
  let history (j : Fin i) : Past (ConstantClosure p) := ⟨Z.θ j,Z.c j,Z.N j,Z.m j⟩
  exact (finite_exclusions s history B.θ B.weights.N Z.distinct Z.positive).mem_toFinset.mpr (eq ▸ h)

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

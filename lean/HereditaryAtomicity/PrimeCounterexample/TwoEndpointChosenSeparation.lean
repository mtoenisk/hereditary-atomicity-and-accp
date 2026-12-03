import HereditaryAtomicity.PrimeCounterexample.TwoEndpointChosenTags

/-! # Separation on the constructed arithmetic union

Restrict a marked point to the literal old ring. The selected cubic already
gives its irreducible polynomial there. The larger reservation covers every
root and every future constant index, including after arbitrary conjugation.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

open Module IntermediateField Polynomial Filter
open scoped Classical Polynomial
open MixedAdaptiveTower MixedRoundPreparation MixedSpecialization MixedPoints TwoEndpointProjection
open HereditaryAtomicity.CharTwoCounterexample

variable {p : ℕ} [Fact p.Prime]
variable {U : Type*} [Field U] [Algebra (ConstantClosure p) U] {S : Subring U} {s : ℕ} {u : Fin s → S}
variable {ρ : Type*} [Fintype ρ] {a : ρ → S} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable {eligible : (i : ℕ) → Adaptive.State p S i → U → Prop} (V : History u eligible)

/-- Every ordinary selector contains the finite list of seed-point lifts; extra
protected divisor points can be supplied by the same round. -/
def IncludesSeedMarks (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤) : Prop :=
  ∀ i, stageMarks p (V.beforeOrdinary i).inc (V.seedFinite i) a ha i ⊆ (V.choice i).data.J

def marked (i : ℕ) : Finset (V.preparedSubring i →+* (ConstantClosure p)) :=
  (stageMarks p (V.beforeOrdinary i).inc (V.seedFinite i) a ha i).image
    (fun v => v.comp (V.preparedEquiv i).symm.toRingHom)

def oldPoint {i : ℕ} (v : V.preparedSubring i →+* (ConstantClosure p)) := v.comp (V.preparedEquiv i).toRingHom

theorem mem_marked {i : ℕ} (v : V.preparedSubring i →+* (ConstantClosure p)) :
    v ∈ V.marked (a := a) (ha := ha) i ↔ ∀ l, V.oldPoint v (Subring.inclusion (V.beforeOrdinary i).inc (a l)) ∈ seedValues p i := by
  let T := finite_marks p (V.beforeOrdinary i).inc (V.seedFinite i) a ha i
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    exact T.mem_toFinset.mp hw
  · intro h
    exact Finset.mem_image.mpr ⟨V.oldPoint v,T.mem_toFinset.mpr h,by ext x; rfl⟩

theorem marked_protected (list : V.IncludesSeedMarks a ha) {i : ℕ} (v : V.marked (a := a) (ha := ha) i) : V.oldPoint v.val ∈ (V.choice i).data.J := by
  apply list i
  exact (finite_marks p (V.beforeOrdinary i).inc (V.seedFinite i) a ha i).mem_toFinset.mpr
    ((V.mem_marked (ha := ha) v.val).mp v.property)

theorem marked_conjugate {i : ℕ} (v : V.preparedSubring i →+* (ConstantClosure p)) (σ : (ConstantClosure p) ≃+* (ConstantClosure p)) (h : v ∈ V.marked (a := a) (ha := ha) i) :
    σ.toRingHom.comp v ∈ V.marked (a := a) (ha := ha) i := by
  apply (V.mem_marked (ha := ha) _).mpr
  intro l
  rw [MixedPoints.mem_seedValues]
  have h₀ := (MixedPoints.mem_seedValues p i _).mp (((V.mem_marked (ha := ha) v).mp h) l)
  exact (map_pow σ _ _).symm.trans (congrArg σ h₀)

theorem eventually_in_marked (f : V.run.domain →+* (ConstantClosure p)) :
    ∀ᶠ i in atTop, f.comp (V.preparedSubring i).subtype ∈ V.marked (a := a) (ha := ha) i := by
  have h := Filter.eventually_all.mpr (fun l : ρ =>
    MixedPoints.eventually_mem_seedValues p (f (V.seedInDomain (a l))))
  filter_upwards [h] with i hi
  exact (V.mem_marked (ha := ha) _).mpr hi

private theorem relative_degree_bound {k L : Type*} [Field k] [Field L] [Algebra k L]
    (A B : IntermediateField k L) [FiniteDimensional k A] (h : A ≤ B) : relativeDegree h ≤ finrank k B := by
  have he : finrank k A * relativeDegree h = finrank k B := finrank_mul_finrank k A (extendScalars h)
  rw [← he]
  exact Nat.le_mul_of_pos_left _ finrank_pos

set_option maxHeartbeats 800000 in
def registered (list : V.IncludesSeedMarks a ha) (i : ℕ) : RegisteredFibres p V.C (V.tagged i) (V.marked (a := a) (ha := ha) i) := by
  classical
  let B := (V.choice i).data
  let Y := (V.choice i).chosen
  let K := Y.K
  letI := Y.finiteK
  let E := MixedConstantChoice.coords B.P K B.J
  let J := MixedConstantChoice.reserve B.P K Y.coeff B.weights.m B.weights.n
  let L (v : V.marked (a := a) (ha := ha) i) := MixedConstantChoice.coords B.P K {V.oldPoint v.val}
  let ev (v : V.marked (a := a) (ha := ha) i) := (MixedConstantChoice.point B.P K (V.oldPoint v.val)).comp
    (V.preparedEquiv i).symm.toRingHom
  have hle (v : V.marked (a := a) (ha := ha) i) : L v ≤ E := by
    apply IntermediateField.adjoin.mono
    apply Finset.biUnion_subset_biUnion_of_subset_left
    exact Finset.singleton_subset_iff.mpr (V.marked_protected list v)
  let ν (v : V.marked (a := a) (ha := ha) i) : B.P.points := ⟨_,V.marked_protected list v⟩
  have hf (v : V.marked (a := a) (ha := ha) i) : fibre p V.C (V.tagged i) (L v) (ev v) =
      MixedConstantChoice.sheet B.P K Y.coeff B.weights.m B.weights.n (ν v) := rfl
  refine ⟨E,J,MixedConstantChoice.finite_reserve B.P K Y.coeff B.weights.m B.weights.n,
    le_sup_left,L,hle,ev,fun _ _ => rfl,fun v => (hf v).symm ▸ Y.irreducible (ν v),?_,?_⟩
  · intro v x h
    rw [hf v] at h
    exact MixedConstantChoice.root_mem_reserve B.P K Y.coeff B.weights.m B.weights.n (ν v)
      (Y.irreducible (ν v)) h
  · intro v
    let : FiniteDimensional K (L v) := MixedConstantChoice.finite_coords B.P K _
    have hd := relative_degree_bound (L v) E (hle v)
    have old := MixedConstantChoice.common_degree_le B.P K
    exact (Nat.mul_le_mul_right _ (hd.trans old)).trans_lt B.weights.residueBound

/-- The selected data separate geometric points on the alternating tower,
including when the two points first differ in a balanced preparation. -/
theorem separates (list : V.IncludesSeedMarks a ha)
    (hdiff : (V.stage 0).marked.endpoint true = (V.stage 0).marked.endpoint false-1)
    {bound : ℕ} (blocks : ℕ → BoundedRatioBlock (FinalConstants p V.C) bound)
    (order : BoundedRatioBlock.Ordered blocks)
    (f g : V.run.domain →+* ConstantClosure p)
    (agree : ∀ n, f ((blocks n).value V.run.y) = g ((blocks n).value V.run.y)) : f=g := by
  apply V.separates_prepared hdiff _ _ blocks order f g agree
  · intro z I
    exact collision_bound p V.C V.preparedSubring V.run.y V.tagged V.θ V.N (V.seedInDomain ∘ u)
      V.tagged_rhs V.avoid z I
  intro z t
  filter_upwards [V.eventually_in_marked (a := a) (ha := ha) z,
    V.eventually_in_marked (a := a) (ha := ha) t] with i hz ht
  apply Nonempty.intro
  apply protectedPair p V.C (V.tagged i) (V.registered list i) V.C_mono V.C_fin z t hz ht
    (V.marked_conjugate (a := a) (ha := ha))
  intro n hn
  rw [V.C_next_degree]
  exact V.reserved (j := i) (i := n+1) (Nat.lt_succ_of_le hn)

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

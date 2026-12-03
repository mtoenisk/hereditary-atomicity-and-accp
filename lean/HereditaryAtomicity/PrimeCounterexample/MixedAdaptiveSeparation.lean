import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveUnion
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveSeed

/-! # Separation on the constructed arithmetic union

Restrict a marked point to the literal old ring. The selected cubic already
gives its irreducible polynomial there. The larger reservation covers every
root and every future constant index, including after arbitrary conjugation.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

open Module IntermediateField Polynomial Filter
open scoped Classical Polynomial
open MixedRoundPreparation MixedSpecialization MixedPoints TwoEndpointProjection
open HereditaryAtomicity.CharTwoCounterexample

variable {p : ℕ} [Fact p.Prime]
variable {U : Type*} [Field U] [Algebra (ConstantClosure p) U] {S : Subring U} {s : ℕ} {u : Fin s → S}
variable {ρ : Type*} [Fintype ρ] {a : ρ → S} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))

def marked (i : ℕ) : Finset (V.stage i →+* (ConstantClosure p)) :=
  (stageMarks p (V.state i).inc (V.state i).finiteA a ha i).image
    (fun v => v.comp (V.stageEquiv i).symm.toRingHom)

def oldPoint {i : ℕ} (v : V.stage i →+* (ConstantClosure p)) := v.comp (V.stageEquiv i).toRingHom

theorem mem_marked {i : ℕ} (v : V.stage i →+* (ConstantClosure p)) :
    v ∈ V.marked i ↔ ∀ l, V.oldPoint v (Subring.inclusion (V.state i).inc (a l)) ∈ seedValues p i := by
  let T := finite_marks p (V.state i).inc (V.state i).finiteA a ha i
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    exact T.mem_toFinset.mp hw
  · intro h
    exact Finset.mem_image.mpr ⟨V.oldPoint v,T.mem_toFinset.mpr h,by ext x; rfl⟩

theorem marked_protected {i : ℕ} (v : V.marked i) : V.oldPoint v.val ∈ (V.round i).prep.J := by
  rw [(V.round i).list_eq]
  apply Finset.mem_union_left
  exact (finite_marks p (V.state i).inc (V.state i).finiteA a ha i).mem_toFinset.mpr
    ((V.mem_marked v.val).mp v.property)

theorem marked_conjugate {i : ℕ} (v : V.stage i →+* (ConstantClosure p)) (σ : (ConstantClosure p) ≃+* (ConstantClosure p)) (h : v ∈ V.marked i) :
    σ.toRingHom.comp v ∈ V.marked i := by
  apply (V.mem_marked _).mpr
  intro l
  rw [MixedPoints.mem_seedValues]
  have h₀ := (MixedPoints.mem_seedValues p i _).mp (((V.mem_marked v).mp h) l)
  exact (map_pow σ _ _).symm.trans (congrArg σ h₀)

theorem eventually_in_marked (f : V.unionRing →+* (ConstantClosure p)) :
    ∀ᶠ i in atTop, f.comp (V.stage i).subtype ∈ V.marked i := by
  have h := Filter.eventually_all.mpr (fun l : ρ =>
    MixedPoints.eventually_mem_seedValues p (f (V.seedIntoUnion (a l))))
  filter_upwards [h] with i hi
  exact (V.mem_marked _).mpr hi

private theorem relative_degree_bound {k L : Type*} [Field k] [Field L] [Algebra k L]
    (A B : IntermediateField k L) [FiniteDimensional k A] (h : A ≤ B) : relativeDegree h ≤ finrank k B := by
  have he : finrank k A * relativeDegree h = finrank k B := finrank_mul_finrank k A (extendScalars h)
  rw [← he]
  exact Nat.le_mul_of_pos_left _ finrank_pos

set_option maxHeartbeats 800000 in
def registered (i : ℕ) : RegisteredFibres p V.C (V.tagged i) (V.marked i) := by
  classical
  let Z := V.state i
  let B := (V.round i).prep
  let Y := (V.round i).chosen
  let K := Y.K
  letI := Y.finiteK
  let E := MixedConstantChoice.coords B.P K B.J
  let J := MixedConstantChoice.reserve B.P K Y.coeff B.weights.m B.weights.n
  let L (v : V.marked i) := MixedConstantChoice.coords B.P K {V.oldPoint v.val}
  let ev (v : V.marked i) := (MixedConstantChoice.point B.P K (V.oldPoint v.val)).comp
    (V.stageEquiv i).symm.toRingHom
  have hle (v : V.marked i) : L v ≤ E := by
    apply IntermediateField.adjoin.mono
    apply Finset.biUnion_subset_biUnion_of_subset_left
    exact Finset.singleton_subset_iff.mpr (V.marked_protected v)
  let ν (v : V.marked i) : B.P.points := ⟨_,V.marked_protected v⟩
  have hf (v : V.marked i) : fibre p V.C (V.tagged i) (L v) (ev v) =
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

theorem separates {bound : ℕ} (blocks : ℕ → BoundedRatioBlock (FinalConstants p V.C) bound)
    (disjoint : Pairwise fun j l => Disjoint (blocks j).support (blocks l).support)
    (f g : V.unionRing →+* (ConstantClosure p)) (agree : ∀ n, f ((blocks n).value V.y) = g ((blocks n).value V.y)) : f = g := by
  let ep (b : Bool) (i : ℕ) := if b then V.e 0-1 else V.e i
  apply separating_two_endpoint_blocks V.stage V.stage_mono V.stage_cover (fun _ => false) ep V.y
    (one_endpoint_recurrence V.e V.y V.split) V.y_prior (s := s) blocks disjoint f g _ _ agree
  · intro T
    have h := collision_bound p V.C V.stage V.y V.tagged V.θ V.N (V.seedIntoUnion ∘ u)
      V.tagged_rhs V.avoid f T
    simpa only [ep,Bool.false_eq_true,ite_false,show ∀ i, (V.tagged i).x = V.e (i+1) from V.e_next] using h
  filter_upwards [V.eventually_in_marked f,V.eventually_in_marked g] with i hf hg
  apply Nonempty.intro
  apply protectedPair p V.C (V.tagged i) (V.registered i) V.C_mono V.C_fin f g hf hg V.marked_conjugate
  intro n hn
  rw [V.C_next_degree]
  exact V.reserved i (n+1) (Nat.lt_succ_of_le hn)

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

open MixedRoundPreparation MixedProjection TwoEndpointProjection MixedPoints

variable (p s : ℕ) [Fact p.Prime]
local instance : Algebra (ConstantClosure p) (MixedGeometricSeed.Ambient (Fin (s+1)) (ConstantClosure p)) :=
  (constantsMap p s).toAlgebra

/-- One arithmetic run from the actual polynomial seed separates the full
union points for every disjoint sequence of bounded weighted blocks. -/
theorem exists_separating_tower (r : ∀ i (Z : State p (ring p s) i), Tags Z.A → Requests Z)
    (op : ∀ i (Z : State p (ring p s) i), Prepared Z (retained p s) →
      {h : MvPolynomial (Fin 4) (ConstantClosure p) // h ≠ 0})
    (count : Count (retained p s) (generators p s) (generate p s) (fun _ _ => PUnit)
      (basicPolicy r op)) :
    ∃ V : Run (p := p) (u := retained p s) (a := generators p s) (ha := generate p s),
      V.state 0 = start p s ∧ ∀ bound (blocks : ℕ → BoundedRatioBlock (FinalConstants p V.C) bound),
        (Pairwise fun j l => Disjoint (blocks j).support (blocks l).support) →
        ∀ f g : V.unionRing →+* ConstantClosure p, (∀ n, f ((blocks n).value V.y) = g ((blocks n).value V.y)) → f=g := by
  let W := tower p s r op count
  exact ⟨W.val,W.property.1,fun _ blocks h f g ha => W.val.separates blocks h f g ha⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

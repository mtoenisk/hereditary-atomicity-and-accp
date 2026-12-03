import HereditaryAtomicity.PrimeCounterexample.TwoEndpointAdaptiveRun
import HereditaryAtomicity.PrimeCounterexample.MixedFullPoints

/-! # The prepared rings and actual finite point lists on the alternating tower -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

open CharTwoCounterexample MixedAdaptiveTower MixedRoundPreparation MixedPoints TwoEndpointProjection Filter
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {s : ℕ} {u : Fin s → S} {eligible : (i : ℕ) → State p S i → U → Prop}
    (V : History u eligible)

/-- The finite point and generator list lives on the ring after the balanced
preparation and before the tagged ordinary equation. -/
def prepared (i : ℕ) := (V.choice i).prepared.ring

def incPrepared (i : ℕ) : V.prepared i →+* V.run.domain :=
  (V.prepared i).subtype.codRestrict V.run.domain.toSubring fun x => by
    apply (StageUnion.mem_ring V.run.rings).mpr
    refine ⟨i+1,?_⟩
    change (x : U) ∈ (V.stage (i+1)).A
    rw [V.next_eq i]
    exact (V.choice i).chosen.inc x.property

def preparedSubring (i : ℕ) : Subring V.run.domain := (V.incPrepared i).range

def preparedEquiv (i : ℕ) : V.prepared i ≃+* V.preparedSubring i where
  toFun := (V.incPrepared i).rangeRestrict
  invFun z := ⟨(z.val : U), by
    obtain ⟨a,ha⟩ := z.property
    exact (congrArg (fun x : V.run.domain => (x : U)) ha) ▸ a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem prepared_mono : Monotone V.preparedSubring := monotone_nat_of_le_succ fun i => by
  rintro z ⟨a,rfl⟩
  have h : (a : U) ∈ (V.stage (i+1)).A := by rw [V.next_eq i]; exact (V.choice i).chosen.inc a.property
  exact ⟨⟨a,(V.choice (i+1)).before.le h⟩,rfl⟩

theorem prepared_cover (z : V.run.domain) : ∃ i, z ∈ V.preparedSubring i := by
  obtain ⟨i,hi⟩ := (StageUnion.mem_ring V.run.rings).mp z.property
  exact ⟨i,⟨z,(V.choice i).before.le hi⟩,rfl⟩

theorem ratio_in_prepared {j i : ℕ} (h : j < i) : V.run.y j ∈ V.preparedSubring i :=
  ⟨⟨_,(V.choice i).before.le (V.run.mono h (V.stage (j+1)).lastRatio.property)⟩,rfl⟩

def intoSeed (i : ℕ) : S →+* V.prepared i := Subring.inclusion ((V.stage i).inc.trans (V.choice i).before.le)

def seedInDomain : S →+* V.run.domain := (V.incPrepared 0).comp (V.intoSeed 0)

theorem seedFinite (i : ℕ) : (V.intoSeed i).Finite := (V.choice i).finiteBefore.comp (V.stage i).finiteA

variable {ρ : Type*} [Fintype ρ] (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)

/-- The actual seed-point list can be enriched by any finitely many extra
protected points on divisors. Every full point is on this list eventually. -/
theorem eventually_selected (list : ∀ i, stageMarks p ((V.stage i).inc.trans (V.choice i).before.le)
    (V.seedFinite i) a ha i ⊆ (V.choice i).data.J) (f : V.run.domain →+* ConstantClosure p) :
    ∀ᶠ i in atTop, f.comp (V.incPrepared i) ∈ (V.choice i).data.J := by
  have h := Filter.eventually_all.mpr (fun l : ρ => eventually_mem_seedValues p (f (V.seedInDomain (a l))))
  filter_upwards [h] with i hi
  apply list i
  exact (finite_marks p ((V.stage i).inc.trans (V.choice i).before.le)
    (V.seedFinite i) a ha i).mem_toFinset.mpr hi

/-- In the comparison argument the old-ring generators may come from an
intervening balanced cover; the following tests suffice on those very rings. -/
theorem separates_prepared {k : Type*} [Field k] [Algebra k V.run.domain]
    (hdiff : (V.stage 0).marked.endpoint true = (V.stage 0).marked.endpoint false-1)
    (hcoll : ∀ (f : V.run.domain →+* ConstantClosure p) (I : Finset ℕ), (I.filter
      (fun i => f (V.run.y i) = 0 ∧ f (V.run.ep (i+1) (colour i)) = 0)).card ≤ s)
    (hprotect : ∀ f g : V.run.domain →+* ConstantClosure p, ∀ᶠ i in atTop,
      Nonempty (ProtectedPair (k := k) (V.preparedSubring i) f g i (V.run.y i)))
    {b : ℕ} (blocks : ℕ → BoundedRatioBlock k b) (ho : BoundedRatioBlock.Ordered blocks)
    (f g : V.run.domain →+* ConstantClosure p)
    (hagree : ∀ n, f ((blocks n).value V.run.y) = g ((blocks n).value V.run.y)) : f=g := by
  let e := fun c i => V.run.ep i c
  have hrec : EndpointRecurrence colour e V.run.y := by
    refine ⟨V.run.split,fun c i hc => V.run.keep i hc,?_⟩
    change V.run.inc 0 _ - V.run.inc 0 _ = 1
    have hd : (V.run.atStage 0).endpoint true = (V.run.atStage 0).endpoint false-1 := hdiff
    rw [hd,map_sub,map_one]; abel
  exact separating_two_endpoint_blocks V.preparedSubring V.prepared_mono V.prepared_cover colour
    e V.run.y hrec (fun _ _ h => V.ratio_in_prepared h) blocks (fun _ _ h => ho.disjoint h)
    f g (hcoll f) (hprotect f g) hagree

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

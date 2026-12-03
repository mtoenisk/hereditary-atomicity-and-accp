import HereditaryAtomicity.PrimeCounterexample.MixedProtectedComparison
import HereditaryAtomicity.PrimeCounterexample.TransverseCollisions

/-!
# Comparison of full points across the mixed tower

Finitely many generator values define the common and individual coordinate
fields at a round. Adjoining the roots of the finitely many tagged
polynomials gives an actual finite reservation field. The full-point theorem
uses the finite schedule, these irreducible polynomials, the subsequent
reserved prime indices, and the geometric collision bound.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedPoints

open Polynomial IntermediateField Module Filter
open scoped Polynomial Classical
open MixedSpecialization TwoEndpointProjection
open HereditaryAtomicity.CharTwoCounterexample

variable {D : Type*} [CommRing D] (p : ℕ) [Fact p.Prime]
abbrev Geometry (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)
variable (C : ℕ → IntermediateField (ZMod p) (Geometry p)) [Algebra (FinalConstants p C) D]
variable {A : Subring D} {t : D} {i : ℕ} (S : TaggedRound p C i A t)

/-- Adjoin the values of all affine generators at the designated points. -/
def coordinates (T : Finset (A →+* Geometry p)) : IntermediateField (C i) (Geometry p) := by
  classical
  exact adjoin (C i) (T.biUnion fun u => S.slots.image (u ∘ S.a) : Finset (Geometry p))

theorem coordinates_finite (T : Finset (A →+* Geometry p)) :
    FiniteDimensional (C i) (coordinates p C S T) := by
  classical
  exact finiteDimensional_adjoin (fun x _ => (Algebra.IsIntegral.isIntegral (R := ZMod p) x).tower_top)

theorem coordinates_mono {T U : Finset (A →+* Geometry p)} (h : T ⊆ U) :
    coordinates p C S T ≤ coordinates p C S U := by
  classical
  apply adjoin.mono
  exact Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem mem_coordinates {T : Finset (A →+* Geometry p)} {u : A →+* Geometry p} (hu : u ∈ T) (a : A) :
    u a ∈ coordinates p C S T := by
  classical
  have ha : a ∈ Algebra.adjoin ℤ (S.a '' (S.slots : Set ℕ)) := S.generate ▸ trivial
  apply Algebra.adjoin_induction (p := fun b _ => u b ∈ coordinates p C S T) _ _ _ _ ha
  · rintro _ ⟨j,hj,rfl⟩
    exact subset_adjoin _ _ (Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩)
  · intro z
    change u (z : A) ∈ _
    rw [map_intCast]
    exact (coordinates p C S T).intCast_mem z
  · intro a b _ _ ha hb
    exact (map_add u a b) ▸ (coordinates p C S T).add_mem ha hb
  · intro a b _ _ ha hb
    exact (map_mul u a b) ▸ (coordinates p C S T).mul_mem ha hb

def labelPoint (u : A →+* Geometry p) : A →+* coordinates p C S {u} := by
  classical
  exact u.codRestrict (coordinates p C S {u}).toSubring (mem_coordinates p C S (Finset.mem_singleton_self _))

/-- The common finite reservation contains every geometric root, so each
future prime index can avoid the divisors of its one finite degree. -/
def reserveField (T : Finset (A →+* Geometry p)) : IntermediateField (C i) (Geometry p) := by
  classical
  let roots := T.biUnion (fun u =>
    ((fibre p C S (coordinates p C S {u}) (labelPoint p C S u)).map
      (algebraMap (coordinates p C S {u}) (Geometry p))).roots.toFinset)
  exact coordinates p C S T ⊔ adjoin (C i) (roots : Set (Geometry p))

theorem reserveField_finite (T : Finset (A →+* Geometry p)) : FiniteDimensional (C i) (reserveField p C S T) := by
  let := coordinates_finite p C S T
  unfold reserveField
  have fin (s : Finset (Geometry p)) : FiniteDimensional (C i) (adjoin (C i) (s : Set (Geometry p))) :=
    finiteDimensional_adjoin (fun x _ => (Algebra.IsIntegral.isIntegral (R := ZMod p) x).tower_top)
  infer_instance

private theorem relativeDegree_le_total {k K : Type*} [Field k] [Field K] [Algebra k K]
    (A B : IntermediateField k K) [FiniteDimensional k A] (h : A ≤ B) : relativeDegree h ≤ finrank k B := by
  have hm : finrank k A * relativeDegree h = finrank k B := finrank_mul_finrank k A (extendScalars h)
  rw [← hm]
  exact Nat.le_mul_of_pos_left _ finrank_pos

def register (T : Finset (A →+* Geometry p))
    (hirr : ∀ u ∈ T, Irreducible (fibre p C S (coordinates p C S {u}) (labelPoint p C S u)))
    (hlarge : finrank (C i) (coordinates p C S T) * (i * (S.m+S.H)) < S.n) :
    RegisteredFibres p C S T := by
  classical
  let leE (u : T) := coordinates_mono p C S (Finset.singleton_subset_iff.mpr u.property)
  refine ⟨coordinates p C S T, reserveField p C S T, reserveField_finite p C S T, le_sup_left,
    (fun u => coordinates p C S {u.val}), leE, (fun u => labelPoint p C S u.val), (fun _ _ => rfl),
    (fun u => hirr u.val u.property), ?_, ?_⟩
  · intro u r hr
    apply (show adjoin (C i) _ ≤ reserveField p C S T from le_sup_right)
    apply subset_adjoin
    apply Finset.mem_biUnion.mpr
    refine ⟨u.val,u.property,Multiset.mem_toFinset.mpr ((mem_roots ?_).mpr ?_)⟩
    · exact Polynomial.map_ne_zero (hirr u.val u.property).ne_zero
    · exact (eval_map_algebraMap _ _).trans hr
  · intro u
    let : FiniteDimensional (C i) (coordinates p C S {u.val}) := coordinates_finite p C S {u.val}
    exact (Nat.mul_le_mul_right _ (relativeDegree_le_total _ _ (leE u))).trans_lt hlarge

/-- In the one-endpoint construction the unused colour can be held fixed
at the translate of the initial endpoint; the comparison then uses only
the original recurrence. -/
theorem one_endpoint_recurrence (e y : ℕ → D) (h : ∀ i, e i = e (i+1) * y i) :
    EndpointRecurrence (fun _ => false) (fun b i => if b then e 0-1 else e i) y where
  split := h
  retain := by
    intro b i hb
    cases b with
    | false => exact False.elim (hb rfl)
    | true => rfl
  seeds := by simp

/-- Avoidance by the chosen constants bounds the collision count for every
point, even when its constant embedding is nontrivial. -/
theorem collision_bound (stages : ℕ → Subring D) (y : ℕ → D)
    (round : (i : ℕ) → TaggedRound p C i (stages i) (y i))
    {s : ℕ} (θ : ℕ → FinalConstants p C) (N : ℕ → ℕ) (v : Fin s → D)
    (hw : ∀ i, ((round i).w : D) = MixedOrdinary.transverse (θ i) v ^ N i)
    (avoid : ∀ i, ((round i).c₀ : Geometry p) ∉ excludedTransverseValues (s := s)
      (fun j => (θ j : Geometry p)) N (fun j => ((round j).c₀ : Geometry p)) i)
    (f : D →+* Geometry p) (I : Finset ℕ) :
    (I.filter (fun i => f (y i) = 0 ∧ f (round i).x = 0)).card ≤ s := by
  obtain ⟨σ,hσ⟩ := exists_ambient_extension p C (f.comp (algebraMap (FinalConstants p C) D))
  apply point_collision_card_le_of_ordinary f θ (fun j => toFinal p C j (round j).c₀)
    (fun j => toFinal p C j (round j).c₁) (fun j => toFinal p C j (round j).c₂)
    (fun j => toFinal p C j (round j).c₃) N (fun j => (round j).m) (fun j => (round j).n) v
    (fun j => (round j).x) y (fun j => (round j).slots) (fun j l => ((round j).a l : D))
    (fun j l hl => lt_trans (by decide : 0 < 6) ((round j).slotBound l hl).1)
    (fun j => (round j).m_pos) (fun j => (show 0 < 6 by decide).trans_le ((round j).markerBound.trans (round j).high.le))
    (fun j => (round j).ordinary.trans (hw j)) _ I
  intro j
  have ha := mt (excludedTransverseValues_conjugate (s := s) (fun j => (θ j : Geometry p)) N
    (fun j => ((round j).c₀ : Geometry p)) j σ.toRingEquiv (round j).c₀).mp (avoid j)
  have eq (z : FinalConstants p C) : f (algebraMap (FinalConstants p C) D z) =
      σ.toRingEquiv (z : Geometry p) := (hσ z).symm
  have val (j : ℕ) (z : C j) : ((toFinal p C j z : FinalConstants p C) : Geometry p) = (z : Geometry p) := rfl
  simpa only [Function.comp_def, eq, val] using ha

/-- Once the registered prime factors are respected, any two full geometric
points agreeing on an infinite disjoint family of bounded-weight blocks
coincide. The seed rule chooses the finite labels for every stage. -/
theorem full_points_agree (hC : Monotone C) (hfin : ∀ n, FiniteDimensional (ZMod p) (C n))
    (stages : ℕ → Subring D) (hmono : Monotone stages) (hcover : ∀ x : D, ∃ i, x ∈ stages i)
    {ρ : Type*} [Fintype ρ] (a : ρ → stages 0) (hgen : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (hfinite : ∀ i, (Subring.inclusion (hmono (Nat.zero_le i))).Finite)
    (colour : ℕ → Bool) (e : Bool → ℕ → D) (y : ℕ → D) (hrec : EndpointRecurrence colour e y)
    (hprior : ∀ j i, j < i → y j ∈ stages i) (round : (i : ℕ) → TaggedRound p C i (stages i) (y i))
    (hirr : ∀ i u, u ∈ markedPoints p stages hmono a hgen hfinite i →
      Irreducible (fibre p C (round i) (coordinates p C (round i) {u}) (labelPoint p C (round i) u)))
    (hsize : ∀ i, finrank (C i) (coordinates p C (round i) (markedPoints p stages hmono a hgen hfinite i)) *
      (i * ((round i).m + (round i).H)) < (round i).n)
    (hstep : ∀ i n, i ≤ n → let q := relativeDegree (hC (Nat.le_succ n))
      q.Prime ∧ q ∉ (finrank (C i) (reserveField p C (round i) (markedPoints p stages hmono a hgen hfinite i))).primeFactors)
    {s bound : ℕ} (blocks : ℕ → BoundedRatioBlock (FinalConstants p C) bound)
    (hdis : Pairwise fun j l => Disjoint (blocks j).support (blocks l).support) (f g : D →+* Geometry p)
    (θ : ℕ → FinalConstants p C) (N : ℕ → ℕ) (v : Fin s → D)
    (hsucc : ∀ i, (round i).x = e (colour i) (i+1))
    (hw : ∀ i, ((round i).w : D) = MixedOrdinary.transverse (θ i) v ^ N i)
    (avoid : ∀ i, ((round i).c₀ : Geometry p) ∉ excludedTransverseValues (s := s)
      (fun j => (θ j : Geometry p)) N (fun j => ((round j).c₀ : Geometry p)) i)
    (hagree : ∀ n, f ((blocks n).value y) = g ((blocks n).value y)) : f = g := by
  let T := markedPoints p stages hmono a hgen hfinite
  have H := markedPoints_spec p stages hmono a hgen hfinite
  let R i := register p C (round i) (T i) (hirr i) (hsize i)
  apply separating_two_endpoint_blocks stages hmono hcover colour e y hrec hprior (s := s) blocks hdis f g _ _ hagree
  · intro I
    simpa only [hsucc] using collision_bound p C stages y round θ N v hw avoid f I
  filter_upwards [H.2 f,H.2 g] with i hf hg
  exact ⟨protectedPair p C (round i) (R i) hC hfin f g hf hg (H.1 i) (hstep i)⟩

end HereditaryAtomicity.PrimeCounterexample.MixedPoints

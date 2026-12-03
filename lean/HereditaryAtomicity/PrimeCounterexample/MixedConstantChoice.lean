import HereditaryAtomicity.PrimeCounterexample.MixedExceptionalDescent
import HereditaryAtomicity.PrimeCounterexample.MixedResidueTower

/-!
# Choosing mixed constant fields after fixing the geometric data

The labels and their old coordinate field are selected before the sheet
degree. The geometric open and excluded constant terms are then fixed,
independently of the extension degree. Entin's uniform estimate is needed
only for the resulting concrete orbit polynomials. After choosing one cubic
we adjoin all of their roots to obtain the finite reservation for later rounds.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

open Polynomial Module IntermediateField
open scoped Polynomial IntermediateField
open MixedSpecialization
open HereditaryAtomicity.CharTwoCounterexample

variable {A k Ω : Type*} [CommRing A] [Field k] [Field Ω] [Algebra k Ω]

/-- Data already available on the old ring. The geometric points, coefficient
functions, and their slots do not depend on the new constants or cubic. -/
structure Labels (A Ω : Type*) [CommRing A] [Field Ω] where
  points : Finset (A →+* Ω)
  slots : Finset ℕ
  tags : ℕ → A
  generate : Algebra.adjoin ℤ (tags '' (slots : Set ℕ)) = ⊤
  e : A
  w : A

variable (P : Labels A Ω)

def values (U : Finset (A →+* Ω)) : Finset Ω := by
  classical
  exact U.biUnion fun u => P.slots.image (u ∘ P.tags)

/-- Coordinate field with the specified constants. This definition is used
both for the old bound and for the polynomials over the selected constants. -/
def coords (k : Type*) [Field k] [Algebra k Ω] (U : Finset (A →+* Ω)) : IntermediateField k Ω :=
  adjoin k (values P U : Set Ω)

theorem finite_coords (k : Type*) [Field k] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    (U : Finset (A →+* Ω)) : FiniteDimensional k (coords P k U) :=
  finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral (R := k) x

theorem eval_mem (k : Type*) [Field k] [Algebra k Ω] {U : Finset (A →+* Ω)}
    {u : A →+* Ω} (hu : u ∈ U) (a : A) : u a ∈ coords P k U := by
  classical
  have ha : a ∈ Algebra.adjoin ℤ (P.tags '' (P.slots : Set ℕ)) := P.generate ▸ trivial
  apply Algebra.adjoin_induction (p := fun b _ => u b ∈ coords P k U) _ _ _ _ ha
  · rintro _ ⟨j,hj,rfl⟩
    exact subset_adjoin _ _ (Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩)
  · intro z
    change u (z : A) ∈ _
    rw [map_intCast]
    exact (coords P k U).intCast_mem z
  · intro a b _ _ ha hb
    exact (map_add u a b) ▸ (coords P k U).add_mem ha hb
  · intro a b _ _ ha hb
    exact (map_mul u a b) ▸ (coords P k U).mul_mem ha hb

def point (k : Type*) [Field k] [Algebra k Ω] (u : A →+* Ω) : A →+* coords P k {u} := by
  classical
  exact u.codRestrict (coords P k {u}).toSubring (eval_mem P k (Finset.mem_singleton_self _) )

theorem common_degree_le [Algebra.IsAlgebraic k Ω] (K : IntermediateField k Ω)
    [FiniteDimensional k K] :
    finrank K (coords P K P.points) ≤ finrank k (coords P k P.points) := by
  let E := coords P k P.points
  let : FiniteDimensional k E := finite_coords P k P.points
  have eq : extendScalars (show K ≤ K ⊔ E from le_sup_left) = coords P K P.points := by
    apply restrictScalars_injective k
    rw [extendScalars_restrictScalars, coords, restrictScalars_adjoin_eq_sup]
    rfl
  exact eq ▸ compositum_cost_le K E K le_rfl le_sup_left

def sheet (K : IntermediateField k Ω) (c : Parameters K) (m n : ℕ)
    (u : P.points) : (coords P K {u.val})[X] :=
  let v := point P K u.val
  let φ := algebraMap K (coords P K {u.val})
  taggedFibre (v P.e) (v P.w) (fun j : P.slots => v (P.tags j)) Subtype.val
    (φ c.1) (φ c.2.1) (φ c.2.2.1) (φ c.2.2.2) m n

section Count

variable [Finite k] [Algebra.IsAlgebraic k Ω]

omit [Finite k] in
private theorem finite_label (K : IntermediateField k Ω) (u : A →+* Ω) :
    FiniteDimensional K (coords P K {u}) := by
  exact finiteDimensional_adjoin fun x _ => (Algebra.IsIntegral.isIntegral (R := k) x).tower_top

/-- The very set of cubics used by the finite-field estimate, over the
new constants but built from the fixed geometric evaluations. Repetition of
conjugate labels imposes the same irreducibility condition. -/
def goodCubics (K : IntermediateField k Ω) [FiniteDimensional k K] (m n : ℕ) : Finset (Parameters K) := by
  classical
  letI : Finite K := Module.finite_of_finite k
  letI : Fintype K := Fintype.ofFinite _
  letI (u : P.points) : FiniteDimensional K (coords P K {u.val}) := finite_label P K u.val
  letI (u : P.points) : Finite (coords P K {u.val}) := Module.finite_of_finite K
  exact irreducibleCubics (labelOrbit (K := K) (fun u : P.points => coords P K {u.val})
    (fun u => point P K u.val P.e) (fun u => point P K u.val P.w)
    (fun u (j : P.slots) => point P K u.val (P.tags j)) Subtype.val m n)

/-- A weak numerical consequence of Entin's simultaneous specialization
theorem. M to the number of labels is a uniform upper bound for the product
of the geometric sheet degrees of the distinct representatives. Only this
inequality, for sufficiently large allowed constants, is an analytic input. -/
def UniformEntin (k : Type*) [Field k] [Finite k] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    (m n : ℕ) : Prop :=
  ∃ B period : ℕ, 0 < period ∧ ∀ (K : IntermediateField k Ω) [FiniteDimensional k K],
    (finrank k K).Prime → finrank k K ≡ 1 [MOD period] →
    finrank k K ≡ 1 [MOD finrank k (coords P k P.points)] →
    B < Nat.card K → (Nat.card K)^4 ≤ 2 * (m+n)^P.points.card * (goodCubics P K m n).card

/-- A bound valid on the coordinate progression alone specializes the
twist-period formulation by taking period one. -/
theorem UniformEntin.of_coordinate_progression {m n B : ℕ}
    (h : ∀ (K : IntermediateField k Ω) [FiniteDimensional k K],
      (finrank k K).Prime → finrank k K ≡ 1 [MOD finrank k (coords P k P.points)] →
      B < Nat.card K → (Nat.card K)^4 ≤ 2*(m+n)^P.points.card*(goodCubics P K m n).card) :
    UniformEntin P k m n :=
  ⟨B,1,Nat.one_pos,fun K _ hp _ he hcard => h K hp he hcard⟩

/-- The actual reservation field after the selected cubic is known. It is
formed over that round's constants and contains all roots over each label. -/
def reserve (K : IntermediateField k Ω) (c : Parameters K) (m n : ℕ) : IntermediateField K Ω := by
  classical
  let roots := Finset.univ.biUnion fun u : P.points =>
    ((sheet P K c m n u).map (algebraMap (coords P K {u.val}) Ω)).roots.toFinset
  exact coords P K P.points ⊔ adjoin K (roots : Set Ω)

omit [Finite k] in
theorem finite_reserve (K : IntermediateField k Ω) (c : Parameters K) (m n : ℕ) :
    FiniteDimensional K (reserve P K c m n) := by
  have finiteValues (U : Finset Ω) : FiniteDimensional K (adjoin K (U : Set Ω)) :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsIntegral.isIntegral (R := k) x).tower_top
  let : FiniteDimensional K (coords P K P.points) := finiteValues _
  unfold reserve
  infer_instance

omit [Finite k] [Algebra.IsAlgebraic k Ω] in
theorem root_mem_reserve (K : IntermediateField k Ω) (c : Parameters K) (m n : ℕ)
    (u : P.points) {r : Ω} (hi : Irreducible (sheet P K c m n u))
    (hr : aeval r (sheet P K c m n u) = 0) : r ∈ reserve P K c m n := by
  classical
  apply (show adjoin K _ ≤ reserve P K c m n from le_sup_right)
  apply subset_adjoin
  exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots
    (Polynomial.map_ne_zero hi.ne_zero)).mpr ((eval_map_algebraMap _ _).trans hr))⟩

/-- Expose rational exclusions by intersection with the new coefficient
field. The number of excluded values is bounded before that field is chosen. -/
private def exclusions (K : IntermediateField k Ω) [Fintype K] (X : Finset Ω) : Finset K := by
  classical
  exact Finset.univ.filter (fun x => (x : Ω) ∈ X)

private theorem exists_large_field [IsAlgClosed Ω] (W period : ℕ) (hperiod : 0 < period) (forbidden : Finset ℕ) :
    ∃ K : IntermediateField k Ω, FiniteDimensional k K ∧ W < finrank k K ∧ W < Nat.card K ∧
      (finrank k K).Prime ∧ finrank k K ≡ 1 [MOD period] ∧ finrank k K ≡ 1 [MOD finrank k (coords P k P.points)] ∧
      finrank k K ∉ forbidden := by
  classical
  let : FiniteDimensional k (coords P k P.points) := finite_coords P k P.points
  obtain ⟨q,hq,hprime,hcong,havoid⟩ := exists_prime_degree_avoiding
    (Nat.lcm period (finrank k (coords P k P.points))) W (Nat.lcm_pos hperiod finrank_pos).ne' forbidden
  obtain ⟨a,ha⟩ := exists_constant_of_degree k q hprime.ne_zero
  let f : AlgebraicClosure k →ₐ[k] Ω := IsAlgClosed.lift
  let b := f a
  let K := k⟮b⟯
  have hi := Algebra.IsIntegral.isIntegral (R := k) b
  let : FiniteDimensional k K := adjoin.finiteDimensional hi
  let : Finite K := Module.finite_of_finite k
  let : Fintype K := Fintype.ofFinite _
  have hdeg : finrank k K = q := (adjoin.finrank hi).trans ((congrArg natDegree
    (minpoly.algHom_eq f f.injective a)).trans ha)
  have hcard : W < Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K := k), hdeg]
    exact hq.trans (q.lt_two_pow_self.trans_le (Nat.pow_le_pow_left Finite.one_lt_card q))
  refine ⟨K,inferInstance,?_,hcard,?_,?_,?_,?_⟩ <;> rw [hdeg]
  · exact hq
  · exact hprime
  · exact hcong.of_dvd (Nat.dvd_lcm_left ..)
  · exact hcong.of_dvd (Nat.dvd_lcm_right ..)
  · exact havoid

set_option maxHeartbeats 600000 in
private theorem at_field (K : IntermediateField k Ω) [FiniteDimensional k K]
    {m n : ℕ} (hn : 6 < n) (hs : ∀ j ∈ P.slots, j < n)
    (H : MvPolynomial (Fin 4) Ω) (hH : H ≠ 0) (X : Finset Ω) (D : ℕ)
    (hp : (finrank k K).Prime)
    (hsize : 2*D*(H.totalDegree+(Nat.card k+X.card)) < Nat.card K)
    (ht : (Nat.card K)^4 ≤ 2*D*(goodCubics P K m n).card) :
    ∃ c : Parameters K, MvPolynomial.eval (algebraMap K Ω ∘ coordinates c) H ≠ 0 ∧
      (c.1 : Ω) ∉ X ∧ k⟮c.1⟯ = ⊤ ∧ c.2.2.2 ≠ 0 ∧ ∀ u, Irreducible (sheet P K c m n u) := by
  classical
  let : Finite K := Module.finite_of_finite k
  let : Fintype K := Fintype.ofFinite _
  let E := exclusions K X
  have hE : E.card ≤ X.card := Finset.card_le_card_of_injOn ((↑) : K → Ω)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ _ _ _ h => Subtype.ext h)
  let L (u : P.points) : Type _ := coords P K {u.val}
  let instFin (u : P.points) : FiniteDimensional K (L u) := finite_label P K u.val
  let instF (u : P.points) : Finite (L u) := Module.finite_of_finite K
  let hG (u : P.points) : IsGalois K (L u) := inferInstance
  let e (u : P.points) : L u := point P K u.val P.e
  let w (u : P.points) : L u := point P K u.val P.w
  let tags (u : P.points) (j : P.slots) : L u := point P K u.val (P.tags j)
  let O := labelOrbit (K := K) (I := P.points) (ι := P.slots) L e w tags Subtype.val m n
  have eq : goodCubics P K m n = irreducibleCubics O := rfl
  rw [eq] at ht
  have hb : 2*D*(H.totalDegree+(Nat.card k+E.card)) < Nat.card K :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_left hE _) _)).trans_lt hsize
  obtain ⟨c,hopen,hx,hgen,hlead,hfib⟩ := MixedExceptionalDescent.exists_tagged_cubic_avoiding_geometric_equation
    (k := k) (K := K) (Ω := Ω) (m := m) (I := P.points) (ι := P.slots) L e w tags Subtype.val hn (fun j : P.slots => hs j j.property)
    hp E H hH D hb ht
  exact ⟨c,hopen,fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),hgen,hlead,hfib⟩

/-- Fix the ideal-theoretic and size data first. Choose one finite extension
inside the specified closure and one cubic satisfying all open and arithmetic
conditions, respecting precisely the accumulated reservations. -/
theorem exists_extension_cubic_congr [IsAlgClosed Ω] (m n : ℕ) (hn : 6 < n)
    (hs : ∀ j ∈ P.slots, j < n) (H : MvPolynomial (Fin 4) Ω) (hH : H ≠ 0)
    (X : Finset Ω) (forbidden : Finset ℕ) (sizeBound period : ℕ) (hperiod : 0 < period) (count : UniformEntin P k m n) :
    ∃ (K : IntermediateField k Ω), FiniteDimensional k K ∧ sizeBound < finrank k K ∧
      (finrank k K).Prime ∧ finrank k K ≡ 1 [MOD period] ∧ finrank k K ≡ 1 [MOD finrank k (coords P k P.points)] ∧
      finrank k K ∉ forbidden ∧ ∃ c : Parameters K,
      MvPolynomial.eval (algebraMap K Ω ∘ MixedSpecialization.coordinates c) H ≠ 0 ∧
      (c.1 : Ω) ∉ X ∧ k⟮c.1⟯ = ⊤ ∧ c.2.2.2 ≠ 0 ∧ ∀ u, Irreducible (sheet P K c m n u) := by
  classical
  obtain ⟨B,deck,hdeck,hB⟩ := count
  let D := (m+n)^P.points.card
  let W := max sizeBound (max B (2*D*(H.totalDegree+(Nat.card k+X.card))))
  obtain ⟨K,hK,hq,hcard,hp,hboth,hcong,ha⟩ := exists_large_field (k := k) P W
    (Nat.lcm period deck) (Nat.lcm_pos hperiod hdeck) forbidden
  let := hK
  refine ⟨K,hK,(le_max_left _ _).trans_lt hq,hp,hboth.of_dvd (Nat.dvd_lcm_left ..),hcong,ha,?_⟩
  exact at_field P K hn hs H hH X D hp (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hcard)
    (hB K hp (hboth.of_dvd (Nat.dvd_lcm_right ..)) hcong (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hcard))

/-- Select on the progression prescribed by the density estimate. -/
theorem exists_extension_cubic [IsAlgClosed Ω] (m n : ℕ) (hn : 6 < n)
    (hs : ∀ j ∈ P.slots, j < n) (H : MvPolynomial (Fin 4) Ω) (hH : H ≠ 0)
    (X : Finset Ω) (forbidden : Finset ℕ) (sizeBound : ℕ) (count : UniformEntin P k m n) :
    ∃ (K : IntermediateField k Ω), FiniteDimensional k K ∧ sizeBound < finrank k K ∧
      (finrank k K).Prime ∧ finrank k K ≡ 1 [MOD finrank k (coords P k P.points)] ∧
      finrank k K ∉ forbidden ∧ ∃ c : Parameters K,
      MvPolynomial.eval (algebraMap K Ω ∘ MixedSpecialization.coordinates c) H ≠ 0 ∧
      (c.1 : Ω) ∉ X ∧ k⟮c.1⟯ = ⊤ ∧ c.2.2.2 ≠ 0 ∧ ∀ u, Irreducible (sheet P K c m n u) := by
  obtain ⟨K,hK,hsz,hp,-,he,ha,c,hc⟩ := exists_extension_cubic_congr P m n hn hs H hH X forbidden
    sizeBound 1 Nat.one_pos count
  exact ⟨K,hK,hsz,hp,he,ha,c,hc⟩

end Count

end HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

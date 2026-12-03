import HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn

/-! # Block separation and return across arbitrary intervening affine orders -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn

open Filter Polynomial CharTwoCounterexample StageUnion
open scoped Polynomial WithZero

variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "Ω" => AlgebraicClosure (ZMod p)
variable {E : Type*} [Field E] [Algebra (ZMod p) E] [Algebra (ZMod p)[X] E]
    [IsScalarTower (ZMod p) (ZMod p)[X] E]
    (A : ℕ →o Subalgebra (ZMod p)[X] E)
local notation "D" => StageUnion.ring A

/-- The pole conditions on a raw affine order use only its fraction
valuation and the residue field of its unique boundary point. -/
structure PoleData (k₀ : Type*) [Field k₀] (B : Type*) [CommRing B] [IsDomain B] [Algebra k₀ B] where
  v : Valuation (FractionRing B) ℤᵐ⁰
  nonnegative : ∀ w : B, w ≠ 0 → 1 ≤ v (algebraMap B _ w)
  cancel : ∀ x y : B, algebraMap B (FractionRing B) y ≠ 0 →
    v (algebraMap B _ x) = v (algebraMap B _ y) →
    ∃ c : k₀, v (algebraMap B _ (x - algebraMap k₀ B c * y)) < v (algebraMap B _ x)
  positive : ∀ w : B, w ∉ (algebraMap k₀ B).range → 1 < v (algebraMap B _ w)

theorem integral_first_block (integral : ∀ j, Algebra.IsIntegral k[X] (A j))
    (pole : ∀ j, PoleData k (A j)) (y : ℕ → D) {R : ℕ} (b : ℕ → BoundedRatioBlock k R)
    (hn : ∀ i ∈ (b 0).support, y i ≠ 0 ∧ ¬ IsUnit (y i)) :
    Algebra.IsIntegral (BoundedRatioBlock.prefixRing b y 1) D := by
  let w := (b 0).value y
  obtain ⟨j,hj⟩ := (StageUnion.mem_ring A).mp w.property
  let t : A j := ⟨(w : E),hj⟩
  let f := (StageUnion.inclusion A j).restrictScalars k
  have nonconstant : t ∉ (algebraMap k (A j)).range := by
    rintro ⟨c,hc⟩
    exact CurveAffineProjection.block_not_constant y (b 0) hn
      ⟨c,(f.commutes c).symm.trans (congrArg f hc)⟩
  apply CurveAffineProjection.integral_single_block_prefix_of_stage p A integral y b j t rfl
  exact CurveAffineProjection.finite_over_function_of_discrete_valuation (pole j).v
    (IsScalarTower.toAlgHom k (A j) (FractionRing (A j))) (IsFractionRing.injective _ _)
    (pole j).nonnegative (pole j).cancel t ((pole j).positive t nonconstant)

variable (ord : ℕ → ℕ)
local notation "B" => fun i => A (ord i)
local notation "incl" => fun i => AlgHom.toRingHom (StageUnion.inclusion A (ord i))
variable {ι : ℕ → Type*} [∀ i, Fintype (ι i)] (points : (i : ℕ) → ι i ↪ Ideal (A (ord i)))
    (K : ℕ → Subfield (AlgebraicClosure (ZMod p))) [∀ i, Fintype (K i)]
    (e y : ℕ → StageUnion.ring A) (old : ∀ i, A (ord i))
    (data : ∀ i, Round p (StageUnion.inclusion A (ord i)).toRingHom
      (algebraMap (ZMod p)[X] (A (ord i)) X) (old i) (e (i+1)) (y i) (points i) (K i) i)

include data in
private theorem eventually_protected (f : D →+* Ω) :
    ∀ᶠ i in atTop, ∃ a, RingHom.ker (f.comp (incl i)) = points i a := by
  let z := algebraMap k[X] D X
  filter_upwards [eventually_ge_atTop ((minpoly k (f z)).natDegree)] with i hi
  let u := f.comp (incl i)
  let J := RingHom.ker u
  have hm : J.IsMaximal := by
    let := u.toAlgebra
    let : IsScalarTower k (B i) Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    let := Algebra.IsIntegral.tower_top (S := B i) (T := Ω) k
    exact Algebra.ker_algebraMap_isMaximal_of_isIntegral (B i) Ω
  apply (data i).covers J hm
  let v : ((B i) ⧸ J) →ₐ[k] Ω :=
    ⟨pointResidueHom u rfl,fun r => DFunLike.congr_fun
      (Subsingleton.elim ((pointResidueHom u rfl).comp (algebraMap k _)) (algebraMap k _)) r⟩
  rw [← minpoly.algHom_eq v (pointResidueHom_injective u rfl)]
  exact hi

include data in
/-- Only the ordinary indices need separating fibres. Points on the union
are eventually distinct there even if singular finite steps intervene. -/
theorem ordered_blocks_separate (cofinal : Tendsto ord atTop atTop)
    (before : ∀ i, incl i (old i) = e i) (prior : ∀ j i, j < i → (y j : E) ∈ A (ord i))
    {R : ℕ} (b : ℕ → BoundedRatioBlock k R) (ordered : BoundedRatioBlock.Ordered b)
    (f g : D →+* Ω) (agree : ∀ n, f ((b n).value y) = g ((b n).value y)) : f = g := by
  have step (i : ℕ) : e i = e (i+1)*y i := ((data i).product.trans (before i)).symm
  apply disjoint_blocks_separate_of_late_comparison p y K _ _ b
    (fun _ _ hij => ordered.disjoint hij) f g agree
  · intro f g diff
    have distinct : ∀ᶠ i in atTop, f.comp (incl i) ≠ g.comp (incl i) := by
      obtain ⟨x,hx⟩ : ∃ x, f x ≠ g x := by
        by_contra! h
        exact diff (RingHom.ext h)
      obtain ⟨n,hn⟩ := (StageUnion.mem_ring A).mp x.property
      filter_upwards [cofinal.eventually (eventually_ge_atTop n)] with i hi
      exact fun h => hx (DFunLike.congr_fun h (⟨(x : E),A.monotone hi hn⟩ : B i))
    filter_upwards [distinct,eventually_protected A ord points K e y old data f,
      eventually_protected A ord points K e y old data g] with i hdiff hf hg
    obtain ⟨a,ha⟩ := hf
    obtain ⟨c,hc⟩ := hg
    refine ⟨fun j hj => ?_,(data i).compare f g ha hc hdiff⟩
    let z : B i := ⟨(y j : E),prior j i hj⟩
    exact ⟨(data i).coordinates a _ ha z,(data i).coordinates c _ hc z⟩
  · exact fun h => (subsingleton_ratio_zeros e y h step (fun i => (data i).endpoint_ne_zero h)).finite

include data in
/-- A strict chain in any unital subring forces elementwise Frobenius
return on the interleaved union. All residue comparisons and all poles
are finite-stage data of this tower. -/
theorem frobenius_return [CharP D p] (cofinal : Tendsto ord atTop atTop)
    (before : ∀ i, incl i (old i) = e i) (prior : ∀ j i, j < i → (y j : E) ∈ A (ord i))
    (integral : ∀ j, Algebra.IsIntegral k[X] (A j)) (pole : ∀ j, PoleData k (A j))
    (L : NonnegativeAdditiveLength D)
    (constant : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral k x)
    (yn : ∀ i, y i ≠ 0) (positive : ∀ i, 0 < L.degree (y i))
    (smallDivisors : ∀ x : D, x ≠ 0 → 0 < L.degree x → HasSmallBlockDivisors L k y x)
    (S : Subring D) (bad : ¬ WfDvdMonoid S) (x : D) : ∃ n : ℕ, x^(p^n) ∈ S := by
  apply elementwise_return_of_ordered_blocks p L y constant positive smallDivisors _ _ S bad x
  · intro R b _
    exact ⟨1,integral_first_block A integral pole y b (fun i _ =>
      ⟨yn i,fun hu => (positive i).ne' (L.map_unit _ hu)⟩)⟩
  · exact fun b ordered => ordered_blocks_separate A ord points K e y old data cofinal before prior b ordered

/-- Express return in the common overfield, as needed for the marked
normalizations of the raw orders. -/
theorem return_in_ambient_subring {F : Type*} [CommRing F] [IsDomain F] (q : ℕ)
    (raw S : Subring F) (leB : S ≤ raw) (bad : ¬ WfDvdMonoid S)
    (recur : ∀ T : Subring raw, ¬ WfDvdMonoid T → ∀ x : raw, ∃ n : ℕ, x^(q^n) ∈ T)
    (x : F) (hx : x ∈ raw) : ∃ n : ℕ, x^(q^n) ∈ S := by
  let T := S.comap raw.subtype
  have image : T.map raw.subtype = S := Subring.map_comap_eq_self (by
    rwa [Subring.range_subtype])
  have hT : ¬ WfDvdMonoid T := fun well => bad (image ▸
    (Factorization.subring_map_wfDvdMonoid_iff T raw.subtype Subtype.val_injective).mpr well)
  exact recur T hT ⟨x,hx⟩

end HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn

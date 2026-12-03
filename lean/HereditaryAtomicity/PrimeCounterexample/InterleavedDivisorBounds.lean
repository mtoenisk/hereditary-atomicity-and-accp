import HereditaryAtomicity.PrimeCounterexample.NonnormalStageContraction
import HereditaryAtomicity.PrimeCounterexample.NonnormalOrdinaryDivisor
import HereditaryAtomicity.PrimeCounterexample.CutoffBlocks

/-! # Uniform divisor exponents through interleaved singular orders -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn

open CharTwoCounterexample SmallDivisorDescent StageUnion IsDedekindDomain
open scoped WithZero Polynomial

/-- The dividend and the ratio are tested in the same finite order. The
ramification multiplier may depend on the step. The two reference orders
are fixed at the initial prime. -/
def SwitchedOrders {C : Type*} [CommRing C] (y f : C) (seed ord : ℕ) : Prop :=
  ∃ (v : Valuation C ℤᵐ⁰) (r : ℕ), 0 < r ∧ (∀ c, v c ≤ 1) ∧
    v y = WithZero.exp (-(r*seed : ℕ) : ℤ) ∧ v f = WithZero.exp (-(r*ord : ℕ) : ℤ)

theorem SwitchedOrders.exp_order_pow (a r : ℕ) :
    WithZero.exp (-(a : ℤ)) ^ r = WithZero.exp (-(r*a : ℕ) : ℤ) := by
  rw [← WithZero.exp_nsmul,Int.nsmul_eq_mul]
  push_cast
  rw [mul_neg]

/-- The common ramification multiplier cancels, leaving one exponent
bound for all later ordinary steps. -/
theorem SwitchedOrders.exponent_le {C : Type*} [CommRing C] {y f : C} {seed ord a : ℕ}
    (h : SwitchedOrders y f seed ord) (hs : 0 < seed) (hd : y^a ∣ f) : a ≤ ord / seed := by
  obtain ⟨v,r,hr,hreg,hy,hf⟩ := h
  obtain ⟨c,hc⟩ := hd
  have hle : v f ≤ (v y)^a := by
    rw [hc,map_mul,map_pow]
    exact mul_le_of_le_one_right zero_le (hreg c)
  rw [hf,hy,SwitchedOrders.exp_order_pow,WithZero.exp_le_exp,neg_le_neg_iff] at hle
  have bound : a * (r*seed) ≤ r*ord := by exact_mod_cast hle
  rw [Nat.mul_left_comm] at bound
  exact (Nat.le_div_iff_mul_le hs).mpr (Nat.le_of_mul_le_mul_left bound hr)

open Polynomial OrdinaryPresentation in
/-- The ordinary norm calculation supplies the scalar divisor before
any exponent bound is imposed. The retraction works in the raw order. -/
theorem ordinary_scalar_factor {A : Type*} [CommRing A] [IsDomain A] (e w : A) (F : A[X])
    {m n a R : ℕ} (he : e ≠ 0) (hm : 0 < m) (hF : F.natDegree < n)
    {f : A} {g y : Ring e w F m n} (q : A[X]) (hg : g ∣ algebraMap A _ f)
    (expansion : g = y^a * aeval y q)
    {content constantSize residualSize dividendSize endpointSize : ℝ}
    (room : 2*m*R ≤ m+n) (growth : 2*dividendSize < m*endpointSize)
    (hc : content ≤ residualSize) (hk : constantSize ≤ residualSize)
    (norm : (m+n : ℕ)*(residualSize-content) ≤
      q.natDegree*dividendSize+(m : ℝ)*R*(constantSize-content))
    (leading : (q.natDegree : ℝ)*(m*endpointSize) ≤ (m+n : ℕ)*(residualSize-content)) :
    q.coeff 0 ∣ f ∧ g = algebraMap A _ (q.coeff 0) * y^a := by
  have degree := top_degree_eq_zero_of_ordinary_norm_bounds room growth hc hk norm leading
  have ev : aeval y q = algebraMap A _ (q.coeff 0) :=
    (congrArg (aeval y) (eq_C_of_natDegree_eq_zero degree)).trans (aeval_C ..)
  rw [ev] at expansion
  obtain ⟨c,hc⟩ := exists_ordinary_constant_projection e w F he hm hF
  rw [expansion] at hg
  exact ⟨dvd_of_linear_retraction c hc (dvd_of_mul_left_dvd hg),expansion.trans (mul_comm ..)⟩

/-- The two integers can be taken to be the actual multiplicities at
the fixed prime. A seed vanishing there has strictly positive order. -/
theorem fixed_orders {A : Type*} [CommRing A] [IsDedekindDomain A]
    (P : HeightOneSpectrum A) {z f : A} (hz : z ≠ 0) (hp : z ∈ P.asIdeal) (hf : f ≠ 0) :
    ∃ seed ord : ℕ, 0 < seed ∧ P.intValuation z = WithZero.exp (-(seed : ℤ)) ∧
      P.intValuation f = WithZero.exp (-(ord : ℤ)) := by
  refine ⟨_,_,?_,P.intValuation_eq_exp_neg_multiplicity hz,P.intValuation_eq_exp_neg_multiplicity hf⟩
  have h := (P.intValuation_lt_one_iff_mem z).mpr hp
  rw [P.intValuation_eq_exp_neg_multiplicity hz, WithZero.exp_lt_one_iff] at h
  omega

variable {R E k : Type*} [CommRing R] [Field E] [Algebra R E] [Field k]
    (A : ℕ →o Subalgebra R E) [Algebra k (ring A)]

/-- Finite descent on the actual raw sequence. An ordinary step supplies
the old scalar and an a priori unrestricted power. A singular pure or
cover step supplies a size gap and contraction in the old fraction field.
The switched orders give one bound independent of all later ramification. -/
theorem small_blocks_of_switched_orders
    (L : NonnegativeAdditiveLength (ring A)) (size : E → ℝ)
    (hsize : ∀ x : ring A, L.degree x = size x)
    (ordinary : ℕ → Prop) (u : ∀ i, A (i+1)) (index : ℕ → ℕ)
    (hinj : Set.InjOn index {i | ordinary i}) (t : ℕ → ring A)
    (ht : ∀ i, ordinary i → t (index i) = inclusion A (i+1) (u i))
    (c : ℕ) (f : A c) (hf : f ≠ 0) (seed ord : ℕ) (hs : 0 < seed)
    (orders : ∀ j (hj : c ≤ j), ordinary j →
      SwitchedOrders (u j) (Subalgebra.inclusion (A.monotone (hj.trans (Nat.le_succ j))) f) seed ord)
    (scalar : ∀ j (hj : c ≤ j), ordinary j → ∀ g : A (j+1),
      g ∣ Subalgebra.inclusion (A.monotone (hj.trans (Nat.le_succ j))) f → size g < 1 →
      ∃ (b : A j) (a : ℕ), b ∣ Subalgebra.inclusion (A.monotone hj) f ∧
        (g : E) = b * (u j : E)^a)
    (gap : ∀ j ≥ c, ¬ ordinary j → ∀ g : A (j+1), (g : E) ∉ A j → 1 ≤ size g)
    (contract : ∀ j ≥ c, ¬ ordinary j → ∀ w : E,
      w ∈ Subfield.closure (A j : Set E) → w ∈ A (j+1) → w ∈ A j)
    {δ : ℝ} (hδ : 0 < δ)
    (lattice : ∀ b : A c, b ≠ 0 → ∃ n : ℤ, L.degree (inclusion A c b) = δ*n)
    (constants : ∀ b : A c, b ≠ 0 → L.degree (inclusion A c b) = 0 →
      ∃ α : k, inclusion A c b = algebraMap k (ring A) α) :
    HasSmallBlockDivisors L k t (inclusion A c f) := by
  have mono (j : ℕ) (x w : A j) (hw : w ≠ 0) (hd : x ∣ w) : size x ≤ size w := by
    obtain ⟨y,rfl⟩ := hd
    let φ := inclusion A j
    have inj : Function.Injective φ := Subalgebra.inclusion_injective _
    have hx := (map_ne_zero_iff φ inj).mpr (left_ne_zero_of_mul hw)
    have hy := (map_ne_zero_iff φ inj).mpr (right_ne_zero_of_mul hw)
    have le : L.degree (φ x) ≤ L.degree (φ (x*y)) := by
      rw [map_mul,L.map_mul _ _ hx hy]
      exact le_add_of_nonneg_right (L.nonneg _ hy)
    rw [hsize,hsize] at le
    exact le
  apply DivisorCutoff.hasSmallBlockDivisors_of_cutoff L size hsize ordinary u index hinj t ht
    c (ord/seed) f hf _ hδ lattice constants
  constructor
  · exact fun i => mono (c+i)
  · intro i ho g hg hsmall
    let j := c+i
    have hj : c ≤ j := Nat.le_add_right c i
    obtain ⟨b,a,hb,heq⟩ := scalar j hj ho g hg hsmall
    have div : (u j)^a ∣ g := ⟨Subalgebra.inclusion (A.monotone (Nat.le_succ j)) b,
      Subtype.ext (heq.trans (mul_comm ..))⟩
    exact ⟨b,a,hb,(orders j hj ho).exponent_le hs (div.trans hg),heq⟩
  · intro i ho g hg
    by_contra h
    exact hg.not_ge (gap (c+i) (Nat.le_add_right c i) ho g h)
  · intro i ho b hb
    let j := c+i
    have hj : c ≤ j := Nat.le_add_right c i
    let f' := Subalgebra.inclusion (A.monotone hj) f
    obtain ⟨w,hw⟩ := hb
    have eq : (f' : E) = (b : E)*(w : E) := congrArg Subtype.val hw
    have nz : (b : E) ≠ 0 := by
      intro h
      exact hf (Subtype.ext (show (f' : E) = 0 by simpa only [h,zero_mul] using eq))
    have quot : (w : E) = (f' : E)/(b : E) := (eq_div_iff nz).mpr (by rw [mul_comm,← eq])
    have member := contract j hj ho w (quot ▸ (Subfield.closure (A j : Set E)).div_mem
      (Subfield.subset_closure f'.property) (Subfield.subset_closure b.property)) w.property
    exact ⟨⟨w,member⟩,Subtype.ext eq⟩

end HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn

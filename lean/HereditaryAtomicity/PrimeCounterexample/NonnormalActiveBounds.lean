import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverOrders
import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverModel
import HereditaryAtomicity.CharTwoCounterexample.EndpointFibres
import Mathlib.FieldTheory.Perfect

/-! # Finite-stage active branches in a tower with perfect fraction field

Integer-valued valuations are taken on finite stages. Each potential
cofactor already lies on such a stage, and the branch can be prolonged
past that stage before testing divisibility.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open scoped WithZero

/-- A perfect fraction field in positive characteristic has no nontrivial
integer-valued valuation. -/
theorem valuation_eq_one_on_perfect_field {K : Type*} [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectRing K p] (v : Valuation K ℤᵐ⁰)
    (x : K) (hx : x ≠ 0) : v x = 1 := by
  let n := (v x).log.natAbs
  obtain ⟨y,hy⟩ := (iterateFrobeniusEquiv K p n).surjective x
  change y^(p^n)=x at hy
  have hr : (p^n) ∣ n := by
    refine ⟨(v y).log.natAbs,?_⟩
    change (v x).log.natAbs = _
    rw [← hy,map_pow,WithZero.log_pow,Int.nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
  have hn : n=0 := by
    by_contra h
    exact (n.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n)).not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hr)
  have hl : (v x).log=0 := Int.natAbs_eq_zero.mp hn
  rw [← WithZero.exp_log (v.ne_zero_iff.mpr hx),hl,WithZero.exp_zero]

variable {D : Type*} [CommRing D] [IsDomain D]

/-- Both active sheets of the actual cover survive in the normalized
curve, over the prescribed old point. On the sheet where one coordinate
is a unit, the other has exactly the value of their product. -/
theorem exists_normalized_cover_sheet_values {A C k : Type*} [CommRing A] [CommRing C]
    [IsDedekindDomain C] [Algebra A C] [Algebra.IsIntegral A C] [Field k] [IsAlgClosed k]
    (σ : A →+* k) (a H : A) (x y : C) {m n : ℕ} (hm : 0<m) (hn : 0<n)
    (ha : σ a = 0) (ha' : algebraMap A C a ≠ 0) (hH : σ H = 1)
    (e : OrdinaryPresentation.Ring a H 0 m n ≃ₐ[A] Algebra.adjoin A ({x,y} : Set C))
    (hx : (e (OrdinaryPresentation.endpoint a H 0 m n) : C) = x)
    (hy : (e (OrdinaryPresentation.ratio a H 0 m n) : C) = y) :
    ∃ P Q : IsDedekindDomain.HeightOneSpectrum C,
      P.asIdeal.under A = RingHom.ker σ ∧ Q.asIdeal.under A = RingHom.ker σ ∧
      P.intValuation x = 1 ∧ P.intValuation y = P.intValuation (algebraMap A C a) ∧
      Q.intValuation y = 1 ∧ Q.intValuation x = Q.intValuation (algebraMap A C a) ∧
      P.intValuation y < 1 ∧ Q.intValuation x < 1 := by
  let S := Algebra.adjoin A ({x,y} : Set C)
  let ex : S := ⟨x,Algebra.subset_adjoin (Set.mem_insert ..)⟩
  let ey : S := ⟨y,Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩
  obtain ⟨f,g,hf,hg,hfx,hfy,hgx,hgy⟩ := raw_zero_fibre_sheets σ a H x y hm hn ha hH e hx hy
  have hInt : S.val.toRingHom.IsIntegral := algebraMap_isIntegral_iff.mpr
    (Algebra.IsIntegral.tower_top (R := A))
  obtain ⟨φ,hφ⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral
    S.val.toRingHom Subtype.val_injective hInt f
  obtain ⟨ψ,hψ⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral
    S.val.toRingHom Subtype.val_injective hInt g
  have liftOld (τ : C →+* k) (u : S →+* k) (hτ : τ.comp S.val.toRingHom=u)
      (hu : u.comp (algebraMap A S)=σ) : τ.comp (algebraMap A C)=σ := by
    ext t
    exact (DFunLike.congr_fun hτ (algebraMap A S t)).trans (DFunLike.congr_fun hu t)
  have hφA := liftOld φ f hφ hf
  have hψA := liftOld ψ g hψ hg
  let primePlace (τ : C →+* k) (hτ : τ.comp (algebraMap A C)=σ) :
      IsDedekindDomain.HeightOneSpectrum C := ⟨RingHom.ker τ,RingHom.ker_isPrime τ,fun he =>
    ha' (show algebraMap A C a ∈ (⊥ : Ideal C) from he ▸ (show algebraMap A C a ∈ RingHom.ker τ from
      (DFunLike.congr_fun hτ a).trans ha))⟩
  let P := primePlace φ hφA
  let Q := primePlace ψ hψA
  have hxy : x*y=algebraMap A C a := by
    let F := S.val.comp e.toAlgHom
    have h₁ : F (OrdinaryPresentation.endpoint a H 0 m n) = x := hx
    have h₂ : F (OrdinaryPresentation.ratio a H 0 m n) = y := hy
    rw [← h₁,← h₂,← map_mul,OrdinaryPresentation.mul_coordinates,F.commutes]
  have hpx : P.intValuation x=1 := P.intValuation_eq_one_iff_mem_primeCompl x |>.mpr
    (fun h => one_ne_zero (((DFunLike.congr_fun hφ ex).trans hfx).symm.trans h))
  have hqy : Q.intValuation y=1 := Q.intValuation_eq_one_iff_mem_primeCompl y |>.mpr
    (fun h => one_ne_zero (((DFunLike.congr_fun hψ ey).trans hgy).symm.trans h))
  refine ⟨P,Q,?_,?_,hpx,?_,hqy,?_,?_,?_⟩
  · exact congrArg RingHom.ker hφA
  · exact congrArg RingHom.ker hψA
  · rw [← hxy,map_mul,hpx,one_mul]
  · rw [← hxy,map_mul,hqy,mul_one]
  · exact (P.intValuation_lt_one_iff_mem y).mpr ((DFunLike.congr_fun hφ ey).trans hfy)
  · exact (Q.intValuation_lt_one_iff_mem x).mpr ((DFunLike.congr_fun hψ ex).trans hgx)

omit [IsDomain D] in
/-- For a divisibility test choose a prolongation past the stage of the
hypothetical cofactor. The valuation is defined only on that finite order. -/
theorem not_dvd_of_cofinal_stage_valuations (A : ℕ →o Subring D)
    (hcover : ∀ d : D, ∃ m, d ∈ A m) (t w : D)
    (hplaces : ∀ m, ∃ n ≥ m, ∃ ht : t ∈ A n, ∃ hw : w ∈ A n, ∃ v : Valuation (A n) ℤᵐ⁰,
      (∀ a, v a ≤ 1) ∧ v ⟨t,ht⟩ < v ⟨w,hw⟩) : ¬ t ∣ w := by
  rintro ⟨a,ha⟩
  obtain ⟨m,hm⟩ := hcover a
  obtain ⟨n,hmn,ht,hw,v,hreg,hlt⟩ := hplaces m
  let c : A n := ⟨a,A.monotone hmn hm⟩
  have he : (⟨w,hw⟩ : A n) = ⟨t,ht⟩*c := Subtype.ext ha
  rw [he,map_mul] at hlt
  exact hlt.not_ge (mul_le_of_le_one_right zero_le (hreg c))

/-- The active branch can vary at every late ratio and at every finite
stage. Algebraic constants in the small-block representation can lie
anywhere in the tower's constant field. -/
theorem bounded_of_late_ratio_cofinal_stage_valuations {k : Type*} [Field k] [Algebra k D]
    (p : ℕ) [Fact p.Prime] [CharP D p] [Algebra (ZMod p) D]
    (A : ℕ →o Subring D) (hcover : ∀ d : D, ∃ m, d ∈ A m)
    (L : NonnegativeAdditiveLength D) (t : ℕ → D) (ht : ∀ i, 0 < L.degree (t i))
    (hconst : ∀ a : D, a ≠ 0 → L.degree a = 0 → IsIntegral (ZMod p) a)
    {w : D} (hw : w ≠ 0) (hsmall : HasSmallBlockDivisors L k t w)
    (hlifts : ∃ j, ∀ i ≥ j, ∀ m, ∃ n ≥ m, ∃ hi : t i ∈ A n, ∃ hw' : w ∈ A n,
      ∃ v : Valuation (A n) ℤᵐ⁰, (∀ a, v a ≤ 1) ∧ v ⟨t i,hi⟩ < v ⟨w,hw'⟩)
    (S : Subring D) (hmem : w ∈ S) : Factorization.HasBoundedFactorizations (⟨w,hmem⟩ : S) := by
  obtain ⟨j,hj⟩ := hlifts
  exact (hasDivisorFloor_of_smallBlocks_of_eventually_not_dvd L t ht hw hsmall
    ⟨j,fun i hi => not_dvd_of_cofinal_stage_valuations A hcover _ _ (hj i hi)⟩).hasBoundedFactorizations
    hw hconst S hmem

/-- At the sheet on which the common divisor has the order of the old
endpoint power, its residual has exactly the difference of the two old
orders, multiplied by the ramification index on this finite stage. -/
theorem valuation_residual_of_scaled_orders {C : Type*} [CommRing C]
    (v : Valuation C ℤᵐ⁰) {f B c : C} (hfc : f = B*c) (e k seed ord : ℕ)
    (hle : k*seed ≤ ord)
    (hf : v f = WithZero.exp (-(e*ord : ℕ) : ℤ))
    (hB : v B = WithZero.exp (-(e*(k*seed) : ℕ) : ℤ)) :
    v c = WithZero.exp (-(e*(ord-k*seed) : ℕ) : ℤ) := by
  apply mul_left_cancel₀ (a := v B) (by simp [hB])
  rw [← map_mul,← hfc,hf,hB,← WithZero.exp_add]
  congr 1
  push_cast [Nat.cast_sub hle]
  ring

/-- A strictly smaller order at one active point bounds factorizations
through all finite prolongations. Only the ratio and the tested element
need prescribed values on each lift. -/
theorem bounded_of_cofinal_stage_order_scaling {k : Type*} [Field k] [Algebra k D]
    (p : ℕ) [Fact p.Prime] [CharP D p] [Algebra (ZMod p) D]
    (A : ℕ →o Subring D) (hcover : ∀ d : D, ∃ m, d ∈ A m)
    (L : NonnegativeAdditiveLength D) (t : ℕ → D) (ht : ∀ i, 0 < L.degree (t i))
    (hconst : ∀ a : D, a ≠ 0 → L.degree a = 0 → IsIntegral (ZMod p) a)
    {w : D} (hw : w ≠ 0) (hsmall : HasSmallBlockDivisors L k t w)
    (seed ord : ℕ) (hord : ord < seed)
    (hlifts : ∃ j, ∀ i ≥ j, ∀ m, ∃ n ≥ m, ∃ hi : t i ∈ A n, ∃ hw' : w ∈ A n,
      ∃ v : Valuation (A n) ℤᵐ⁰, ∃ e : ℕ, 0<e ∧ (∀ a, v a ≤ 1) ∧
        v ⟨t i,hi⟩ = WithZero.exp (-(e*seed : ℕ) : ℤ) ∧
        v ⟨w,hw'⟩ = WithZero.exp (-(e*ord : ℕ) : ℤ))
    (S : Subring D) (hmem : w ∈ S) : Factorization.HasBoundedFactorizations (⟨w,hmem⟩ : S) := by
  apply bounded_of_late_ratio_cofinal_stage_valuations p A hcover L t ht hconst hw hsmall _ S hmem
  obtain ⟨j,hj⟩ := hlifts
  refine ⟨j,fun i hi m => ?_⟩
  obtain ⟨n,hmn,hy,hw',v,e,he,hreg,hvt,hvw⟩ := hj i hi m
  refine ⟨n,hmn,hy,hw',v,hreg,?_⟩
  rw [hvt,hvw,WithZero.exp_lt_exp,neg_lt_neg_iff]
  exact_mod_cast Nat.mul_lt_mul_of_pos_left hord he

omit [IsDomain D] in
/-- Divisibility by a terminal factor gives the required endpoint-order
inequality using finite-stage prolongations only. The cofactor determines
how far into the tower to test the two specified orders. -/
theorem terminal_order_le_of_cofinal_places (A : ℕ →o Subring D)
    (hcover : ∀ d : D, ∃ m, d ∈ A m) (t f : D) (l seed ord : ℕ) (hdiv : t^l ∣ f)
    (hplaces : ∀ m, ∃ n ≥ m, ∃ ht : t ∈ A n, ∃ hf : f ∈ A n,
      ∃ v : Valuation (A n) ℤᵐ⁰, ∃ e : ℕ, 0<e ∧ (∀ a, v a ≤ 1) ∧
        v ⟨t,ht⟩ = WithZero.exp (-(e*seed : ℕ) : ℤ) ∧
        v ⟨f,hf⟩ = WithZero.exp (-(e*ord : ℕ) : ℤ)) :
    ∃ e : ℕ, 0<e ∧ l*(e*seed) ≤ e*ord := by
  obtain ⟨a,ha⟩ := hdiv
  obtain ⟨m,hm⟩ := hcover a
  obtain ⟨n,hmn,ht,hf,v,e,he,hreg,hvt,hvf⟩ := hplaces m
  let c : A n := ⟨a,A.monotone hmn hm⟩
  have hprod : (⟨f,hf⟩ : A n) = (⟨t,ht⟩ : A n)^l*c := Subtype.ext ha
  have hle : v (⟨f,hf⟩ : A n) ≤ (v (⟨t,ht⟩ : A n))^l := by
    rw [hprod,map_mul,map_pow]
    exact mul_le_of_le_one_right zero_le (hreg c)
  rw [hvf,hvt,← WithZero.exp_nsmul,WithZero.exp_le_exp,Int.nsmul_eq_mul,mul_neg,neg_le_neg_iff] at hle
  exact ⟨e,he,by exact_mod_cast hle⟩

omit [IsDomain D] in
/-- Apply the finite-stage order bound to the actual terminal power in
one of the extracted scalar multiples of blocks. This supplies the
valuation input of the scheduling theorem for the minimizing entry. -/
theorem terminal_order_le_of_dividing_block {k : Type*} [Field k] [Algebra k D]
    (A : ℕ →o Subring D) (hcover : ∀ d : D, ∃ m, d ∈ A m)
    (y : ℕ → D) {R : ℕ} (b : BoundedRatioBlock k R) (f : D) (hdiv : b.value y ∣ f)
    (seed ord : ℕ) (j : ℕ) (hj : j ∈ b.support)
    (hplaces : ∀ m, ∃ n ≥ m, ∃ ht : y j ∈ A n, ∃ hf : f ∈ A n,
      ∃ v : Valuation (A n) ℤᵐ⁰, ∃ e : ℕ, 0<e ∧ (∀ a, v a ≤ 1) ∧
        v ⟨y j,ht⟩ = WithZero.exp (-(e*seed : ℕ) : ℤ) ∧
        v ⟨f,hf⟩ = WithZero.exp (-(e*ord : ℕ) : ℤ)) :
    ∃ e : ℕ, 0<e ∧ b.exponent j*(e*seed) ≤ e*ord := by
  apply terminal_order_le_of_cofinal_places A hcover _ _ _ _ _ _ hplaces
  apply Dvd.dvd.trans _ hdiv
  exact (Finset.dvd_prod_of_mem (fun i => y i^b.exponent i) hj).mul_left _

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

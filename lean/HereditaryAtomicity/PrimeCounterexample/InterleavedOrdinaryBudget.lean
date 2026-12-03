import HereditaryAtomicity.PrimeCounterexample.CurveOrderBounds
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryChoice
import HereditaryAtomicity.PrimeCounterexample.DivisorCutoff

/-! # Choosing the ordinary cutoff on the post-pure normalization -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open CharTwoCounterexample SmallDivisorDescent IsDedekindDomain CurveSchedule DivisorCutoff
open scoped WithZero

variable {A B K : Type*} [CommRing A] [CommRing B] [IsDedekindDomain B] [Field K]
    [Algebra A K] (φ : A →+* B) (T : Finset A)

private def postPureOrder (b : B) : ℕ := by
  classical
  exact if hb : b=0 then 0 else Classical.choose (exists_zero_order_bound b hb)

/-- Compute the common order bound only after arriving at the present
normalization. Earlier inseparable ramification may have increased it. -/
def postPureOrderBound : ℕ := T.sup (fun a => postPureOrder (φ a))

theorem ord_le_postPureOrderBound (a : A) (ha : a ∈ T) (hne : φ a≠0)
    (P : HeightOneSpectrum B) (hP : φ a ∈ P.asIdeal) :
    ord P (φ a) ≤ postPureOrderBound φ T := by
  have hb := Classical.choose_spec (exists_zero_order_bound (φ a) hne) P hP
  have hs := Finset.le_sup (s := T) (f := fun b => postPureOrder (φ b)) ha
  change ord P (φ a) ≤ (T.sup (fun b => postPureOrder (φ b)) : ℕ)
  calc
    _ ≤ (postPureOrder (φ a) : ℤ) := by simpa only [postPureOrder,dite_eq_right hne] using hb
    _ ≤ _ := by exact_mod_cast hs

variable (first : ℕ) (v : Valuation K ℤᵐ⁰)

/-- One cutoff controls both normalized affine multiplicities and
the pole orders of every registered dividend at this ordinary choice. -/
def postPureRoundCut : ℕ :=
  max (ordinaryDivisorCutoff first (postPureOrderBound φ T) 0)
    (T.sup fun a => ordinaryDivisorCutoff first (postPureOrderBound φ T)
      ((v (algebraMap A K a)).log : ℝ)) + 1

theorem postPureRoundCut_spec {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {e : A} (positive : 0 < (v (algebraMap A K e)).log) {I : ι ↪ Ideal A}
    {twists : Finset (AlgebraicClosure (ZMod p))ˣ} {j : ℕ}
    {Kq : Type*} [Field Kq] [Algebra A Kq] {vq : Valuation Kq ℤᵐ⁰}
    (Q : CurveEquation p e vq I twists j) (cut : postPureRoundCut φ T first v ≤ j) :
    first < j ∧ postPureOrderBound φ T ≤ Q.n ∧ 2*Q.m*postPureOrderBound φ T ≤ Q.m+Q.n ∧
      ∀ a ∈ T, (2:ℝ)*(v (algebraMap A K a)).log < Q.m * ((v (algebraMap A K e)).log : ℝ) := by
  let R := postPureOrderBound φ T
  have he : (1:ℝ) ≤ (v (algebraMap A K e)).log := by exact_mod_cast (show (1 : ℤ) ≤ (v (algebraMap A K e)).log by omega)
  have hf : ordinaryDivisorCutoff first R 0 < j :=
    lt_of_le_of_lt (le_max_left ..) (Nat.lt_of_succ_le cut)
  obtain ⟨start,room,_⟩ := ordinaryDivisorCutoff_spec hf Q.late Q.loss he
  have hR : R<j := lt_of_le_of_lt ((le_max_left ..).trans (le_max_right first _)) hf
  have two : 2 ≤ 2^(j+3) := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤j+3) : 2^1 ≤ 2^(j+3))
  have dbl : 2*Q.m < Q.m+Q.n := lt_of_le_of_lt (Nat.mul_le_mul_right Q.m two) Q.loss
  refine ⟨start,by change R ≤ Q.n; have := Q.late; omega,room,?_⟩
  intro a ha
  have hb : ordinaryDivisorCutoff first R ((v (algebraMap A K a)).log : ℝ) < j :=
    lt_of_le_of_lt ((Finset.le_sup (s := T) (f := fun b =>
      ordinaryDivisorCutoff first R ((v (algebraMap A K b)).log : ℝ)) ha).trans (le_max_right ..))
        (Nat.lt_of_succ_le cut)
  exact (ordinaryDivisorCutoff_spec hb Q.late Q.loss he).2.2

/-- Restricting the new valuation multiplies both pole orders by the
same positive ramification index, so the old strict inequality has the
exact orientation needed in normalized ordinary descent. -/
theorem ordinary_growth_on_successor {E : Type*} [Field E] (w : Valuation E ℤᵐ⁰)
    {f e : K} {f' e' : E} {m r : ℕ} (hr : 0<r)
    (hf : w f'=(v f)^r) (he : w e'=(v e)^r)
    (growth : (2:ℝ)*(v f).log < m*((v e).log : ℝ)) :
    (2:ℝ)*(w f').log < m*((w e').log : ℝ) := by
  rw [hf,he,WithZero.log_pow,WithZero.log_pow]
  simp only [Int.nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
  nlinarith only [mul_lt_mul_of_pos_left growth (by exact_mod_cast hr : (0:ℝ)<r)]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

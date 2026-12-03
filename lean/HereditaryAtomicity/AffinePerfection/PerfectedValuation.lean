import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.GroupWithZero.WithZero
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The normalized rational valuation on a purely inseparable extension

Evaluate the ordinary integer order after any Frobenius power has returned
to the ground field and divide by that power. Independent choices give the
same rational order, and the ultrametric inequality descends at a common
level for two elements. Zero retains its infinite order.
-/

noncomputable section
namespace HereditaryAtomicity.AffinePerfection

private def scaleOrd (p e : ℕ) : WithTop ℤ → WithTop ℚ :=
  WithTop.map (fun n : ℤ => (n : ℚ) / (p : ℚ) ^ e)

private theorem scaleOrd_add (p e : ℕ) (a b : WithTop ℤ) :
    scaleOrd p e (a + b) = scaleOrd p e a + scaleOrd p e b := by
  cases a <;> cases b <;> simp [scaleOrd, ← WithTop.coe_add, add_div]

private theorem scaleOrd_mono {p : ℕ} (hp : 0 < p) (e : ℕ) : Monotone (scaleOrd p e) := by
  apply Monotone.withTop_map
  intro a b h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem scaleOrd_eq_of_nsmul {p : ℕ} (hp : 0 < p) {m n : ℕ} {a b : WithTop ℤ}
    (h : p ^ n • a = p ^ m • b) : scaleOrd p m a = scaleOrd p n b := by
  have htop (d : ℕ) (hd : 0 < d) : d • (⊤ : WithTop ℤ) = ⊤ := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [succ_nsmul, add_top]
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe b =>
      rw [htop (p ^ n) (pow_pos hp n), ← WithTop.coe_nsmul] at h
      exact (WithTop.coe_ne_top h.symm).elim
  | coe a =>
    cases b with
    | top =>
      rw [htop (p ^ m) (pow_pos hp m), ← WithTop.coe_nsmul] at h
      exact (WithTop.coe_ne_top h).elim
    | coe b =>
      rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, WithTop.coe_inj] at h
      apply congrArg (fun x : ℚ => (x : WithTop ℚ))
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr
      simp only [nsmul_eq_mul, Nat.cast_pow] at h
      exact_mod_cast (by simpa only [mul_comm] using h : a * (p : ℤ) ^ n = b * (p : ℤ) ^ m)

section Extension

variable (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [Field L]
    [Algebra F L] [CharP F p] [IsPurelyInseparable F L]
    (v : AddValuation F (WithTop ℤ))

private theorem basic_rep (x : L) : ∃ n : ℕ, ∃ y : F, algebraMap F L y = x ^ p ^ n :=
  IsPurelyInseparable.pow_mem F p x

private theorem common_reps (x y : L) : ∃ n : ℕ, ∃ a b : F,
    algebraMap F L a = x ^ p ^ n ∧ algebraMap F L b = y ^ p ^ n := by
  obtain ⟨i,a,ha⟩ := basic_rep p F L x
  obtain ⟨j,b,hb⟩ := basic_rep p F L y
  refine ⟨i+j, a ^ p ^ j, b ^ p ^ i, ?_, ?_⟩
  · rw [map_pow, ha, ← pow_mul, pow_add]
  · rw [map_pow, hb, ← pow_mul, pow_add, Nat.mul_comm]

private def rootOrd (x : L) : WithTop ℚ :=
  scaleOrd p (basic_rep p F L x).choose (v ((basic_rep p F L x).choose_spec.choose))

private theorem rootOrd_of_pow (x : L) {n : ℕ} {b : F} (hb : algebraMap F L b = x ^ p ^ n) :
    rootOrd p F L v x = scaleOrd p n (v b) := by
  let m := (basic_rep p F L x).choose
  let a := (basic_rep p F L x).choose_spec.choose
  have ha : algebraMap F L a = x ^ p ^ m := (basic_rep p F L x).choose_spec.choose_spec
  have hab : a ^ p ^ n = b ^ p ^ m := (algebraMap F L).injective (by
    rw [map_pow, map_pow, ha, hb, ← pow_mul, ← pow_mul, Nat.mul_comm])
  apply scaleOrd_eq_of_nsmul (Fact.out : p.Prime).pos
  simpa only [← v.map_pow] using congrArg _ hab

/-- The normalized rational additive valuation extending an ordinary integer
valuation through an arbitrary purely inseparable field extension. -/
def perfectedAddValuation : AddValuation L (WithTop ℚ) := by
  let : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  apply AddValuation.of (rootOrd p F L v)
  · rw [rootOrd_of_pow p F L v 0 (b := 0) (n := 0) (by simp), v.map_zero]
    rfl
  · rw [rootOrd_of_pow p F L v 1 (b := 1) (n := 0) (by simp), v.map_one]
    simp [scaleOrd]
  · intro x y
    obtain ⟨n,a,b,ha,hb⟩ := common_reps p F L x y
    rw [rootOrd_of_pow p F L v x ha, rootOrd_of_pow p F L v y hb,
      rootOrd_of_pow p F L v (x + y) (b := a+b) (n := n) (by rw [map_add, ha, hb, add_pow_char_pow])]
    have hm := scaleOrd_mono (Fact.out : p.Prime).pos n
    rw [← hm.map_min]
    exact hm (v.map_add a b)
  · intro x y
    obtain ⟨n,a,b,ha,hb⟩ := common_reps p F L x y
    rw [rootOrd_of_pow p F L v x ha, rootOrd_of_pow p F L v y hb,
      rootOrd_of_pow p F L v (x*y) (b := a*b) (n := n) (by rw [map_mul, ha, hb, mul_pow]),
      v.map_mul, scaleOrd_add]

/-- The rational valuation can be read at any specified ordinary level. -/
theorem perfectedAddValuation_of_pow {x : L} {a : F} {n : ℕ} (h : algebraMap F L a = x ^ p ^ n)
    {z : ℤ} (hz : v a = z) :
    perfectedAddValuation p F L v x = ((z : ℚ) / (p : ℚ) ^ n : ℚ) := by
  change rootOrd p F L v x = _
  rw [rootOrd_of_pow p F L v x h, hz]
  rfl

/-- Normalization on the embedded ordinary field. -/
theorem perfectedAddValuation_algebraMap (a : F) (z : ℤ) (h : v a = z) :
    perfectedAddValuation p F L v (algebraMap F L a) = (z : ℚ) := by
  simpa using perfectedAddValuation_of_pow p F L v (n := 0) (x := algebraMap F L a)
    (a := a) (by simp) h

end Extension
end HereditaryAtomicity.AffinePerfection

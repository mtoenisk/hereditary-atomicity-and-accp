import HereditaryAtomicity.ThirdParty.RiemannRoch.Genus.Basic
import Mathlib.RingTheory.PowerBasis

/-!
# A bound on the genus of a plane function field

For a primitive element of degree `n` with a monic equation whose coefficients
have degree at most `H` in the chart variable, every basis power lies in
`L(n H (X)∞)`. The independent functions `y^i X^j` then give an explicit
bound on the Riemann–Roch defect and the genus.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedPlaneGenus

open FunctionField FunctionField.Chart Polynomial Submodule
open scoped Polynomial RatFunc WithZero

/-- A root of a monic equation satisfies the same nonarchimedean bound as its
coefficients when the bound is at least one. -/
theorem valuation_root_le {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {n : ℕ} {y : K} (a : Fin n → K) {M : Γ} (hM : 1 ≤ M)
    (ha : ∀ i, v (a i) ≤ M) (he : y ^ n + ∑ i, a i * y ^ (i : ℕ) = 0) : v y ≤ M := by
  by_contra! hy
  have hone : 1 < v y := hM.trans_lt hy
  have hp : 0 < v y := zero_lt_one.trans hone
  have ht (i : Fin n) : v (a i * y ^ (i : ℕ)) < v y ^ n := by
    rw [map_mul, map_pow]
    calc
      _ < v y * v y ^ (i : ℕ) :=
        mul_lt_mul_of_pos_right ((ha i).trans_lt hy) (pow_pos hp _)
      _ = v y ^ (i.val + 1) := (pow_succ' _ _).symm
      _ ≤ v y ^ n := pow_le_pow_right₀ hone.le i.isLt
  have hsum := v.map_sum_lt (s := Finset.univ) (pow_ne_zero n hp.ne') (fun i _ => ht i)
  have hval : v y ^ n = v (∑ i, a i * y ^ (i : ℕ)) := by
    rw [← map_pow, eq_neg_of_add_eq_zero_left he, v.map_neg]
  exact (lt_irrefl _ (hval.trans_lt hsum))

variable (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra k[X] K]
  [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]

local instance planeRatFuncDecEq : DecidableEq k⟮X⟯ := Classical.decEq _

/-- A polynomial of degree at most `H` has at most `H` times the poles of `X`. -/
theorem polynomial_mem_pole_space {H : ℕ} (a : k[X]) (ha : a.natDegree ≤ H) :
    memRRspace k K (H • polarDivisor k K (XK k K)) (algebraMap k[X] K a) := by
  rw [← mem_RRspace_iff, algebraMap_polynomial_eq_aeval_XK k K a,
    aeval_eq_sum_range' (Nat.lt_succ_of_le ha)]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  apply (mem_RRspace_iff _ _ _ _).mpr
  exact memRRspace.memRRspace_mono (k := k) (K := K)
    (nsmul_le_nsmul_polar (hD := polarDivisor_nonneg k K (XK k K))
      (hjr := Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    (memRRspace_smul_polar k K (XK_ne_zero k K) i)

/-- The plane equation controls the poles of its generator at all places. -/
theorem root_mem_pole_space {n H : ℕ} (a : Fin n → k[X]) (y : K)
    (ha : ∀ i, (a i).natDegree ≤ H)
    (he : y ^ n + ∑ i, algebraMap k[X] K (a i) * y ^ (i : ℕ) = 0) :
    memRRspace k K (H • polarDivisor k K (XK k K)) y := by
  intro v
  apply valuation_root_le (placeValuation k K v) (fun i => algebraMap k[X] K (a i)) _ _ he
  · rw [← WithZero.exp_zero]
    apply WithZero.exp_le_exp.mpr
    exact (nsmul_nonneg (polarDivisor_nonneg k K (XK k K)) H) v
  · exact fun i => polynomial_mem_pole_space k K (a i) (ha i) v

/-- The pole bound directly from a monic relation in `k[X][Y]`. -/
theorem root_mem_pole_space_of_monic {H : ℕ} (f : Polynomial k[X]) (y : K) (hm : f.Monic)
    (hdeg : ∀ i < f.natDegree, (f.coeff i).natDegree ≤ H) (hy : aeval y f = 0) :
    memRRspace k K (H • polarDivisor k K (XK k K)) y := by
  apply root_mem_pole_space k K (fun i : Fin f.natDegree => f.coeff i) y
    (fun i => hdeg _ i.isLt)
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at hy
  rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap k[X] K (f.coeff i) * y ^ i), add_comm]
  simpa only [Algebra.smul_def] using hy

omit [Algebra k K] [IsScalarTower k k[X] K] in
/-- An effective divisor containing a function in its Riemann–Roch space dominates its pole divisor. -/
theorem polarDivisor_le_of_mem {C : DivisorA k K} (hC : 0 ≤ C) {y : K}
    (hy : memRRspace k K C y) : polarDivisor k K y ≤ C := by
  by_cases hz : y = 0
  · simpa [hz, polarDivisor_zero] using hC
  intro v
  have hval := placeValuation_eq_exp_neg_principalDivisor k K
    (Additive.ofMul (Units.mk0 y hz)) v
  change placeValuation k K v y =
    WithZero.exp (-(principalDivisorA k K (Additive.ofMul (Units.mk0 y hz))) v) at hval
  have hle := hy v
  rw [hval] at hle
  simp only [polarDivisor, dite_eq_right hz, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]
  exact max_le (WithZero.exp_le_exp.mp hle) (hC v)

/-- Monic coefficients of bounded degree give an explicit bound on the polar divisor. -/
theorem polarDivisor_root_le {n H : ℕ} (a : Fin n → k[X]) (y : K)
    (ha : ∀ i, (a i).natDegree ≤ H)
    (he : y ^ n + ∑ i, algebraMap k[X] K (a i) * y ^ (i : ℕ) = 0) :
    polarDivisor k K y ≤ H • polarDivisor k K (XK k K) :=
  polarDivisor_le_of_mem k K (nsmul_nonneg (polarDivisor_nonneg k K _) _)
    (root_mem_pole_space k K a y ha he)

/-- Growth of Riemann–Roch spaces from a supplied basis whose elements all lie in `L(C)`. -/
theorem ell_ge_of_basis_mem {n : ℕ} (b : Module.Basis (Fin n) k⟮X⟯ K) (C : DivisorA k K)
    (hb : ∀ i, memRRspace k K C (b i)) (r : ℕ) :
    n * (r + 1) ≤ ell k K (C + r • polarDivisor k K (XK k K)) := by
  let w (p : Fin n × Fin (r + 1)) := b p.1 * XK k K ^ (p.2 : ℕ)
  have hw : Submodule.span k (Set.range w) ≤ RRspace k K (C + r • polarDivisor k K (XK k K)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    apply (mem_RRspace_iff _ _ _ _).mpr
    exact memRRspace.mul_mem (k := k) (K := K) (hb p.1)
      (memRRspace.memRRspace_mono (k := k) (K := K) (nsmul_le_nsmul_polar (hD := polarDivisor_nonneg k K _)
        (hjr := Nat.le_of_lt_succ p.2.isLt)) (memRRspace_smul_polar k K (XK_ne_zero k K) p.2.val))
  have hlin : LinearIndependent k w := linearIndependent_basis_smul_XK_pow k K b
  have hdim := finrank_span_eq_card (R := k) (M := K) hlin
  exact (show n * (r + 1) = Module.finrank k (span k (Set.range w)) by simp [hdim]).le.trans
    (Submodule.finrank_mono hw)

/-- Every defect is bounded in terms of a common pole divisor of an arbitrary chart basis. -/
theorem defect_le_of_basis_mem {n : ℕ} (b : Module.Basis (Fin n) k⟮X⟯ K) (C : DivisorA k K)
    (hb : ∀ i, memRRspace k K C (b i)) (D : DivisorA k K) :
    defect k K D ≤ deg k K C + 1 - n := by
  let B := polarDivisor k K (XK k K)
  have hn : Module.finrank k⟮X⟯ K = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hnpos : 0 < n := hn ▸ Module.finrank_pos
  have hB : deg k K B ≤ (n : ℤ) := hn ▸ deg_polarX_le_finrank k K
  have hdim (r : ℕ) := ell_ge_of_basis_mem k K b C hb r
  apply defect_le_of_family k K B C _ _ _ D
  · intro r
    have hdim' : (n : ℤ) * (r + 1) ≤ ell k K (C + r • B) := by exact_mod_cast hdim r
    change deg k K (C + r • B) + 1 - ell k K (C + r • B) ≤ _
    rw [deg_add, deg_nsmul]
    nlinarith [mul_le_mul_of_nonneg_left hB (Int.natCast_nonneg r)]
  · intro m
    refine ⟨m.toNat, ?_⟩
    have he := (Nat.le_mul_of_pos_left (m.toNat + 1) hnpos).trans (hdim m.toNat)
    have he' : (m.toNat : ℤ) + 1 ≤ ell k K (C + m.toNat • B) := by exact_mod_cast he
    omega

/-- A basis with poles bounded by `C` times the chart pole divisor gives the
numerical bound `C n + 1 - n` for every defect. -/
theorem defect_le_of_basis_chart_poles {n : ℕ} (b : Module.Basis (Fin n) k⟮X⟯ K) (C : ℕ)
    (hb : ∀ i, memRRspace k K (C • polarDivisor k K (XK k K)) (b i))
    (D : DivisorA k K) : defect k K D ≤ (C : ℤ) * n + 1 - n := by
  have h := defect_le_of_basis_mem k K b _ hb D
  rw [deg_nsmul] at h
  have hn : Module.finrank k⟮X⟯ K = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hB : deg k K (polarDivisor k K (XK k K)) ≤ (n : ℤ) := hn ▸ deg_polarX_le_finrank k K
  linarith [mul_le_mul_of_nonneg_left hB (Int.natCast_nonneg C)]

/-- Uniform Riemann–Roch defect bound from a monic plane equation and its power basis. -/
theorem defect_le_of_monic_plane_equation (p : PowerBasis k⟮X⟯ K) {H : ℕ}
    (a : Fin p.dim → k[X]) (ha : ∀ i, (a i).natDegree ≤ H)
    (he : p.gen ^ p.dim + ∑ i, algebraMap k[X] K (a i) * p.gen ^ (i : ℕ) = 0)
    (D : DivisorA k K) : defect k K D ≤ (p.dim : ℤ) ^ 2 * H + 1 := by
  let B := polarDivisor k K (XK k K)
  have hy := root_mem_pole_space k K a p.gen ha he
  have hb (i : Fin p.dim) : memRRspace k K ((p.dim * H) • B) (p.basis i) := by
    rw [p.basis_eq_pow]
    have h := memRRspace.pow_mem (k := k) (K := K) hy i.val
    rw [smul_smul] at h
    exact memRRspace.memRRspace_mono (k := k) (K := K) (nsmul_le_nsmul_polar (hD := polarDivisor_nonneg k K _)
      (hjr := Nat.mul_le_mul_right H i.isLt.le)) h
  have h := defect_le_of_basis_chart_poles k K p.basis (p.dim * H) hb D
  rw [Nat.cast_mul] at h
  nlinarith [Int.natCast_nonneg p.dim]

/-- Uniform genus bound for the finite separable plane function field. -/
theorem genus_le_of_monic_plane_equation [IsFullConstantField k K] (p : PowerBasis k⟮X⟯ K)
    {H : ℕ} (a : Fin p.dim → k[X]) (ha : ∀ i, (a i).natDegree ≤ H)
    (he : p.gen ^ p.dim + ∑ i, algebraMap k[X] K (a i) * p.gen ^ (i : ℕ) = 0) :
    genus k K ≤ p.dim ^ 2 * H + 1 := by
  obtain ⟨D, hD⟩ := exists_defect_eq k K
  have h := defect_le_of_monic_plane_equation k K p a ha he D
  rw [hD] at h
  exact_mod_cast h

end HereditaryAtomicity.PrimeCounterexample.MixedPlaneGenus

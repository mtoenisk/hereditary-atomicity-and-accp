import HereditaryAtomicity.CharP.FrobeniusCore
import Mathlib.RingTheory.Valuation.Basic

/-!
# Global Frobenius approximation at a curve place

At a discrete valuation of a one-variable function field over a perfect
field, a uniformizer gives a power basis over the Frobenius subfield.
Discarding the constant coordinate of a primitive function leaves a
remainder whose order is prime to the characteristic.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open HereditaryAtomicity.CharP

private theorem dvd_order_of_pth_power {K : Type*} [Field K] {p : ℕ} (hp : p ≠ 0)
    (v : AddValuation K (WithTop ℤ)) {x : K} {r : ℤ}
    (h : v (x ^ p) = (r : WithTop ℤ)) : (p : ℤ) ∣ r := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [hp] at h
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx)
  rw [v.map_pow, ← hz, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul] at h
  exact ⟨z, h.symm⟩

/-- A primitive uniformizer is a Frobenius coordinate on a curve over a
perfect field. The coefficients are actual elements of the function field. -/
theorem exists_frobenius_expansion {k K : Type*} [Field k] [PerfectField k] [Field K]
    [Algebra k K] {p : ℕ} [ExpChar k p] [ExpChar K p] [Algebra.EssFiniteType k K]
    (hp : p.Prime) (htr : Algebra.trdeg k K = 1) {π : K} (hπ : π ∉ pthPowers K p) (f : K) :
    ∃ a : Fin p → K, f = ∑ i : Fin p, π ^ (i : ℕ) * a i ^ p := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hg, _⟩ := finiteFunctionField_frobeniusBasis k hp htr hπ
  let B := frobeniusBasis hp π hπ hg
  choose a ha using fun i : Fin p => (mem_pthPowers K p _).mp (B.repr f i).property
  refine ⟨a, (B.sum_repr f).symm.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [Algebra.smul_def, ha i]
  change ((B.repr f i : pthPowers K p) : K) * B i = π ^ (i : ℕ) * ((B.repr f i : pthPowers K p) : K)
  rw [show B i = π ^ (i : ℕ) from frobeniusBasis_apply hp π hπ hg i, mul_comm]

private theorem term_order {K : Type*} [Field K] {p : ℕ} (hp : p ≠ 0)
    (v : AddValuation K (WithTop ℤ)) {π : K} (hπ : v π = 1) (i : Fin p) {x : K}
    (hx : π ^ (i : ℕ) * x ^ p ≠ 0) :
    ∃ z : ℤ, v (π ^ (i : ℕ) * x ^ p) = ((↑(i : ℕ) + p * z : ℤ) : WithTop ℤ) := by
  have hx' : x ≠ 0 := fun h => hx (by simp [h, hp])
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx')
  refine ⟨z, ?_⟩
  rw [v.map_mul, v.map_pow, v.map_pow, hπ, ← hz, ← WithTop.coe_one, ← WithTop.coe_nsmul,
    ← WithTop.coe_nsmul, ← WithTop.coe_add, nsmul_eq_mul, nsmul_eq_mul, mul_one]

private theorem residue_of_term_order {p : ℕ} (i : Fin p) (z : ℤ) :
    (↑(i : ℕ) + p * z : ℤ) % p = (i : ℕ) := by
  rw [Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)

/-- If the order of a primitive function is divisible by the characteristic,
a global p-th power approximates it with strictly larger, non-p-divisible
remainder order. This includes negative initial orders (poles). -/
theorem exists_coprime_order_frobenius_remainder {k K : Type*} [Field k] [PerfectField k]
    [Field K] [Algebra k K] {p : ℕ} [ExpChar k p] [ExpChar K p] [Algebra.EssFiniteType k K]
    (hp : p.Prime) (htr : Algebra.trdeg k K = 1) (v : AddValuation K (WithTop ℤ))
    {π f : K} (hπ : v π = 1) (hf : f ∉ pthPowers K p) {d : ℤ}
    (hd : v f = (d : WithTop ℤ)) (hpd : (p : ℤ) ∣ d) :
    ∃ (a : K) (r : ℤ), v (f - a ^ p) = (r : WithTop ℤ) ∧ d < r ∧ ¬ (p : ℤ) ∣ r := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have hπns : π ∉ pthPowers K p := by
    rintro ⟨x, rfl⟩
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp
      (dvd_order_of_pth_power hp.ne_zero v (show v (x ^ p) = ((↑(1 : ℕ) : ℤ) : WithTop ℤ) from hπ)))
  obtain ⟨a, ha⟩ := exists_frobenius_expansion hp htr hπns f
  let term (i : Fin p) := π ^ (i : ℕ) * a i ^ p
  let s := (Finset.univ : Finset (Fin p)).erase 0
  have hrem : ∑ i ∈ s, term i = f - a 0 ^ p := by
    simpa only [s, term, ← ha, Fin.val_zero, pow_zero, one_mul] using
      (Finset.sum_erase_eq_sub (f := term) (Finset.mem_univ (0 : Fin p)))
  have hnz : ∃ j ∈ s, term j ≠ 0 := by
    by_contra! h
    have hz := (Finset.sum_eq_zero h).symm.trans hrem
    exact hf ((mem_pthPowers K p f).mpr ⟨a 0, (sub_eq_zero.mp hz.symm).symm⟩)
  obtain ⟨j, hj, hj0⟩ := hnz
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun t => v (term t)) ⟨j, hj⟩
  have hifin := (hmin j hj).trans_lt (lt_top_iff_ne_top.mpr (v.ne_top_iff.mpr hj0))
  obtain ⟨z, hiz⟩ := term_order hp.ne_zero v hπ i (v.ne_top_iff.mp hifin.ne)
  let r := (i : ℕ) + (p : ℤ) * z
  have hndiv : ¬ (p : ℤ) ∣ r := by
    intro h
    have heq := (residue_of_term_order i z).symm.trans (Int.emod_eq_zero_of_dvd h)
    exact (Finset.mem_erase.mp hi).1 (Fin.ext (show (i : ℕ) = 0 by exact_mod_cast heq))
  have hsum : v (∑ t ∈ s, term t) = v (term i) := by
    apply (AddValuation.toValuation v).map_sum_eq_of_lt hi
    intro t ht
    obtain ⟨ht, hti⟩ := Finset.mem_sdiff.mp ht
    change v (term i) < v (term t)
    apply lt_of_le_of_ne (hmin t ht)
    intro heq
    obtain ⟨u, htu⟩ := term_order hp.ne_zero v hπ t (v.ne_top_iff.mp (heq ▸ hifin.ne))
    have h := congrArg (fun n : ℤ => n % p) (WithTop.coe_inj.mp (hiz.symm.trans (heq.trans htu)))
    rw [residue_of_term_order, residue_of_term_order] at h
    exact hti (Finset.mem_singleton.mpr (Fin.ext (by exact_mod_cast h.symm)))
  have hr : v (f - a 0 ^ p) = (r : WithTop ℤ) := hrem ▸ hsum.trans hiz
  refine ⟨a 0, r, hr, ?_, hndiv⟩
  by_contra! hle
  have hlt : r < d := lt_of_le_of_ne hle (fun heq => hndiv (heq ▸ hpd))
  have hval : v (f - a 0 ^ p) < v f := by simpa only [hr, hd, WithTop.coe_lt_coe] using hlt
  have hdiff := v.map_sub_eq_of_lt_right hval
  rw [sub_sub_self, hr] at hdiff
  exact hndiv (dvd_order_of_pth_power hp.ne_zero v hdiff)

end HereditaryAtomicity.PrimeCounterexample.BalancedCover

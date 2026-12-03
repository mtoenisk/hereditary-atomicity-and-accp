import HereditaryAtomicity.PrimeCounterexample.BlockConstants
import Mathlib.Data.Nat.ModEq

/-! # Finite projection from a single function on a one-point curve

For the pole order at a rational infinity, equal-order affine functions have
proportional leading coefficients. In each occupied congruence class modulo
the pole order of `b`, choose one affine function of least order. Subtracting
a scalar times a power of `b` times that function lowers the pole order.
-/

namespace HereditaryAtomicity.PrimeCounterexample

/-- A function of positive pole order gives a finite projection when equal-order
leading terms can be cancelled by a scalar. At most `ord b` functions generate
the affine ring over `k[b]`. -/
theorem finite_over_function_of_pole_orders {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] (ord : A → ℕ) (hmul : ∀ x y : A, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y)
    (hcancel : ∀ x y : A, x ≠ 0 → y ≠ 0 → ord x = ord y →
      ∃ c : k, x - c • y = 0 ∨ ord (x - c • y) < ord x)
    (b : A) (hb : b ≠ 0) (hpos : 0 < ord b) :
    Module.Finite (Algebra.adjoin k ({b} : Set A)) A := by
  classical
  let B := Algebra.adjoin k ({b} : Set A)
  let occupied (i : Fin (ord b)) (n : ℕ) : Prop :=
    ∃ x : A, x ≠ 0 ∧ ord x = n ∧ n % ord b = i.val
  let m (i : Fin (ord b)) := if h : ∃ n, occupied i n then Nat.find h else 0
  have hleast (i : Fin (ord b)) (h : ∃ n, occupied i n) : occupied i (m i) := by
    simpa [m, h] using Nat.find_spec h
  let repr (i : Fin (ord b)) : A := if h : ∃ n, occupied i n then (hleast i h).choose else 0
  let V := Submodule.span B (Set.range repr)
  have hrepr (i) : repr i ∈ V := Submodule.subset_span (Set.mem_range_self i)
  have hpow (j : ℕ) : ord (b^j) = j * ord b := by
    induction j with
    | zero =>
      have h := hmul 1 1 one_ne_zero one_ne_zero
      simp only [one_mul] at h
      simpa using h
    | succ j ih => rw [pow_succ, hmul _ _ (pow_ne_zero _ hb) hb, ih, Nat.succ_mul]
  have hspan (x : A) : x ∈ V := by
    generalize hn : ord x = n
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases hx : x = 0
      · exact hx ▸ V.zero_mem
      let i : Fin (ord b) := ⟨n % ord b, Nat.mod_lt _ hpos⟩
      have ho : occupied i n := ⟨x, hx, hn, rfl⟩
      have hex : ∃ n, occupied i n := ⟨n, ho⟩
      have hleast_spec := (hleast i hex).choose_spec
      have hr : repr i ≠ 0 ∧ ord (repr i) = m i ∧ m i % ord b = i.val := by
        simpa [repr, hex] using hleast_spec
      have hmn : m i ≤ n := by simpa [m, hex] using Nat.find_min' hex ho
      obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hmn).mp (show m i ≡ n [MOD ord b] from hr.2.2)
      let y := b^j * repr i
      have hy0 : y ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) hr.1
      have hdeg : ord x = ord y := by
        rw [hn, show ord y = _ from hmul (b^j) (repr i) (pow_ne_zero _ hb) hr.1, hpow, hr.2.1]
        rw [Nat.mul_comm j, ← hj, Nat.sub_add_cancel hmn]
      have hbB : b ∈ B := Algebra.subset_adjoin (Set.mem_singleton b)
      have hy : y ∈ V := V.smul_mem ((⟨b, hbB⟩ : B)^j) (hrepr i)
      obtain ⟨c, h⟩ := hcancel x y hx hy0 hdeg
      have hcy : c • y ∈ V := by
        rw [Algebra.smul_def]
        exact V.smul_mem (algebraMap k B c) hy
      have hdiff : x - c • y ∈ V := h.elim (fun hz => hz ▸ V.zero_mem)
        (fun hlt => ih _ (hn ▸ hlt) _ rfl)
      simpa only [sub_add_cancel] using V.add_mem hdiff hcy
  apply Module.Finite.of_fg_top
  have htop : V = ⊤ := top_unique fun x _ => hspan x
  rw [← htop]
  exact Submodule.fg_span (Set.finite_range _)

end HereditaryAtomicity.PrimeCounterexample

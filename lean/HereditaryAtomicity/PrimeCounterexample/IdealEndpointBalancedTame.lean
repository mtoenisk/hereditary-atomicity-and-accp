import HereditaryAtomicity.PrimeCounterexample.BalancedInfinity
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

/-! # The pole floor of an extended ideal at a tame balanced step

The signed powers have pairwise distinct classes. The order of a nonzero sum
therefore equals its least term order. An element of the extended ideal has
each old coefficient in the ideal, including the coefficient in the scalar slot.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open HereditaryAtomicity.CharTwoCounterexample FactorCover IsDedekindDomain

/-- A common pole floor on nonzero members of an ideal survives a balanced
cover when the smaller child's slope has denominator equal to the degree. -/
theorem tame_ideal_order {R K E : Type*} [CommRing R] [Field K] [Field E]
    [Algebra R K] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    (w : AddValuation E (WithTop ℚ))
    (hold : ∀ a : K, a ≠ 0 → ∃ d : ℤ, w (algebraMap K E a) = ↑(d : ℚ))
    (J : Ideal R) (μ : ℚ)
    (hJ : ∀ a ∈ J, algebraMap R E a ≠ 0 → w (algebraMap R E a) ≤ ↑(-μ))
    (f : R) {m n H : ℕ} (hm : 0 < m) (hn : 0 < n) (hH : 0 < H)
    (hcop : (m+n).Coprime (n*H)) (φ : Ring f m n →ₐ[R] E)
    (hf : w (algebraMap R E f) = ↑(-(H : ℚ)))
    (z : Ring f m n) (hz : z ∈ J.map (algebraMap R _)) (hne : φ z ≠ 0) :
    w (φ z) ≤ ↑(-μ) := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let b := B f (m+1) (n+1)
  let c := C f (m+1) (n+1)
  let e := basis f m n
  let a := e.repr z
  let u := powers (φ b) (φ c) m n
  let T (i : Fin (m+2) ⊕ Fin n) := (algebraMap R K (a i)) • u i
  have heval (i) : T i = φ (a i • e i) := by
    cases i <;> simp [T, u, e, b, c, powers, Algebra.smul_def, IsScalarTower.algebraMap_apply R K E]
  have hsum : ∑ i, T i = φ z := by
    simp_rw [heval]
    rw [← map_sum, e.sum_repr]
  obtain ⟨i,hi⟩ : ∃ i, T i ≠ 0 := by
    by_contra! h
    exact hne (hsum.symm.trans (Finset.sum_eq_zero fun i _ => h i))
  have hai : algebraMap R E (a i) ≠ 0 := by
    change (algebraMap R K (a i)) • u i ≠ 0 at hi
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply R K E] at hi
    exact left_ne_zero_of_mul hi
  have hmem : a i ∈ J := by
    have h := IdealEndpointGap.coefficient_mem_of_mem_extended J ⊤ (e.coord i) (fun _ => trivial) hz
    simpa only [a, Module.Basis.coord_apply, Ideal.mul_top] using h
  have hbc : φ b * φ c = algebraMap R E f := by rw [← map_mul, FactorCover.mul_coordinates, φ.commutes]
  have hrel : (φ b)^(m+1) + (φ c)^(n+1) = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, FactorCover.add_powers, map_one]
  have hprod : w (φ b * φ c) = ↑(-(H : ℚ)) := hbc ▸ hf
  let t : ℚ := (n+1 : ℕ) * (-(H : ℚ)) / ((m+1 : ℕ) + (n+1 : ℕ))
  have hHp : (0 : ℚ) < H := by exact_mod_cast hH
  obtain ⟨hb,hc⟩ := factor_orders w hm hn hrel (neg_lt_zero.mpr hHp) hprod
  have hb' : w (φ b) = ↑t := hb
  have hbc₀ : w (φ b * φ c) = ↑((-(H : ℤ)) : ℚ) := by simpa using hprod
  have hgcd : Int.gcd ((m+n+2 : ℕ) : ℤ) (-(((n+1)*H : ℕ) : ℤ)) = 1 := by
    rw [Int.gcd_neg, Int.gcd_natCast_natCast, show m+n+2 = (m+1)+(n+1) by omega]
    exact hcop
  have ht : ((m+n+2 : ℕ) : ℚ) * t = (-(((n+1)*H : ℕ) : ℤ) : ℚ) := by
    dsimp [t]
    push_cast
    field_simp
    ring
  have hmin := (odd_branch_basis w hold (φ b) (φ c) m n hbc₀ hb' hgcd ht).2
    Finset.univ ⟨i, Finset.mem_univ i⟩ (fun j => algebraMap R K (a j))
  change w (∑ j, T j) = Finset.univ.inf' _ (fun j => w (T j)) at hmin
  have hle : w (φ z) ≤ w (T i) := by
    rw [← hsum, hmin]
    exact Finset.univ.inf'_le _ (Finset.mem_univ i)
  have hnonpos : w (u i) ≤ 0 := by
    rcases i with j | j
    · change w (φ b ^ j.val) ≤ 0
      rw [w.map_pow, hb, ← WithTop.coe_nsmul, ← WithTop.coe_zero, WithTop.coe_le_coe, nsmul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity))
    · change w (φ c ^ (j.val+1)) ≤ 0
      rw [w.map_pow, hc, ← WithTop.coe_nsmul, ← WithTop.coe_zero, WithTop.coe_le_coe, nsmul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity))
  apply hle.trans
  change w ((algebraMap R K (a i)) • u i) ≤ _
  rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply R K E, w.map_mul]
  simpa only [add_zero] using add_le_add (hJ _ hmem hai) hnonpos

/-- If an old ideal element attains the floor, the extended ideal attains
the same floor as soon as one has the upper order bound. This applies to
either type of balanced prolongation. -/
theorem greatest_order_of_ideal_floor {R S E : Type*} [CommRing R] [CommRing S] [Field E]
    [Algebra R S] [Algebra R E] (φ : S →ₐ[R] E) (w : AddValuation E (WithTop ℚ))
    (J : Ideal R) (μ : ℚ) (hbound : ∀ z ∈ J.map (algebraMap R S), φ z ≠ 0 → w (φ z) ≤ ↑(-μ))
    (hattained : ∃ a ∈ J, w (algebraMap R E a) = ↑(-μ)) :
    IsGreatest (w '' (φ '' (J.map (algebraMap R S) : Set S) \ {0})) ↑(-μ) := by
  obtain ⟨a, ha, he⟩ := hattained
  have hne : algebraMap R E a ≠ 0 := w.ne_top_iff.mp (he ▸ WithTop.coe_ne_top)
  refine ⟨⟨algebraMap R E a, ⟨⟨_, Ideal.mem_map_of_mem _ ha, φ.commutes a⟩, hne⟩, he⟩, ?_⟩
  rintro _ ⟨x, ⟨⟨z, hz, rfl⟩, hn⟩, rfl⟩
  exact hbound z hz hn

/-- At every prolongation, each sufficiently large allowed prime preserves
the marked ideal's original floor in old discrete pole units. -/
theorem balanced_tame_ideal_order_at_prime {A B K E R : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]
    [Field K] [Field E] [Algebra K E] [Algebra A K] [IsFractionRing A K]
    [Algebra A E] [IsScalarTower A K E] [Algebra B E] [IsFractionRing B E] [IsScalarTower A B E]
    [CommRing R] [Algebra R K] [Algebra R E] [IsScalarTower R K E]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
    (J : Ideal R) (μ : ℚ)
    (hJ : ∀ r ∈ J, algebraMap R K r ≠ 0 → μ ≤ ((v.valuation K (algebraMap R K r)).log : ℚ))
    (f : R) {p L H : ℕ} (hp : p.Prime) (hL : L.Prime) (hlarge : 6 < L)
    (hprim : ¬ p ∣ H) (hlt : H < L) (horder : (v.valuation K (algebraMap R K f)).log = (H : ℤ))
    (φ : Ring f (p*L-smallExponent p L) (smallExponent p L) →ₐ[R] E)
    (z : Ring f (p*L-smallExponent p L) (smallExponent p L))
    (hz : z ∈ J.map (algebraMap R _)) (hne : φ z ≠ 0) :
    normalizedBranchOrder A E w (φ z) ≤ ↑(-μ) := by
  let n := smallExponent p L
  have hn₂ := (smallExponent_spec hp hL hlarge).2.1
  have hn₃ := (smallExponent_spec hp hL hlarge).2.2.1
  change 2*n < p*L at hn₂
  change p*L < 3*n at hn₃
  have hH : 0 < H := Nat.pos_of_ne_zero (fun he => hprim (he ▸ dvd_zero _))
  have hf : algebraMap R K f ≠ 0 := by
    intro he
    rw [he, map_zero, WithZero.log_zero] at horder
    omega
  apply tame_ideal_order (K := K) (normalizedBranchOrder A E w) (fun a ha =>
    ⟨_, normalizedBranchOrder_restrict v w ha⟩) J μ _ f (m := p*L-n) (n := n)
    (by omega) (by omega) hH _ φ _ z hz hne
  · intro r hr hne
    rw [IsScalarTower.algebraMap_apply R K E] at hne ⊢
    have hr0 : algebraMap R K r ≠ 0 := fun h => hne (by rw [h, map_zero])
    rw [normalizedBranchOrder_restrict v w hr0, WithTop.coe_le_coe, Int.cast_neg]
    exact neg_le_neg (hJ r hr hr0)
  · rw [Nat.sub_add_cancel (by omega : n ≤ p*L)]
    exact coprime_coordinate_order hp hL hlarge hprim hlt
  · rw [IsScalarTower.algebraMap_apply R K E, normalizedBranchOrder_restrict v w hf, horder]
    push_cast
    rfl

end HereditaryAtomicity.PrimeCounterexample.BalancedCover

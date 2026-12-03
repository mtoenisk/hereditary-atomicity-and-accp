import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBalancedCoefficients
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBalancedTame
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBalancedWildData

/-! # Preservation of the marked ideal minimum in a balanced step

At a geometric divisorial boundary, every sufficiently large balanced prime
preserves every old ideal's lower pole bound under extension. In particular an
attained least pole of the marked invertible ideal remains attained by the old
element. The degree cutoff uses the primitive input and its boundary alone.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open CharTwoCounterexample IsDedekindDomain

/-- In either wild ramification case the corrected rows of the signed basis
give an order ceiling for the entire extended ideal. -/
theorem WildExpansionBounds.ideal_order {R K E : Type*} [CommRing R] [Field K] [Field E]
    [Algebra R K] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    (w : AddValuation E (WithTop ℚ)) (f : R) {p L m n : ℕ} (hp : p ≠ 0)
    (hm : 0 < m) (hn : 0 < n) (hdeg : m+n = p*L)
    (φ : FactorCover.Ring f m n →ₐ[R] E) {A : ℤ} {ν loss : ℚ}
    (bounds : WildExpansionBounds K w p L (φ (FactorCover.B f m n)) (φ (FactorCover.C f m n)) A ν loss)
    (J : Ideal R) (μ : ℚ)
    (hJ : ∀ r ∈ J, algebraMap R E r ≠ 0 → w (algebraMap R E r) ≤ ↑(-μ))
    (z : FactorCover.Ring f m n) (hz : z ∈ J.map (algebraMap R _)) (hzne : φ z ≠ 0) :
    w (φ z) ≤ ↑(-μ) := by
  cases m with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,ha,hrep⟩ := exists_ideal_coefficients J f m n φ z hz
      let b := φ (FactorCover.B f (m+1) (n+1))
      let c := φ (FactorCover.C f (m+1) (n+1))
      have hbc : b*c = algebraMap K E (algebraMap R K f) := by
        rw [← IsScalarTower.algebraMap_apply R K E]
        exact (map_mul φ _ _).symm.trans ((congrArg φ (FactorCover.mul_coordinates ..)).trans (φ.commutes f))
      let aK (i) := algebraMap R K (a i)
      have hsum : ∑ i, algebraMap K E (aK i)*FactorCover.powers b c m n i = φ z := by
        simpa only [aK, ← IsScalarTower.algebraMap_apply R K E] using hrep
      rw [← hsum]
      apply wild_array_order_le w hbc m n (by omega : p*L=m+n+2) hp bounds.coprime bounds.step_nonneg
        bounds.first bounds.first_le bounds.second_le bounds.room bounds.grid bounds.term_le
        aK (-μ) _ (hsum.trans_ne hzne)
      intro j hj
      have he := (map_ne_zero (algebraMap K E)).mpr hj
      simpa only [aK, ← IsScalarTower.algebraMap_apply R K E] using
        hJ (a j) (ha j) (by simpa only [aK, ← IsScalarTower.algebraMap_apply R K E] using he)

/-- A single cutoff, independent of the ideal, its lower bound, and the
chosen prolongation, works for every sufficiently large prime. -/
theorem eventually_preserves_ideal_floor {V K R : Type*} (k : Type*) [Field k]
    [CommRing V] [IsDedekindDomain V] [Algebra k V] [Algebra.EssFiniteType k V]
    [Field K] [Algebra V K] [IsFractionRing V K] [CommRing R] [Algebra R K]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
    (v : HeightOneSpectrum V) (f : R)
    (hf : ∀ a : K, a^p ≠ algebraMap R K f) (hpole : 1 < v.valuation K (algebraMap R K f)) :
    ∃ N : ℕ, ∀ L ≥ N, L.Prime →
      ∀ {B E : Type*} [CommRing B] [IsDedekindDomain B] [Algebra V B] [Module.Finite V B]
        [Module.IsTorsionFree V B] [Field E] [Algebra K E] [Algebra V E] [IsScalarTower V K E]
        [Algebra B E] [IsFractionRing B E] [IsScalarTower V B E] [Algebra R E] [IsScalarTower R K E]
        (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal],
      let n := smallExponent p L
      ∀ (φ : FactorCover.Ring f (p*L-n) n →ₐ[R] E) (J : Ideal R) (μ : ℚ),
        (∀ r ∈ J, algebraMap R K r ≠ 0 → μ ≤ ((v.valuation K (algebraMap R K r)).log : ℚ)) →
        ∀ z ∈ J.map (algebraMap R (FactorCover.Ring f (p*L-n) n)), φ z ≠ 0 →
          FactorCover.normalizedBranchOrder V E w (φ z) ≤ ↑(-μ) := by
  let H := (v.valuation K (algebraMap R K f)).log.toNat
  have hpos : 0 < (v.valuation K (algebraMap R K f)).log := by
    simpa using (WithZero.log_lt_log one_ne_zero (zero_lt_one.trans hpole).ne').mpr hpole
  have hH : (v.valuation K (algebraMap R K f)).log = (H:ℤ) := (Int.toNat_of_nonneg hpos.le).symm
  by_cases hdiv : p ∣ H
  · obtain ⟨h,he⟩ := hdiv
    have hh : 0 < h := by by_contra! hle; simp [Nat.eq_zero_of_le_zero hle] at he; omega
    have hor : (v.valuation K (algebraMap R K f)).log = (p:ℤ)*h := by rw [hH,he,Nat.cast_mul]
    obtain ⟨loss,N,hN⟩ := eventually_geometric_wild_expansion_bounds k p v f hh hf hpole hor
    refine ⟨max 7 N, ?_⟩
    intro L hLN hL B E _ _ _ _ _ _ _ _ _ _ _ _ _ _ w _ n φ J μ hJ z hz hzne
    have hlarge : 6 < L := by omega
    have hn₂ := (smallExponent_spec hp.out hL hlarge).2.1
    have hn₃ := (smallExponent_spec hp.out hL hlarge).2.2.1
    change 2*n < p*L at hn₂
    change p*L < 3*n at hn₃
    have hb := hN L (by omega) hL w φ
    apply hb.ideal_order _ _ hp.out.ne_zero (by omega) (by omega) (by omega) φ J μ _ z hz hzne
    intro r hr hne
    rw [IsScalarTower.algebraMap_apply R K E] at hne ⊢
    have hr₀ := ((algebraMap K E).injective.ne_iff' (map_zero _)).mp hne
    rw [FactorCover.normalizedBranchOrder_restrict v w hr₀, WithTop.coe_le_coe]
    exact_mod_cast neg_le_neg (hJ r hr hr₀)
  · refine ⟨max 7 (H+1), ?_⟩
    intro L hLN hL B E _ _ _ _ _ _ _ _ _ _ _ _ _ _ w _ n φ J μ hJ z hz hzne
    exact balanced_tame_ideal_order_at_prime v w J μ hJ f hp.out hL
      (by omega) hdiv (by omega) hH φ z hz hzne

/-- When the old minimum is attained, the same old element realizes the
minimum after the balanced extension at every prolongation. -/
theorem eventually_preserves_ideal_minimum {V K R : Type*} (k : Type*) [Field k]
    [CommRing V] [IsDedekindDomain V] [Algebra k V] [Algebra.EssFiniteType k V]
    [Field K] [Algebra V K] [IsFractionRing V K] [CommRing R] [Algebra R K]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
    (v : HeightOneSpectrum V) (f : R)
    (hf : ∀ a : K, a^p ≠ algebraMap R K f) (hpole : 1 < v.valuation K (algebraMap R K f)) :
    ∃ N : ℕ, ∀ L ≥ N, L.Prime →
      ∀ {B E : Type*} [CommRing B] [IsDedekindDomain B] [Algebra V B] [Module.Finite V B]
        [Module.IsTorsionFree V B] [Field E] [Algebra K E] [Algebra V E] [IsScalarTower V K E]
        [Algebra B E] [IsFractionRing B E] [IsScalarTower V B E] [Algebra R E] [IsScalarTower R K E]
        (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal],
      let n := smallExponent p L
      ∀ (φ : FactorCover.Ring f (p*L-n) n →ₐ[R] E) (J : Ideal R) (μ : ℚ),
        IsLeast ((fun r : R => ((v.valuation K (algebraMap R K r)).log : ℚ)) ''
          {r | r ∈ J ∧ algebraMap R K r ≠ 0}) μ →
        IsGreatest (FactorCover.normalizedBranchOrder V E w ''
          ((φ '' (J.map (algebraMap R (FactorCover.Ring f (p*L-n) n)) : Set _)) \ {0}))
            (↑(-μ) : WithTop ℚ) := by
  obtain ⟨N,hN⟩ := eventually_preserves_ideal_floor k p v f hf hpole
  refine ⟨N,?_⟩
  intro L hLN hL B E _ _ _ _ _ _ _ _ _ _ _ _ _ _ w _ n φ J μ hleast
  apply greatest_order_of_ideal_floor φ _ J μ
  · exact hN L hLN hL w φ J μ (fun r hr hr₀ => hleast.2 ⟨r,⟨hr,hr₀⟩,rfl⟩)
  · obtain ⟨r,⟨hr,hr₀⟩,he⟩ := hleast.1
    refine ⟨r,hr,?_⟩
    rw [IsScalarTower.algebraMap_apply R K E, FactorCover.normalizedBranchOrder_restrict v w hr₀]
    exact_mod_cast congrArg Neg.neg he

end HereditaryAtomicity.PrimeCounterexample.BalancedCover

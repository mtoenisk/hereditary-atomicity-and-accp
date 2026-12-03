import HereditaryAtomicity.PrimeCounterexample.BalancedWildGeometricGap
import HereditaryAtomicity.PrimeCounterexample.CurveScheduleSeed

/-! # The size threshold for balanced schedule requests -/

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open HereditaryAtomicity.CharTwoCounterexample IsDedekindDomain
open BalancedCover

/-- The old endpoint divides every request. The normalized affine size
therefore makes a request at least as large as the current endpoint. -/
theorem request_size_ge_endpoint {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω]
    {p : ℕ} [hp : Fact p.Prime] (S : Stage R Ω p) (f : S.Request)
    (size : NonnegativeAdditiveLength S.ring) : size.degree S.endpoint ≤ size.degree f.val := by
  obtain ⟨a, ha⟩ := f.property.1
  have hf : f.val ≠ 0 := by
    intro hz
    apply f.property.2 0
    simp [hz, hp.out.ne_zero]
  have hprod : S.endpoint * a ≠ 0 := ha ▸ hf
  rw [ha, size.map_mul _ _ (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod)]
  exact le_add_of_nonneg_right (size.nonneg _ (right_ne_zero_of_mul hprod))

/-- At the balanced exponent the exact least new size exceeds one once
the input has size at least three. This applies in particular to a
non-surviving request above an endpoint of size greater than seven. -/
theorem balanced_size_gt_one {p L : ℕ} (hp : p.Prime) (hL : L.Prime) (hlarge : 6 < L)
    {s : ℚ} (hs : 3 ≤ s) : 1 < (smallExponent p L : ℚ)*s/(p*L) := by
  obtain ⟨_, _, hlt, _⟩ := smallExponent_spec hp hL hlarge
  have hpos : (0:ℚ) < (p:ℚ)*L := mul_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hL.pos)
  apply (lt_div_iff₀ hpos).mpr
  have hlt' : (p:ℚ)*L < 3*(smallExponent p L : ℚ) := by exact_mod_cast hlt
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℚ) (smallExponent p L))]

/-- A sharp bound on a normalized additive order gives a strict floor for
every new affine function with the old pole scale. -/
theorem new_size_gt_one_of_sharp {E : Type*} [Field E]
    (w : AddValuation E (WithTop ℚ)) (size : E → ℚ) (U : Set E)
    {p L H : ℕ} (hp : p.Prime) (hL : L.Prime) (hlarge : 6 < L) {scale : ℚ} (hd : 0 < scale)
    (hbig : 3 ≤ (H:ℚ)/scale)
    (hsize : ∀ z ∈ U, w z = (↑(-size z * scale) : WithTop ℚ))
    (hsharp : IsGreatest (w '' U)
      ((↑(-((smallExponent p L : ℚ)*H/(p*L)))) : WithTop ℚ)) :
    ∀ z ∈ U, 1 < size z := by
  intro z hz
  have hw := hsharp.2 ⟨z, hz, rfl⟩
  rw [hsize z hz, WithTop.coe_le_coe] at hw
  have hfloor := balanced_size_gt_one hp hL hlarge hbig
  have heq : (smallExponent p L:ℚ) * ((H:ℚ)/scale) / (p*L) =
      ((smallExponent p L:ℚ)*H/(p*L))/scale := by ring
  rw [heq, lt_div_iff₀ hd, one_mul] at hfloor
  exact (lt_of_mul_lt_mul_right (by linarith : (1:ℚ)*scale < size z*scale) hd.le)

/-- In either characteristic-divisibility case, a geometric boundary
prime supplies the sharp order at every actual prolongation of every
sufficiently large balanced cover. The cutoff is chosen downstairs. -/
theorem eventually_sharp_balanced_order {V K A : Type*} (k : Type*) [Field k]
    [CommRing V] [IsDedekindDomain V] [Algebra k V] [Algebra.EssFiniteType k V]
    [Field K] [Algebra V K] [IsFractionRing V K] [CommRing A] [Algebra A K]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
    (v : HeightOneSpectrum V) (f : A) {H : ℕ}
    (haff : ∀ a : A, algebraMap A K a ≠ 0 → 0 ≤ WithZero.log (v.valuation K (algebraMap A K a)))
    (hf : ∀ b : K, b^p ≠ algebraMap A K f) (hpole : 1 < v.valuation K (algebraMap A K f))
    (hH : WithZero.log (v.valuation K (algebraMap A K f)) = (H:ℤ)) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      ∀ {W E : Type*} [CommRing W] [IsDedekindDomain W] [Algebra V W] [Module.Finite V W]
        [Module.IsTorsionFree V W] [Field E] [Algebra K E] [Algebra V E] [IsScalarTower V K E]
        [Algebra W E] [IsFractionRing W E] [IsScalarTower V W E]
        [Algebra A E] [IsScalarTower A K E] (w : HeightOneSpectrum W) [w.asIdeal.LiesOver v.asIdeal],
      let n := smallExponent p L
      ∀ φ : FactorCover.Ring f (p*L-n) n →ₐ[A] E,
        IsGreatest (FactorCover.normalizedBranchOrder V E w ''
          (Set.range φ \ Set.range (algebraMap A E))) (↑(-((n : ℚ)*H/(p*L))) : WithTop ℚ) := by
  by_cases hdiv : p ∣ H
  · obtain ⟨h, rfl⟩ := hdiv
    have hpos : 0 < (v.valuation K (algebraMap A K f)).log := by
      simpa using (WithZero.log_lt_log one_ne_zero (zero_lt_one.trans hpole).ne').mpr hpole
    have hh : 0 < h := by
      by_contra! he
      simp [Nat.eq_zero_of_le_zero he] at hH
      omega
    obtain ⟨N,hN⟩ := eventually_greatest_geometric_wild_order k p v f hh haff hf hpole
      (by simpa only [Nat.cast_mul] using hH)
    refine ⟨N, ?_⟩
    intro L hLN hL W E _ _ _ _ _ _ _ _ _ _ _ _ _ _ w _ n φ
    have h := hN L hLN hL w φ
    convert h using 2
    push_cast
    field_simp [(show (p:ℚ) ≠ 0 by exact_mod_cast hp.out.ne_zero)]
    rfl
  · refine ⟨max 7 (H+1), ?_⟩
    intro L hLN hL W E _ _ _ _ _ _ _ _ _ _ _ _ _ _ w _ n φ
    let u := FactorCover.normalizedBranchOrder V E w
    have hold (x : K) (hx : x ≠ 0) : ∃ d : ℤ, u (algebraMap K E x) = ↑(d:ℚ) :=
      ⟨_, FactorCover.normalizedBranchOrder_restrict v w hx⟩
    have hcoeff (a : A) (ha : algebraMap A E a ≠ 0) : u (algebraMap A E a) ≤ 0 := by
      rw [IsScalarTower.algebraMap_apply A K E] at ha ⊢
      have h0 := ((algebraMap K E).injective.ne_iff' (map_zero _)).mp ha
      rw [show u = _ from rfl, FactorCover.normalizedBranchOrder_restrict v w h0,
        ← WithTop.coe_zero, WithTop.coe_le_coe]
      exact_mod_cast neg_nonpos.mpr (haff a h0)
    have hf0 := (v.valuation K).ne_zero_iff.mp (zero_lt_one.trans hpole).ne'
    have h := balanced_greatest_new_order u hold hcoeff f hp.out hL (by omega) hdiv (by omega) φ (by
      rw [IsScalarTower.algebraMap_apply A K E, show u = _ from rfl,
        FactorCover.normalizedBranchOrder_restrict v w hf0, hH]
      simp)
    simpa only [mul_neg, neg_div] using h

/-- Every genuinely new element in an actual balanced affine ring has size
strictly greater than one. The scale is the number of old discrete order
units per size unit, e.g. old degree divided by eight in the curve tower. -/
theorem eventually_balanced_size_floor {V K A : Type*} (k : Type*) [Field k]
    [CommRing V] [IsDedekindDomain V] [Algebra k V] [Algebra.EssFiniteType k V]
    [Field K] [Algebra V K] [IsFractionRing V K] [CommRing A] [Algebra A K]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
    (v : HeightOneSpectrum V) (f : A) {H : ℕ}
    (haff : ∀ a : A, algebraMap A K a ≠ 0 → 0 ≤ WithZero.log (v.valuation K (algebraMap A K a)))
    (hf : ∀ b : K, b^p ≠ algebraMap A K f) (hpole : 1 < v.valuation K (algebraMap A K f))
    (hH : WithZero.log (v.valuation K (algebraMap A K f)) = (H:ℤ))
    {scale : ℚ} (hd : 0 < scale) (hbound : 3 ≤ (H:ℚ)/scale) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      ∀ {W E : Type*} [CommRing W] [IsDedekindDomain W] [Algebra V W] [Module.Finite V W]
        [Module.IsTorsionFree V W] [Field E] [Algebra K E] [Algebra V E] [IsScalarTower V K E]
        [Algebra W E] [IsFractionRing W E] [IsScalarTower V W E]
        [Algebra A E] [IsScalarTower A K E] (w : HeightOneSpectrum W) [w.asIdeal.LiesOver v.asIdeal],
      let n := smallExponent p L
      ∀ (φ : FactorCover.Ring f (p*L-n) n →ₐ[A] E) (x : FactorCover.Ring f (p*L-n) n),
        φ x ∉ Set.range (algebraMap A E) →
        1 < -((FactorCover.normalizedBranchOrder V E w (φ x)).untopD 0)/scale := by
  obtain ⟨N,hN⟩ := eventually_sharp_balanced_order k p v f haff hf hpole hH
  refine ⟨max N 7, ?_⟩
  intro L hLN hL W E _ _ _ _ _ _ _ _ _ _ _ _ _ _ w _ n φ x hx
  let u := FactorCover.normalizedBranchOrder V E w
  let size (t : E) := -(u t).untopD 0 / scale
  have hsharp := hN L (by omega) hL w φ
  apply new_size_gt_one_of_sharp u size _ hp.out hL (by omega) hd hbound _ hsharp
    (φ x) ⟨⟨x,rfl⟩,hx⟩
  intro z hz
  have hz0 : z ≠ 0 := fun h => hz.2 ⟨0, (map_zero _).trans h.symm⟩
  obtain ⟨d, hd'⟩ := WithTop.ne_top_iff_exists.mp (u.ne_top_iff.mpr hz0)
  change u z = ↑(-(-(u z).untopD 0 / scale)*scale)
  rw [← hd']
  simp [hd.ne']

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

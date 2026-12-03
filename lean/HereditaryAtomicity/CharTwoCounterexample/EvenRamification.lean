import HereditaryAtomicity.CharTwoCounterexample.FactorBranch
import HereditaryAtomicity.CharTwoCounterexample.EvenPole
import Mathlib.RingTheory.Coprime.Lemmas
import HereditaryAtomicity.AffinePerfection.PerfectedDvrMark
import HereditaryAtomicity.CharTwoCounterexample.OrdinaryCover

/-!
# Ramification at an even pole in the factorization cover

The normalized value of the cover coordinate detects the factor L in the
ramification index. A corrected power of that coordinate has half-integral
order and detects the factor two. Both values are computed in the same branch.
-/

namespace HereditaryAtomicity.CharTwoCounterexample

private theorem denominator_dvd_index {e N : ℕ} {m : ℤ} {q : ℚ}
    (hc : IsCoprime (N : ℤ) m) (hden : (N : ℚ) * q = m)
    (hgrid : ∃ z : ℤ, q * (e : ℚ) = (z : ℚ)) : N ∣ e := by
  obtain ⟨z, hz⟩ := hgrid
  have hrat : (e : ℚ) * m = N * z := by
    linear_combination N * hz - e * hden
  have hint : (e : ℤ) * m = N * z := by exact_mod_cast hrat
  have he := hc.dvd_of_dvd_mul_right (show (N : ℤ) ∣ (e : ℤ) * m from ⟨z, hint⟩)
  exact_mod_cast he

private theorem eliminated_factor_relation {E : Type*} [CommRing E] [CharP E 2]
    {b c f : E} {L : ℕ} (hL : 2 ≤ L) (hprod : b * c = f)
    (hrel : b ^ (L - 2) + c ^ (L + 2) = 1) :
    b ^ (2 * L) = f ^ (L + 2) + b ^ (L + 2) := by
  have h := congrArg (fun y : E => b ^ (L + 2) * y) hrel
  change b ^ (L + 2) * (b ^ (L - 2) + c ^ (L + 2)) = b ^ (L + 2) * 1 at h
  rw [mul_add, ← pow_add, ← mul_pow, hprod, mul_one,
    show L + 2 + (L - 2) = 2 * L by omega] at h
  simpa only [CharTwo.sub_eq_add, add_comm] using eq_sub_of_add_eq h

/-- At a branch of the factor cover, computed in old discrete units, twice L
divides every index e that clears the denominators of branch orders. -/
theorem even_factor_dvd_of_branch_orders {E : Type*} [Field E] [CharP E 2]
    (w : AddValuation E (WithTop ℚ)) {f a b c : E} {h L e : ℕ} {z : ℤ}
    (hp : L.Prime) (hL : 3 < L) (hh : 0 < h) (hhL : h < L)
    (hprod : b * c = f) (hrel : b ^ (L - 2) + c ^ (L + 2) = 1)
    (hf : w f = (↑(-2 * (h : ℚ)) : WithTop ℚ))
    (hr : w (f - a ^ 2) = (↑((1 + 2 * z : ℤ) : ℚ) : WithTop ℚ))
    (hdom : ((L : ℚ) + 1) * (-2 * h) + ((1 + 2 * z : ℤ) : ℚ) <
      (L + 2 : ℚ) * ((L + 2 : ℚ) * (-2 * h) / (2 * L)))
    (hgrid : ∀ (x : E) (q : ℚ), w x = ↑q → ∃ j : ℤ, q * (e : ℚ) = j) :
    2 * L ∣ e := by
  have hpole : (-2 : ℚ) * h < 0 := by
    have : (0 : ℚ) < h := by exact_mod_cast hh
    linarith
  have hB := (FactorCover.factor_orders w (m := L - 2) (n := L + 2) (by omega) (by omega)
    hrel hpole (hprod ▸ hf)).1
  have hsum : ((L - 2 : ℕ) : ℚ) + ((L + 2 : ℕ) : ℚ) = 2 * (L : ℚ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ L)]
    push_cast
    ring
  rw [hsum] at hB
  push_cast at hB
  have hden : (L : ℚ) * (((L : ℚ) + 2) * (-2 * h) / (2 * L)) =
      (-(((L + 2) * h : ℕ) : ℤ) : ℚ) := by
    push_cast
    field_simp [hp.ne_zero]
  have hcop := (FactorCover.coprime_prime_pole_denominator hp hL hh hhL).symm.isCoprime.neg_right
  have hprime : L ∣ e := denominator_dvd_index hcop hden (hgrid b _ hB)
  obtain ⟨l, hl⟩ := hp.odd_of_ne_two (by omega)
  let s := l + 1
  have hn : 2 * s + 1 = L + 2 := by dsimp [s]; omega
  have hs : 2 * s = L + 1 := by omega
  have hrel' := eliminated_factor_relation (by omega : 2 ≤ L) hprod hrel
  rw [← hn] at hrel'
  have hB' : w b = (↑(((L : ℚ) + 2) * (-2 * h) / (2 * L)) : WithTop ℚ) := hB
  have hdom' : ((2 * s : ℕ) : ℚ) * (-2 * h) + ((1 + 2 * z : ℤ) : ℚ) <
      ((2 * s + 1 : ℕ) : ℚ) * (((L : ℚ) + 2) * (-2 * h) / (2 * L)) := by
    rw [hn, hs]
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hdom
  have hd := corrected_generator_order w hrel' hf hr hB' hdom'
  let num : ℤ := ((2 * s : ℕ) : ℤ) * (-2 * (h : ℤ)) + (1 + 2 * z)
  have hc₂ : IsCoprime (2 : ℤ) num := by
    refine ⟨((2 * s : ℕ) : ℤ) * h - z, 1, ?_⟩
    dsimp [num]
    ring
  have hden₂ : (2 : ℚ) * ((((2 * s : ℕ) : ℚ) * (-2 * h) + ((1 + 2 * z : ℤ) : ℚ)) / 2) = num := by
    dsimp [num]
    push_cast
    ring
  have htwo : 2 ∣ e := denominator_dvd_index (N := 2) hc₂ hden₂
    (hgrid _ _ hd)
  exact (Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))).mul_dvd_of_dvd_of_dvd htwo hprime

/-- The square approximation and all lower bounds on L can be fixed downstairs
before choosing a prime degree or any branch of the extension. -/
theorem exists_even_factor_cutoff {k K : Type*} [Field k] [PerfectField k] [Field K]
    [Algebra k K] [ExpChar k 2] [ExpChar K 2] [Algebra.EssFiniteType k K]
    (htr : Algebra.trdeg k K = 1) (v : AddValuation K (WithTop ℤ))
    {π f : K} (hπ : v π = 1) (hf : f ∉ CharP.pthPowers K 2)
    {h : ℕ} (hh : 0 < h) (hpole : v f = (↑(-2 * (h : ℤ)) : WithTop ℤ)) :
    ∃ (a : K) (z : ℤ) (N : ℕ),
      v (f - a ^ 2) = (↑(1 + 2 * z : ℤ) : WithTop ℤ) ∧
      ∀ L : ℕ, N ≤ L → 3 < L ∧ h < L ∧
        ((L : ℚ) + 1) * (-2 * h) + ((1 + 2 * z : ℤ) : ℚ) <
          (L + 2 : ℚ) * ((L + 2 : ℚ) * (-2 * h) / (2 * L)) := by
  have hold : v f = (↑(2 * -(h : ℤ)) : WithTop ℤ) := by simpa only [mul_neg, neg_mul] using hpole
  obtain ⟨a, z, hr, _⟩ := exists_odd_order_square_remainder htr v hπ hf hold
  have hneg : (-2 : ℚ) * h < 0 := by
    have : (0 : ℚ) < h := by exact_mod_cast hh
    linarith
  obtain ⟨N, hN⟩ := eventually_correction_dominates hneg ((1 + 2 * z : ℤ) : ℚ)
  exact ⟨a, z, max N (max 4 (h + 1)), hr, fun L hL =>
    ⟨by omega, by omega, hN L (by omega)⟩⟩

end HereditaryAtomicity.CharTwoCounterexample

noncomputable section

namespace HereditaryAtomicity.CharTwoCounterexample.EvenRamification

open IsDedekindDomain
open AffinePerfection (integerAdditiveOrder)
open scoped WithZero

private theorem integerAdditiveOrder_of_ne_zero {F : Type*} [Field F]
    (v : Valuation F ℤᵐ⁰) {x : F} (hx : x ≠ 0) :
    integerAdditiveOrder v x = ((-WithZero.log (v x) : ℤ) : WithTop ℤ) := by
  classical
  change (if x = 0 then ⊤ else ((-WithZero.log (v x) : ℤ) : WithTop ℤ)) = _
  simp [hx]

/-- The normalized old discrete order admits a parameter of order one. -/
theorem exists_order_one {A : Type*} [CommRing A] [IsDedekindDomain A] (K : Type*)
    [Field K] [Algebra A K] [IsFractionRing A K] (v : HeightOneSpectrum A) :
    ∃ π : K, integerAdditiveOrder (v.valuation K) π = 1 := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hne : π ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (by simpa only [Valuation.map_zero] using hπ.symm)
  exact ⟨π, by simp [integerAdditiveOrder_of_ne_zero _ hne, hπ]⟩

/-- At a prime above a finite extension of Dedekind domains, the
upstairs valuation in old units extends the old order, and multiplication
by the ramification index takes every finite order to an integer. -/
theorem exists_normalized_branch_order {A K L B : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Module.Finite A B] [Field K] [Field L] [Algebra K L]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
    [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal] :
    ∃ W : AddValuation L (WithTop ℚ),
      (∀ (x : K) (z : ℤ), integerAdditiveOrder (v.valuation K) x = (z : WithTop ℤ) →
        W (algebraMap K L x) = ((z : ℚ) : WithTop ℚ)) ∧
      (∀ (y : L) (q : ℚ), W y = (q : WithTop ℚ) →
        ∃ z : ℤ, q * (w.asIdeal.ramificationIdx A : ℚ) = z) := by
  refine ⟨FactorCover.normalizedBranchOrder A L w, ?_, FactorCover.normalizedBranchOrder_grid w⟩
  intro x z hx
  have hx' : x ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hx
    exact WithTop.coe_ne_top hx.symm
  rw [integerAdditiveOrder_of_ne_zero _ hx', WithTop.coe_inj] at hx
  rw [FactorCover.normalizedBranchOrder_restrict v w hx', hx]

universe u v

/-- For every sufficiently large prime L, each actual height-one branch of a
finite extension containing the factor coordinates has index divisible by 2L.
The cutoff depends only on the input function and old place. -/
theorem eventually_dvd_ramificationIdx_of_even_factor
    {k K A : Type*} [Field k] [PerfectField k] [Field K] [Algebra k K]
    [ExpChar k 2] [ExpChar K 2] [Algebra.EssFiniteType k K]
    [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]
    (htr : Algebra.trdeg k K = 1) (v₀ : HeightOneSpectrum A)
    {f : K} (hf : f ∉ CharP.pthPowers K 2) {h : ℕ} (hh : 0 < h)
    (hpole : integerAdditiveOrder (v₀.valuation K) f = (↑(-2 * (h : ℤ)) : WithTop ℤ)) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      ∀ {B : Type u} {E : Type v} [CommRing B] [IsDedekindDomain B] [Algebra A B]
        [Module.IsTorsionFree A B] [Module.Finite A B] [Field E] [CharP E 2] [Algebra K E]
        [Algebra A E] [IsScalarTower A K E] [Algebra B E] [IsFractionRing B E]
        [IsScalarTower A B E] (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v₀.asIdeal]
        (b c : E), b * c = algebraMap K E f → b ^ (L - 2) + c ^ (L + 2) = 1 →
          2 * L ∣ w.asIdeal.ramificationIdx A := by
  obtain ⟨π, hπ⟩ := exists_order_one K v₀
  obtain ⟨a, z, N, hr, hcut⟩ :=
    exists_even_factor_cutoff htr (integerAdditiveOrder (v₀.valuation K)) hπ hf hh hpole
  refine ⟨N, ?_⟩
  intro L hLN hp B E _ _ _ _ _ _ _ _ _ _ _ _ _ w _ b c hprod hrel
  obtain ⟨W, hrestrict, hgrid⟩ := exists_normalized_branch_order (K := K) (L := E) v₀ w
  have hprofile : W (algebraMap K E f) = (↑(-2 * (h : ℚ)) : WithTop ℚ) := by
    simpa only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast] using
      hrestrict f _ hpole
  have hrem : W (algebraMap K E f - algebraMap K E a ^ 2) =
      (↑((1 + 2 * z : ℤ) : ℚ) : WithTop ℚ) := by
    simpa only [map_sub, map_pow] using hrestrict (f - a ^ 2) _ hr
  obtain ⟨hL, hhL, hdom⟩ := hcut L hLN
  exact even_factor_dvd_of_branch_orders W hp hL hh hhL hprod hrel hprofile hrem hdom hgrid

end HereditaryAtomicity.CharTwoCounterexample.EvenRamification

namespace HereditaryAtomicity.CharTwoCounterexample.FactorCover

open scoped TensorProduct

/-- The affine factor cover embeds in its scalar extension along an injection
of coefficient rings, since its signed basis makes the affine cover flat. -/
theorem isDomain_of_generic_factor_cover
    {R K : Type*} [CommRing R] [Nontrivial R] [Field K] [Algebra R K]
    (hRK : Function.Injective (algebraMap R K)) (f : R) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) [IsDomain (Ring (algebraMap R K f) m n)] :
    IsDomain (Ring f m n) := by
  let : Module.Free R (Ring f m n) := (free_and_finrank f hm hn).1
  let ι : Ring f m n →ₐ[R] K ⊗[R] Ring f m n := Algebra.TensorProduct.includeRight
  have hι : Function.Injective ι := Algebra.TensorProduct.includeRight_injective hRK
  let ψ := (baseChangeEquiv K f m n).toRingEquiv.toRingHom.comp ι.toRingHom
  have hψ : Function.Injective ψ := (baseChangeEquiv K f m n).injective.comp hι
  exact hψ.isDomain ψ

end HereditaryAtomicity.CharTwoCounterexample.FactorCover

namespace HereditaryAtomicity.CharTwoCounterexample.EvenRamification

open IsDedekindDomain
open AffinePerfection (integerAdditiveOrder)

/-- In a one-variable function field over perfect characteristic-two constants,
a nonsquare with an even pole order has a factorization cover of full degree for
every sufficiently large prime L. Its generic algebra is a field, and the unique
place above the old pole has ramification index 2L and residue degree one. -/
theorem exists_even_full_degree_branch
    {k K A Ω : Type*} [Field k] [PerfectField k] [Field K] [Algebra k K]
    [CharP k 2] [CharP K 2] [Algebra.EssFiniteType k K]
    [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (htr : Algebra.trdeg k K = 1) (v : HeightOneSpectrum A)
    {f : K} (hf : f ∉ CharP.pthPowers K 2) {h : ℕ} (hh : 0 < h)
    (hpole : integerAdditiveOrder (v.valuation K) f = (↑(-2 * (h : ℤ)) : WithTop ℤ)) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = 2 * L ∧
        Nonempty (FactorCover.Ring f (L - 2) (L + 2) ≃ₐ[K] E) ∧
        (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
         ∃ w : HeightOneSpectrum (integralClosure A E), w.asIdeal.LiesOver v.asIdeal ∧
           w.asIdeal.ramificationIdx A = 2 * L ∧ w.asIdeal.inertiaDeg A = 1 ∧
           ∀ p ∈ v.asIdeal.primesOver (integralClosure A E), p = w.asIdeal) := by
  obtain ⟨N, hcut⟩ := eventually_dvd_ramificationIdx_of_even_factor htr v hf hh hpole
  refine ⟨max 4 N, ?_⟩
  intro L hLN hp
  have hL : 3 < L := by omega
  have hodd := hp.odd_of_ne_two (by omega)
  have hm : Odd (L - 2) := by obtain ⟨j, hj⟩ := hodd; exact ⟨j - 1, by omega⟩
  have hn : Odd (L + 2) := by obtain ⟨j, hj⟩ := hodd; exact ⟨j + 1, by omega⟩
  have hfne : f ≠ 0 := by rintro rfl; exact hf (Subfield.zero_mem _)
  have hsum : (L - 2) + (L + 2) = 2 * L := by omega
  rw [← hsum]
  apply FactorCover.exists_branch_of_indices v hm hn hfne
  intro E _ _ b c hprod hrel
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq' rfl
  let : CharP E 2 := charP_of_injective_algebraMap (algebraMap K E).injective 2
  intro w hw
  let := hw
  obtain ⟨hded, hfinite, hflat, hfrac, _⟩ := FactorCover.integralClosure_finiteFlat_degree A K E
  let : IsDedekindDomain (integralClosure A E) := hded
  let : Module.Finite A (integralClosure A E) := hfinite
  let : Module.Flat A (integralClosure A E) := hflat
  let : IsFractionRing (integralClosure A E) E := hfrac
  let : FaithfulSMul A E := by
    apply (faithfulSMul_iff_algebraMap_injective ..).mpr
    rw [IsScalarTower.algebraMap_eq A K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective A K)
  let : Module.IsTorsionFree A (integralClosure A E) := IsIntegralClosure.isTorsionFree A E
  rw [hsum]
  exact hcut L (by omega) hp w b c hprod hrel

/-- The actual affine quotient is an integral domain for all sufficiently large
prime choices when the generic input has a nonsquare even pole. -/
theorem eventually_isDomain_affine_factor_cover
    {k K A R : Type*} [Field k] [PerfectField k] [Field K] [Algebra k K]
    [CharP k 2] [CharP K 2] [Algebra.EssFiniteType k K]
    [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]
    [CommRing R] [Nontrivial R] [Algebra R K]
    (hRK : Function.Injective (algebraMap R K)) (htr : Algebra.trdeg k K = 1)
    (v : HeightOneSpectrum A) (f : R) (hf : algebraMap R K f ∉ CharP.pthPowers K 2)
    {h : ℕ} (hh : 0 < h)
    (hpole : integerAdditiveOrder (v.valuation K) (algebraMap R K f) =
      (↑(-2 * (h : ℤ)) : WithTop ℤ)) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime → IsDomain (FactorCover.Ring f (L - 2) (L + 2)) := by
  obtain ⟨N, hcut⟩ := exists_even_full_degree_branch (Ω := AlgebraicClosure K) htr v hf hh hpole
  refine ⟨max 4 N, ?_⟩
  intro L hL hp
  obtain ⟨E, _, _, ⟨equiv⟩, _⟩ := hcut L (by omega) hp
  let : IsDomain (FactorCover.Ring (algebraMap R K f) (L - 2) (L + 2)) :=
    equiv.injective.isDomain equiv.toRingEquiv.toRingHom
  exact FactorCover.isDomain_of_generic_factor_cover hRK f (by omega) (by omega)

end HereditaryAtomicity.CharTwoCounterexample.EvenRamification

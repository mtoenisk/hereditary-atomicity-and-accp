import HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryExcess
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointExponent
import HereditaryAtomicity.PrimeCounterexample.OrdinaryLocalDescent

/-!
# Small divisors in an ordinary mixed stage

The signed basis and the weighted affine norm force the residual polynomial
to be constant. An affine divisor of the ratio bounds the extracted power.
All sizes are normalized in the common polynomial seed.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryExcess

open AffinePerfection MixedHeightOne MixedPrincipalSize MixedAffineFormula MixedDivisorDegree
open OrdinaryPresentation OrdinaryBasisSize Polynomial

open scoped Polynomial WithZero

noncomputable section

attribute [local instance] FractionRing.liftAlgebra

variable {ι k A : Type*} [Field k] [Finite ι] [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]
variable (e w : A) (F : A[X]) {m n R : ℕ}

local notation "B" => OrdinaryPresentation.Ring e w F m n
local notation "x" => endpoint e w F m n
local notation "y" => ratio e w F m n
local notation "L" => size (ι := ι) (k := k)

variable [IsDomain (Ring e w F m n)] [IsIntegrallyClosed (Ring e w F m n)]
    [FaithfulSMul A (Ring e w F m n)] [Module.Finite A (Ring e w F m n)]
    [IsScalarTower (Seed ι k) A (Ring e w F m n)]
    [Module.Finite (Seed ι k) (Ring e w F m n)] [FaithfulSMul (Seed ι k) (Ring e w F m n)]
    [Algebra.IsSeparable (FractionRing A) (FractionRing (Ring e w F m n))]

/-- Below the new endpoint size every divisor is an old divisor times a
bounded power of the ratio. The boundary valuation is expressed in seed
units by one positive scale for the entire new affine stage. -/
theorem small_ordinary_divisor_descends (he : e ≠ 0) (hm : 0 < m) (hF : F.natDegree < n)
    (v : Valuation B ℤᵐ⁰) (hv : PoleClasses (A := A) v x y m n) (γ : ℝ) (hγ : 0 < γ)
    (hsize : ∀ z : B, z ≠ 0 → L B z = γ * (v z).log)
    (hratio : ((m+n : ℕ) : ℝ) * L B y = (m : ℝ) * L A e)
    {f : A} {g : B} (hf : f ≠ 0) (hg : g ∣ algebraMap A B f) (hsmall : L B g < L B x)
    (hM : 2*m*R ≤ m+n) (hgrowth : 2*L A f < m*L A e)
    (hred : ∀ P : HeightOnePoint A, f ∈ P.1.asIdeal → (P.1.asIdeal.map (algebraMap A B)).IsRadical)
    (hR : ∀ P : HeightOnePoint A, f ∈ P.1.asIdeal → affineOrder A P f ≤ R) :
    ∃ (b : A) (a : ℕ), b ∣ f ∧ a ≤ R ∧ g = y^a * algebraMap A B b := by
  classical
  have hn : 0 < n := (Nat.zero_le _).trans_lt hF
  have hinj := FaithfulSMul.algebraMap_injective A B
  have hfB := (map_ne_zero_iff _ hinj).mpr hf
  have hg' := ne_zero_of_dvd_ne_zero hfB hg
  have hx : x ≠ 0 := fun h => hv.x_ne (by rw [h, map_zero])
  have hy : y ≠ 0 := fun h => hv.y_ne (by rw [h, map_zero])
  have ha (a : A) (ha : a ≠ 0) : L A a = γ * (v (algebraMap A B a)).log := by
    rw [← MixedSizeTower.size_algebraMap (ι := ι) (k := k) A B a ha]
    exact hsize _ ((map_ne_zero_iff _ hinj).mpr ha)
  have hlog (z : B) (hz : z ≠ 0) : 0 ≤ (v z).log := by
    have h := (length (ι := ι) (k := k) B).nonneg z hz
    change 0 ≤ L B z at h
    rw [hsize z hz] at h
    exact_mod_cast (nonneg_of_mul_nonneg_right h hγ)
  have hcut : (v g).log < (v x).log := by
    rw [hsize _ hg', hsize _ hx] at hsmall
    exact_mod_cast (mul_lt_mul_iff_right₀ hγ).mp hsmall
  obtain ⟨a,q,hc,hd,hform⟩ := exists_ratio_polynomial_of_small_pole e w F he hm hF v hv
    (fun a h => hlog _ ((map_ne_zero_iff _ hinj).mpr h)) (hlog x hx) hg' hcut
  have hdeg : q.natDegree ≤ n := (Nat.le_add_left ..).trans hd
  have hdiv := dvd_of_mul_left_dvd (hform ▸ hg)
  have hqz := ne_zero_of_dvd_ne_zero hfB hdiv
  have hq : q ≠ 0 := fun h => hc (by simp [h])
  obtain ⟨s, hs, hsum⟩ := protected_norm_bound (ι := ι) (k := k) x y e w F hm hn
    (adjoin_coordinates ..) (mul_coordinates ..) (coordinate_equation ..) hf hred hR q hc hdiv
  have hdim : Module.finrank (FractionRing A) (FractionRing B) = m+n := by
    rw [IsFractionRing.finrank_eq A (FractionRing A) B (FractionRing B),
      Module.finrank_eq_card_basis (signedBasis e w F he hm hF), Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  rw [hdim] at hsum
  have hterm (j : ℕ) (hj : q.coeff j ≠ 0) :
      L A (q.coeff j) + j * L B y ≤ L B (aeval y q) := by
    have h := coeff_pole_le_aeval_ratio hm hv q hdeg hj
    have h' : ((v (algebraMap A B (q.coeff j))).log : ℝ) + j * ((v y).log : ℝ) ≤ (v (aeval y q)).log := by
      exact_mod_cast h
    rw [ha _ hj, hsize _ hy, hsize _ hqz]
    linarith only [mul_le_mul_of_nonneg_left h' hγ.le]
  have hconstant := hterm 0 hc
  simp only [Nat.cast_zero, zero_mul, add_zero] at hconstant
  have hlead := hterm q.natDegree (by simpa only [coeff_natDegree] using leadingCoeff_ne_zero.mpr hq)
  rw [coeff_natDegree] at hlead
  have hfy : 0 < L B y := by
    have hfsize : 0 ≤ L A f := (length (ι := ι) (k := k) A).nonneg f hf
    have hpos : 0 < ((m+n : ℕ) : ℝ) * L B y := by linarith only [hratio, hgrowth, hfsize]
    exact pos_of_mul_pos_right hpos (Nat.cast_nonneg _)
  have hlower : (q.natDegree : ℝ)*(m*L A e) ≤ ((m+n : ℕ) : ℝ)*(L B (aeval y q)-s) := calc
    _ = ((m+n : ℕ) : ℝ)*(q.natDegree*L B y) := by rw [← hratio]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hlead, hs]) (Nat.cast_nonneg _)
  have hnat := top_degree_eq_zero_of_ordinary_norm_bounds hM hgrowth
    (show s ≤ L B (aeval y q) by linarith [mul_nonneg (Nat.cast_nonneg q.natDegree : 0 ≤ (q.natDegree : ℝ)) hfy.le])
    hconstant hsum hlower
  have hval : aeval y q = algebraMap A B (q.coeff 0) :=
    (congrArg (aeval y) (eq_C_of_natDegree_eq_zero hnat)).trans (aeval_C ..)
  rw [hval] at hdiv hform
  have hnu : ¬ IsUnit y := fun h => hfy.ne' ((length (ι := ι) (k := k) B).map_unit y h)
  refine ⟨q.coeff 0, a, CharTwoCounterexample.SmallDivisorDescent.dvd_of_dvd_in_integral_extension hdiv, ?_, hform⟩
  exact IdealEndpointGap.exponent_le_of_marked_fibres hf hy hnu
    (fun P hP => IdealEndpointSheetLocalization.localized_radical P B (hred P hP)) hR
    (dvd_of_mul_right_dvd (hform ▸ hg))

end
end HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryExcess

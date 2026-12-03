import HereditaryAtomicity.PrimeCounterexample.OrdinaryNormExcess
import HereditaryAtomicity.AffinePerfection.DegreeInfinity
import HereditaryAtomicity.ThirdParty.RiemannRoch.Place

/-!
# Field norms at the single boundary divisor

The seed hyperplane valuation is the normalized adic valuation of its DVR.
When there is one prime above a boundary, its residue degree is the multiplier
in the logarithm of the field norm, also for inseparable residue extensions.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedInfinityNorm

open AffinePerfection IsDedekindDomain
open CharTwoCounterexample.SmallDivisorDescent
open Valuation.IsRankOneDiscrete
open scoped WithZero nonZeroDivisors

noncomputable section

variable {K : Type*} [Field K]

private theorem eq_of_surjective_of_same_subring (v w : Valuation K ℤᵐ⁰)
    [v.IsRankOneDiscrete] [w.IsRankOneDiscrete] (hv : Function.Surjective v)
    (hw : Function.Surjective w) (h : v.valuationSubring = w.valuationSubring) : v = w := by
  have he := (Valuation.isEquiv_iff_valuationSubring v w).mpr h
  let a := valueGroup₀_equiv_withZeroMulInt v
  let b := valueGroup₀_equiv_withZeroMulInt w
  have H : a = he.orderMonoidIso.trans b := FunctionField.orderMonoidIso_withZeroMulInt_unique _ _
  ext x
  calc
    v x = a (v.restrict x) := (valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective hv x).symm
    _ = b (w.restrict x) := by rw [H]; exact congrArg b (he.orderMonoidIso_spec x)
    _ = w x := valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective hw x

variable (ι k : Type*) [Field k] [Nonempty ι]
variable [Algebra (MvPolynomial ι k) K] [IsFractionRing (MvPolynomial ι k) K]

/-- The hyperplane at infinity has value group all of the integers. -/
theorem degreeInfinity_surjective : Function.Surjective (degreeInfinity ι k (K := K)) := by
  classical
  obtain ⟨j⟩ := ‹Nonempty ι›
  let t := algebraMap (MvPolynomial ι k) K (MvPolynomial.X j)
  have ht : degreeInfinity ι k t = WithZero.exp (1 : ℤ) := by
    rw [degreeInfinity, Valuation.extendToLocalization_apply_map_apply,
      polynomialDegreeValuation_apply_of_ne_zero ι k (MvPolynomial.X_ne_zero j),
      MvPolynomial.totalDegree_X, Nat.cast_one]
  intro x
  rcases GroupWithZero.eq_zero_or_unit x with (rfl | ⟨u, rfl⟩)
  · exact ⟨0, map_zero _⟩
  · refine ⟨t ^ WithZero.log (u : ℤᵐ⁰), ?_⟩
    simp [ht, ← WithZero.exp_zsmul, WithZero.exp_log]

abbrev BoundaryBase := (degreeInfinity ι k (K := K)).valuationSubring

instance : IsDiscreteValuationRing (BoundaryBase ι k (K := K)) :=
  degreeInfinity_isDiscreteValuationRing ι k

/-- The normalized height-one valuation of the seed boundary agrees exactly
with total degree on the polynomial coordinate ring. -/
theorem boundary_valuation_eq_degreeInfinity :
    (IsDiscreteValuationRing.maximalIdeal (BoundaryBase ι k (K := K))).valuation K =
      degreeInfinity ι k (K := K) := by
  let V := BoundaryBase ι k (K := K)
  let P := IsDiscreteValuationRing.maximalIdeal V
  have : (degreeInfinity ι k (K := K)).IsNontrivial := degreeInfinity_isNontrivial ι k
  apply eq_of_surjective_of_same_subring _ _ (P.valuation_surjective K) (degreeInfinity_surjective ι k)
  apply ValuationSubring.toSubring_injective
  rw [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring]
  ext x
  exact ⟨fun ⟨a, _, ha⟩ => ha ▸ a.property, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩

section Norm

variable {V W L : Type*} [CommRing V] [IsDedekindDomain V] [CommRing W] [IsDedekindDomain W]
    [Algebra V W] [Module.Finite V W] [FaithfulSMul V W] [Field L] [Algebra V K]
    [IsFractionRing V K] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra V L] [Algebra W L] [IsScalarTower V K L] [IsScalarTower V W L]
    [IsFractionRing W L] [IsIntegralClosure W V L]

attribute [local instance] FractionRing.liftAlgebra

/-- Under a unique prolongation of a finite prime, the logarithmic order of
the field norm is its residue degree times the order upstairs, for any
element of the fraction field, including functions with a pole. -/
theorem log_norm_of_unique (P : HeightOneSpectrum V) (Q : P.asIdeal.primesOver W)
    (hunique : ∀ q : P.asIdeal.primesOver W, q = Q) (x : L) (hx : x ≠ 0) :
    ((P.valuation K) (Algebra.norm K x)).log =
      Q.val.inertiaDeg V * (((above P Q).valuation L) x).log := by
  classical
  have : Algebra.IsSeparable (FractionRing V) (FractionRing W) := by
    refine Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv V K).symm.toRingEquiv
      (FractionRing.algEquiv W L).symm.toRingEquiv ?_
    ext a
    exact IsFractionRing.algEquiv_commutes (FractionRing.algEquiv V K).symm
      (FractionRing.algEquiv W L).symm a
  have hring (z : W) (hz : z ≠ 0) :
      (P.valuation K (Algebra.norm K (algebraMap W L z))).log =
        Q.val.inertiaDeg V * ((above P Q).valuation L (algebraMap W L z)).log := by
    have h := OrdinaryNormExcess.ord_intNorm_eq_fibreOrder (B := W) P z hz
    have hs : (Finset.univ : Finset (P.asIdeal.primesOver W)) = {Q} := by
      ext q
      simp [hunique q]
    rw [fibreOrder, hs, Finset.sum_singleton] at h
    rw [← Algebra.algebraMap_intNorm (A := V) (K := K) (B := W) (L := L),
      P.valuation_of_algebraMap, (above P Q).valuation_of_algebraMap]
    dsimp [ord] at h
    linarith
  obtain ⟨a,b,hb,hx'⟩ := IsFractionRing.div_surjective W x
  have ha : a ≠ 0 := fun h => hx (by simpa [h] using hx'.symm)
  have hb0 := nonZeroDivisors.ne_zero hb
  have nz (z : W) (hz : z ≠ 0) : algebraMap W L z ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W L)).mpr hz
  have norm_div (y t : L) : Algebra.norm K (y/t) = Algebra.norm K y / Algebra.norm K t := by
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, div_eq_mul_inv]
  rw [← hx', norm_div, map_div₀, map_div₀,
    WithZero.log_div ((P.valuation K).ne_zero_iff.mpr (Algebra.norm_ne_zero_iff.mpr (nz a ha)))
      ((P.valuation K).ne_zero_iff.mpr (Algebra.norm_ne_zero_iff.mpr (nz b hb0))),
    WithZero.log_div (((above P Q).valuation L).ne_zero_iff.mpr (nz a ha))
      (((above P Q).valuation L).ne_zero_iff.mpr (nz b hb0)), hring a ha, hring b hb0, mul_sub]

omit [FaithfulSMul V W] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure W V L] in
/-- The unique boundary divisor satisfies the full degree identity even for
an inseparable residue extension. -/
theorem ramification_mul_inertia_of_unique [Module.Flat V W]
    (P : HeightOneSpectrum V) (Q : P.asIdeal.primesOver W)
    (hunique : ∀ q : P.asIdeal.primesOver W, q = Q) :
    Q.val.ramificationIdx V * Q.val.inertiaDeg V = Module.finrank K L := by
  classical
  have hs : (Finset.univ : Finset (P.asIdeal.primesOver W)) = {Q} := by
    ext q
    simp [hunique q]
  have h := Ideal.sum_ramification_inertia_eq_finrank P.asIdeal W
  rw [hs, Finset.sum_singleton] at h
  exact h.trans (IsFractionRing.finrank_eq V K W L).symm

end Norm
end
end HereditaryAtomicity.PrimeCounterexample.MixedInfinityNorm

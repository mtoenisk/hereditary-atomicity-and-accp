import HereditaryAtomicity.PrimeCounterexample.IdealEndpointProtectedNorm
import HereditaryAtomicity.PrimeCounterexample.MixedHeightOne

/-! # Localized orders for the actual affine norm

At a height-one prime, the finite normal stage becomes a semilocal
Dedekind ring. Its sheet sum computes the order of the global norm with
the same degree as the original field extension.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open AffinePerfection Polynomial IsDedekindDomain CharTwoCounterexample.SmallDivisorDescent OrdinaryResidueFactors
open MixedHeightOne
open scoped Polynomial nonZeroDivisors WithZero

attribute [local instance] FractionRing.liftAlgebra
variable {A B : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra A B] [Module.Finite A B]
    [FaithfulSMul A B] [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

omit [IsIntegrallyClosed A] [IsNoetherianRing A] [IsIntegrallyClosed B] [Module.Finite A B]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)] in
/-- The local degree of the finite stage is its global generic degree. -/
theorem local_finrank_eq_fraction (P : HeightOnePoint A) :
    Module.finrank (Base P) (Stage P B) = Module.finrank (FractionRing A) (FractionRing B) := by
  rw [IsFractionRing.finrank_eq A (FractionRing A) B (FractionRing B)]
  rw [IsLocalization.finrank_eq (Base P) P.1.asIdeal.primeCompl P.1.asIdeal.primeCompl_le_nonZeroDivisors]
  exact IsLocalizedModule.finrank_eq P.1.asIdeal.primeCompl (IsScalarTower.toAlgHom A B (Stage P B)).toLinearMap
    P.1.asIdeal.primeCompl_le_nonZeroDivisors

/-- The global affine orders of the constant coefficient and of the norm
are compared using the actual sheet tests after localizing at P. -/
theorem marked_affine_norm_order (P : HeightOnePoint A) (y : B) {m n R : ℕ}
    (hrad : ((closedPoint P).asIdeal.map (algebraMap (Base P) (Stage P B))).IsRadical)
    (hNZ : ∀ Q : Fibre P B, algebraMap (Stage P B) Q.val.ResidueField (algebraMap B (Stage P B) y) ≠ 0 →
      n ≤ (residuePolynomial (closedPoint P) Q (algebraMap B (Stage P B) y)).natDegree)
    (hZ : ∀ s : Finset (Fibre P B), (∀ Q ∈ s,
      algebraMap (Stage P B) Q.val.ResidueField (algebraMap B (Stage P B) y) = 0) →
        ∑ Q ∈ s, Q.val.inertiaDeg (Base P) ≤ m)
    {f : A} (hf : f ≠ 0) (hR : ord (closedPoint P) (algebraMap A (Base P) f) ≤ R) (q : A[X])
    (hc : q.coeff 0 ≠ 0) (hn : q.natDegree < n) (hd : aeval y q ∣ algebraMap A B f) :
    ∃ s₀ : ℝ, s₀ ≤ ord (closedPoint P) (algebraMap A (Base P) q.leadingCoeff) ∧
      (ord (closedPoint P) (algebraMap A (Base P) (Algebra.intNorm A B (aeval y q))) : ℝ) -
        Module.finrank (FractionRing A) (FractionRing B) * s₀ ≤
        (m : ℝ)*R*((ord (closedPoint P) (algebraMap A (Base P) (q.coeff 0)) : ℝ)-s₀) := by
  let a := algebraMap A (Base P)
  let b := algebraMap B (Stage P B)
  have ha := IsLocalization.injective (Base P) P.1.asIdeal.primeCompl_le_nonZeroDivisors
  have hq0 : q ≠ 0 := fun h => hc (by simp [h])
  have hL : q.coeff q.natDegree ≠ 0 := by simpa only [coeff_natDegree] using leadingCoeff_ne_zero.mpr hq0
  have hsub : (Polynomial.aeval (b y) (q.map a) : Stage P B) = b (aeval y q) := by
    rw [aeval_map_algebraMap]
    exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom A B (Stage P B)) y q
  have hdiv : Polynomial.aeval (b y) (q.map a) ∣ algebraMap (Base P) (Stage P B) (a f) := by
    rw [hsub]
    simpa only [a, b, ← IsScalarTower.algebraMap_apply] using map_dvd b hd
  let : Module.IsTorsionFree (Base P) (Stage P B) := by infer_instance
  let : Module.Free (Base P) (Stage P B) := inferInstance
  obtain ⟨c,_,hmin,_,hmax⟩ := protected_fibre_excess (closedPoint P) (b y) hrad hNZ hZ
    ((map_ne_zero_iff _ ha).mpr hf) (q.map a) (natDegree_map_le.trans_lt hn)
    (by rw [coeff_map]; exact (map_ne_zero_iff _ ha).mpr hc) hdiv hR
  have hl := hmin q.natDegree (by rw [coeff_map]; exact (map_ne_zero_iff _ ha).mpr hL)
  rw [coeff_map, coeff_natDegree] at hl
  have hz := ne_zero_of_dvd_ne_zero ((map_ne_zero_iff (algebraMap A B)
    (FaithfulSMul.algebraMap_injective A B)).mpr hf) hd
  rw [hsub, ← globalNorm_order_eq_fibreOrder P B _ hz, local_finrank_eq_fraction (B := B) P, coeff_map] at hmax
  refine ⟨(ord (closedPoint P) c : ℝ), by exact_mod_cast hl, ?_⟩
  exact_mod_cast hmax

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

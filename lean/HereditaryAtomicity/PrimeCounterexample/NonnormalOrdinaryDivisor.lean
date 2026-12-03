import HereditaryAtomicity.PrimeCounterexample.OrdinaryDivisor
import HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation

/-! # Small divisors on the nonnormal ordinary order

The coefficient of the empty signed power retracts the scalar algebra.
It recovers the divisor of the dividend in the singular old order after
the closed-point norm estimates remove the higher coefficients.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial OrdinaryPresentation
open scoped Polynomial

/-- The constant signed coefficient is a scalar-linear retraction that
exists over the actual nonnormal affine input. -/
theorem exists_ordinary_constant_projection {A : Type*} [CommRing A] [IsDomain A]
    (e w : A) (F : A[X]) {m n : ℕ} (he : e≠0) (hm : 0<m) (hF : F.natDegree<n) :
    ∃ l : Ring e w F m n →ₗ[A] A, l 1=1 := by
  classical
  let b := signedBasis e w F he hm hF
  let j : Fin (n+1) ⊕ Fin (m-1) := Sum.inl 0
  have hj : b j=1 := by simp [b,j,signedBasis,signedPowers]
  refine ⟨b.coord j,?_⟩
  rw [← hj]
  change b.repr (b j) j=1
  simp

/-- A scalar factor of the scalar dividend descends to the raw order
itself through the retraction, even when the raw order is singular. -/
theorem dvd_of_linear_retraction {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (l : B →ₗ[A] A) (hl : l 1=1) {a f : A}
    (hd : algebraMap A B a ∣ algebraMap A B f) : a ∣ f := by
  obtain ⟨x,hx⟩ := hd
  refine ⟨l x,?_⟩
  calc
    f = l (f • (1:B)) := by rw [map_smul,hl,smul_eq_mul,mul_one]
    _ = l (a • x) := congrArg l (by simpa only [Algebra.smul_def,mul_one] using hx)
    _ = a*l x := l.map_smul a x

/-- The same projection contracts the realized raw ordinary order in the
old fraction field. This allows arbitrary coefficient polynomials and a
singular old affine order. -/
theorem signed_ordinary_contracts {A K E : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [Field E] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    (e w : A) (F : A[X]) {m n : ℕ} (he : e≠0) (hm : 0<m) (hF : F.natDegree<n)
    (R : Subalgebra A E) (φ : Ring e w F m n ≃ₐ[A] R) (z : K) :
    algebraMap K E z ∈ R ↔ z ∈ (algebraMap A K).range := by
  obtain ⟨l,hl⟩ := exists_ordinary_constant_projection e w F he hm hF
  let L := l.comp φ.symm.toLinearMap
  have hL : L 1=1 := by simpa only [L,LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,map_one] using hl
  constructor
  · intro hz
    obtain ⟨u,v,hv,huv⟩ := IsFractionRing.div_surjective A z
    have hv' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hv
    have hd : algebraMap A R v ∣ algebraMap A R u := by
      refine ⟨⟨algebraMap K E z,hz⟩,Subtype.ext ?_⟩
      change algebraMap A E u=algebraMap A E v * algebraMap K E z
      rw [IsScalarTower.algebraMap_apply A K E u, IsScalarTower.algebraMap_apply A K E v,
        (div_eq_iff hv').mp huv,map_mul,mul_comm]
    obtain ⟨c,hc⟩ := dvd_of_linear_retraction L hL hd
    exact ⟨c,by rw [← huv,hc,map_mul,mul_div_cancel_left₀ _ hv']⟩
  · rintro ⟨u,rfl⟩
    rw [← IsScalarTower.algebraMap_apply]
    exact R.algebraMap_mem u

/-- The local norm and pole estimates for a raw divisor do not require
normality of its input. The signed projection supplies the old divisor. -/
theorem ordinary_divisor_descends_on_raw_order {A V : Type*} [CommRing A] [IsDomain A]
    [CommRing V] [IsDedekindDomain V] (e w : A) (F : A[X]) {m n a R : ℕ}
    (he : e≠0) (hm : 0<m) (hF : F.natDegree<n)
    {f : A} {g y : Ring e w F m n} (q : A[X]) (hg : g ∣ algebraMap A _ f)
    (hexpand : g=y^a*aeval y q)
    {content constantSize residualSize dividendSize endpointSize : ℝ}
    (hM : 2*m*R≤m+n) (hgrowth : 2*dividendSize<m*endpointSize)
    (hcontent : content≤residualSize) (hconstant : constantSize≤residualSize)
    (hnorm : (m+n : ℕ)*(residualSize-content) ≤
      q.natDegree*dividendSize+(m : ℝ)*R*(constantSize-content))
    (hlead : (q.natDegree : ℝ)*(m*endpointSize) ≤ (m+n : ℕ)*(residualSize-content))
    (toLocal : Ring e w F m n →+* V) (Q : IsDedekindDomain.HeightOneSpectrum V)
    (hf : toLocal (algebraMap A _ f)≠0) (hy : toLocal y≠0) (hzero : toLocal y ∈ Q.asIdeal)
    (hmult : -(Q.intValuation (toLocal (algebraMap A _ f))).log ≤ (R : ℤ)) :
    g=y^a*algebraMap A _ (q.coeff 0) ∧ q.coeff 0 ∣ f ∧ a≤R := by
  have hq := eq_C_of_natDegree_eq_zero
    (top_degree_eq_zero_of_ordinary_norm_bounds hM hgrowth hcontent hconstant hnorm hlead)
  have hval : aeval y q=algebraMap A _ (q.coeff 0) :=
    (congrArg (aeval y) hq).trans (aeval_C ..)
  obtain ⟨l,hl⟩ := exists_ordinary_constant_projection e w F he hm hF
  rw [hval] at hexpand
  rw [hexpand] at hg
  refine ⟨hexpand,dvd_of_linear_retraction l hl (dvd_of_mul_left_dvd hg),?_⟩
  have hdiv : (toLocal y)^a ∣ toLocal (algebraMap A _ f) := by
    simpa only [map_pow] using map_dvd toLocal (dvd_of_mul_right_dvd hg)
  exact_mod_cast (CharTwoCounterexample.coordinate_exponent_le_order Q hf hy hzero hdiv).trans hmult

end HereditaryAtomicity.PrimeCounterexample

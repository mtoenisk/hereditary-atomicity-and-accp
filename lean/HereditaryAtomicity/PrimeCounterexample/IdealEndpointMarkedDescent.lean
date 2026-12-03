import HereditaryAtomicity.PrimeCounterexample.IdealEndpointProtectedNorm
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSmallDivisor

/-! # One-step descent for the marked pair

For a marked dividend, removing the lowest ratio power leaves a polynomial
with nonzero constant coefficient and degree below the degree of every
nonzero protected residue. The resulting norm inequality is a strict
contraction when mR<M. This permits descent from the first ordinary round.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open Polynomial IsDedekindDomain IdealEndpointGluing OrdinaryBasisSize
open scoped Polynomial WithZero

/-- Taking the lowest nonzero ratio power from an old-coefficient polynomial
gives a constant-nonzero residual still strictly below the residue degree. -/
theorem strip_ratio_power {A B : Type*} [CommRing A] [Nontrivial A] [CommRing B] [Algebra A B]
    (y : B) {g : B} (hg : g ≠ 0) {p : A[X]} {n : ℕ} (hd : p.natDegree < n)
    (hgp : g = aeval y p) :
    ∃ a : ℕ, ∃ q : A[X], q.coeff 0 ≠ 0 ∧ q.natDegree < n ∧ g = y^a * aeval y q := by
  have hp : p ≠ 0 := fun h => hg (by simp [hgp,h])
  obtain ⟨q,hpq,hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero, sub_zero] at hpq hn
  have hc := mt X_dvd_iff.mpr hn
  have hq : q ≠ 0 := fun h => hc (by simp [h])
  have hdeg := congrArg natDegree hpq
  rw [natDegree_X_pow_mul _ hq] at hdeg
  refine ⟨p.rootMultiplicity 0,q,hc,by omega,?_⟩
  rw [hgp]
  conv_lhs => rw [hpq]
  simp

/-- Once the weighted, protected local norm bounds are summed, the residual
polynomial has degree zero. Both the constant and leading size comparisons
come from the actual discrete pole of the ordinary ratio. -/
theorem constant_of_marked_excess {A B E : Type*} [CommRing A] [CommRing B] [Field E]
    [Algebra A B] [Algebra A E] (φ : B →ₐ[A] E) (v : Valuation E ℤᵐ⁰) (y : B)
    {m n R : ℕ} (hm : 0 < m) (hM : m*R < m+n) (hOld : Function.Injective (algebraMap A E))
    (hy : φ y ≠ 0) (hold : ∀ c : A, c ≠ 0 → ((v (algebraMap A E c)).log : ZMod (m+n)) = 0)
    (hprim : IsUnit ((v (φ y)).log : ZMod (m+n)))
    (w : ℝ) (hw : 0 ≤ w) (hpos : 0 < w*(v (φ y)).log)
    (q : A[X]) (hc : q.coeff 0 ≠ 0) (hdeg : q.natDegree < n)
    (s₀ : ℝ) (hs : s₀ ≤ w*(v (algebraMap A E q.leadingCoeff)).log)
    (hNorm : ((m+n : ℕ) : ℝ)*(w*(v (φ (aeval y q))).log-s₀) ≤
      (m : ℝ)*R*(w*(v (algebraMap A E (q.coeff 0))).log-s₀)) : q = C (q.coeff 0) := by
  have hb : PoleClasses (A := A) v (φ y)⁻¹ (φ y) m n := by
    refine ⟨fun a ha => v.ne_zero_iff.mpr ((map_ne_zero_iff _ hOld).mpr ha), hold,
      v.ne_zero_iff.mpr (inv_ne_zero hy), v.ne_zero_iff.mpr hy, ?_, hprim⟩
    simp
  have hval : φ (aeval y q) = aeval (φ y) q := (aeval_algHom_apply φ y q).symm
  have term (j : ℕ) (hj : q.coeff j ≠ 0) :
      w*(v (algebraMap A E (q.coeff j))).log + j*(w*(v (φ y)).log) ≤
        w*(v (φ (aeval y q))).log := by
    rw [hval]
    have h := coeff_pole_le_aeval_ratio hm hb q hdeg.le hj
    have hcast : ((v (algebraMap A E (q.coeff j))).log : ℝ) + (j : ℝ)*(v (φ y)).log ≤
        (v (aeval (φ y) q)).log := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_left hcast hw]
  have hconst := term 0 hc
  simp only [Nat.cast_zero, zero_mul, add_zero] at hconst
  have hq : q ≠ 0 := fun h => hc (by simp [h])
  have hlead := term q.natDegree (by simpa only [coeff_natDegree] using leadingCoeff_ne_zero.mpr hq)
  rw [coeff_natDegree] at hlead
  have hweighted := hNorm.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hconst s₀)
    (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg R)))
  apply eq_C_of_natDegree_eq_zero
  by_contra! hd
  have hgap : 0 < w*(v (φ (aeval y q))).log-s₀ := by
    linarith [mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd) : (0 : ℝ) < q.natDegree) hpos]
  exact (mul_lt_mul_of_pos_right (show (m : ℝ)*R < ((m+n : ℕ) : ℝ) by exact_mod_cast hM)
    hgap).not_ge hweighted

/-- The one-step input to marked-seed descent. The global signed-basis
polynomial, the weighted protected norm bound, and an order at a zero sheet
produce an actual old divisor and the bound on the extracted ratio power. -/
theorem marked_divisor_descends {A B E V : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [Field E] [CommRing V] [IsDedekindDomain V] [Algebra A B]
    [FaithfulSMul A B] [Algebra.IsIntegral A B] [Algebra A E]
    (φ : B →ₐ[A] E) (v : Valuation E ℤᵐ⁰) (y : B)
    {m n R : ℕ} (hm : 0 < m) (hM : m*R < m+n) (hOld : Function.Injective (algebraMap A E))
    (hy : φ y ≠ 0) (hold : ∀ c : A, c ≠ 0 → ((v (algebraMap A E c)).log : ZMod (m+n)) = 0)
    (hprim : IsUnit ((v (φ y)).log : ZMod (m+n))) (w : ℝ) (hw : 0 ≤ w)
    (hpos : 0 < w*(v (φ y)).log) {f : A} {g : B} (hdiv : g ∣ algebraMap A B f)
    (hpoly : ∃ p : A[X], p.natDegree < n ∧ g = aeval y p)
    (hnorm : ∀ q : A[X], q.coeff 0 ≠ 0 → q.natDegree < n → aeval y q ∣ algebraMap A B f →
      ∃ s₀ : ℝ, s₀ ≤ w*(v (algebraMap A E q.leadingCoeff)).log ∧
        ((m+n : ℕ) : ℝ)*(w*(v (φ (aeval y q))).log-s₀) ≤
          (m : ℝ)*R*(w*(v (algebraMap A E (q.coeff 0))).log-s₀))
    (toLocal : B →+* V) (P : HeightOneSpectrum V) (hf : toLocal (algebraMap A B f) ≠ 0)
    (hyV : toLocal y ≠ 0) (hz : toLocal y ∈ P.asIdeal)
    (hbound : -(P.intValuation (toLocal (algebraMap A B f))).log ≤ (R : ℤ)) :
    ∃ b : A, ∃ a : ℕ, b ∣ f ∧ a ≤ R ∧ g = algebraMap A B b*y^a := by
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero (fun h => hf (by rw [h,map_zero])) hdiv
  obtain ⟨p,hp,he⟩ := hpoly
  obtain ⟨a,q,hc,hd,hform⟩ := strip_ratio_power y hg hp he
  have hdivq := dvd_of_mul_left_dvd (hform ▸ hdiv)
  obtain ⟨s,hs,hN⟩ := hnorm q hc hd hdivq
  have hqc := constant_of_marked_excess φ v y hm hM hOld hy hold hprim w hw hpos q hc hd s hs hN
  have hval : aeval y q = algebraMap A B (q.coeff 0) :=
    (congrArg (aeval y) hqc).trans (aeval_C ..)
  rw [hval] at hform hdivq
  refine ⟨q.coeff 0, a, CharTwoCounterexample.SmallDivisorDescent.dvd_of_dvd_in_integral_extension hdivq, ?_,
    hform.trans (mul_comm _ _)⟩
  have hdvd : (toLocal y)^a ∣ toLocal (algebraMap A B f) := by
    rw [← map_pow]
    exact map_dvd toLocal (dvd_of_mul_right_dvd (hform ▸ hdiv))
  exact_mod_cast (CharTwoCounterexample.coordinate_exponent_le_order P hf hyV hz hdvd).trans hbound

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

import HereditaryAtomicity.PrimeCounterexample.OrdinaryBasisSize

/-!
# Ordinary descent from local norm and boundary estimates

The signed-basis maximum controls each coefficient of the residual ratio
polynomial. Summing the local norm-excess estimates forces its degree to be
zero. A zero of the ratio then bounds the exponent stripped from the divisor.
-/

open Polynomial IsDedekindDomain
open scoped Polynomial WithZero
namespace HereditaryAtomicity.PrimeCounterexample.OrdinaryBasisSize
open OrdinaryPresentation

/-- Every occupied term of a ratio polynomial of degree at most n obeys the
maximum rule of the mixed basis. Both the leading and constant coefficients
can be tested without a separate pole estimate. -/
theorem coeff_pole_le_aeval_ratio {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] {v : Valuation B ℤᵐ⁰} {x y : B} {m n : ℕ} (hm : 0 < m)
    (h : PoleClasses (A := A) v x y m n) (q : A[X]) (hd : q.natDegree ≤ n)
    {j : ℕ} (hj : q.coeff j ≠ 0) :
    (v (algebraMap A B (q.coeff j))).log + j * (v y).log ≤ (v (aeval y q)).log := by
  classical
  let c : Fin (n+1) ⊕ Fin (m-1) → A :=
    Sum.elim (fun i => q.coeff i) (fun _ => 0)
  have hsum : (∑ i, algebraMap A B (c i) * signedPowers x y m n i) = aeval y q := by
    rw [Fintype.sum_sum_type, aeval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    simp only [c, Sum.elim_inl, Sum.elim_inr, map_zero, zero_mul, Finset.sum_const_zero,
      add_zero, signedPowers, Algebra.smul_def]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => algebraMap A B (q.coeff i) * y^i) (n+1)
  let k : Fin (n+1) := ⟨j, Nat.lt_succ_of_le ((le_natDegree_of_ne_zero hj).trans hd)⟩
  have ht := term_pole_le_signed_sum hm h c (j := .inl k) hj
  rw [hsum] at ht
  simpa only [c, Sum.elim_inl, k, signedPowers, map_pow, WithZero.log_pow,
    Int.nsmul_eq_mul] using ht

/-- Given divisor-size and fibre-order estimates on the protected places,
descent on the actual affine ordinary algebra recovers an old divisor and
bounds the removed ratio exponent. The boundary supplies the residual's two
pole estimates from the signed basis. -/
theorem ordinary_presentation_divisor_descends {A V ι : Type*}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing V] [IsDedekindDomain V]
    (e w : A) (F : A[X]) {m n R : ℕ} (hm : 0 < m) (he : e ≠ 0) (hF : F.natDegree < n)
    [IsDomain (Ring e w F m n)]
    (v : Valuation (Ring e w F m n) ℤᵐ⁰)
    (boundary : PoleClasses (A := A) v (endpoint e w F m n) (ratio e w F m n) m n)
    (hold : ∀ a : A, a ≠ 0 → 0 ≤ (v (algebraMap A _ a)).log)
    (hx : 0 ≤ (v (endpoint e w F m n)).log)
    (hratio : ((m+n : ℕ) : ℝ) * (v (ratio e w F m n)).log =
      (m : ℝ) * (v (algebraMap A _ e)).log)
    {f : A} {g : Ring e w F m n}
    (hg : g ∣ algebraMap A _ f)
    (hcut : (v g).log < (v (endpoint e w F m n)).log)
    (hM : 2*m*R ≤ m+n)
    (hgrowth : (2 : ℝ) * (v (algebraMap A _ f)).log < m * ((v (algebraMap A _ e)).log : ℝ))
    (places : Finset ι) (weight : ι → ℝ) (ord : ι → A → ℝ)
    (hw : ∀ P ∈ places, 0 ≤ weight P)
    (hheight : ∀ b : A, b ≠ 0 →
      divisorSizeOn places weight (fun P => ord P b) ≤ (v (algebraMap A _ b)).log)
    (hplaces : ∀ q : A[X], q.coeff 0 ≠ 0 → q.natDegree ≤ n →
      aeval (ratio e w F m n) q ∣ algebraMap A _ f →
      ∃ content normOrder : ι → ℝ,
        (∀ P ∈ places, ∀ j, q.coeff j ≠ 0 → content P ≤ ord P (q.coeff j)) ∧
        (∀ P ∈ places, normOrder P - (m+n : ℕ) * content P ≤
          q.natDegree * ord P f + (m : ℝ)*R*(ord P (q.coeff 0)-content P)) ∧
        divisorSizeOn places weight normOrder =
          ((m+n : ℕ) : ℝ) * (v (aeval (ratio e w F m n) q)).log)
    (toLocal : Ring e w F m n →+* V) (Q : HeightOneSpectrum V)
    (hf : toLocal (algebraMap A _ f) ≠ 0) (hy : toLocal (ratio e w F m n) ≠ 0)
    (hzero : toLocal (ratio e w F m n) ∈ Q.asIdeal)
    (hmult : -(Q.intValuation (toLocal (algebraMap A _ f))).log ≤ (R : ℤ)) :
    ∃ (b : A) (a : ℕ), b ∣ f ∧ a ≤ R ∧ g = (ratio e w F m n)^a * algebraMap A _ b := by
  let B := Ring e w F m n
  let x : B := endpoint e w F m n
  let y : B := ratio e w F m n
  let old (b : A) : ℝ := (v (algebraMap A B b)).log
  have hAf : (algebraMap A B f) ≠ 0 := fun h => hf (by rw [h, map_zero])
  have hf0 : f ≠ 0 := fun h => hAf (by simp [h])
  have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero hAf hg
  let : Module.Finite A B := finite e w F hm hF
  let : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    ((injective_iff_map_eq_zero _).mpr fun a ha => by
      by_contra hne
      exact boundary.old_ne a hne (by rw [ha, map_zero]))
  obtain ⟨a, q, hc, hdeg, hfactor⟩ :=
    exists_ratio_polynomial_of_small_pole e w F he hm hF v boundary hold hx hg0 hcut
  have hd : q.natDegree ≤ n := (Nat.le_add_left _ _).trans hdeg
  have hq : q ≠ 0 := fun h => hc (by simp [h])
  have hqdiv : aeval y q ∣ algebraMap A B f := dvd_of_mul_left_dvd (hfactor ▸ hg)
  obtain ⟨s, normOrder, hs, hlocal, hnorm⟩ := hplaces q hc hd hqdiv
  let residual : ℝ := (v (aeval y q)).log
  have hterm (j : ℕ) (hj : q.coeff j ≠ 0) :
      old (q.coeff j) + j * ((v y).log : ℝ) ≤ residual := by
    dsimp only [old, residual]
    exact_mod_cast coeff_pole_le_aeval_ratio hm boundary q hd hj
  have hsle (j : ℕ) (hj : q.coeff j ≠ 0) :
      divisorSizeOn places weight s ≤ divisorSizeOn places weight (fun P => ord P (q.coeff j)) :=
    Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hs P hP j hj) (hw P hP)
  have hcc : divisorSizeOn places weight (fun P => ord P (q.coeff 0)) ≤ residual :=
    (hheight _ hc).trans (by simpa only [Nat.cast_zero, zero_mul, add_zero] using hterm 0 hc)
  have htop : q.coeff q.natDegree ≠ 0 := by simpa only [coeff_natDegree] using leadingCoeff_ne_zero.mpr hq
  have hmin : divisorSizeOn places weight s ≤ old (q.coeff q.natDegree) :=
    (hsle _ htop).trans (hheight _ htop)
  have hlow : q.natDegree * ((v y).log : ℝ) ≤ residual - divisorSizeOn places weight s := by
    linarith only [hmin, hterm _ htop]
  have hlead : (q.natDegree : ℝ) * (m * old e) ≤
      ((m+n : ℕ) : ℝ) * (residual - divisorSizeOn places weight s) := calc
    _ = ((m+n : ℕ) : ℝ) * (q.natDegree * ((v y).log : ℝ)) := by
      change _ * ((m : ℝ) * (v (algebraMap A B e)).log) = _
      rw [← hratio]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _)
  have hn := weighted_ordinary_norm_bound places weight normOrder s (fun P => ord P f)
    (fun P => ord P (q.coeff 0)) (m+n) q.natDegree m R hw hlocal
  rw [hnorm, ← mul_sub] at hn
  have hdivbound := mul_le_mul_of_nonneg_left (hheight f hf0) (Nat.cast_nonneg q.natDegree)
  obtain ⟨hform, hb, ha⟩ := ordinary_divisor_descends q hg hfactor hM hgrowth
    ((hsle 0 hc).trans hcc) hcc (hn.trans (add_le_add hdivbound le_rfl)) hlead
    toLocal Q hf hy hzero hmult
  exact ⟨_, a, hb, ha, hform⟩

end HereditaryAtomicity.PrimeCounterexample.OrdinaryBasisSize

namespace HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation

/-- At every geometric zero of the old endpoint, one can continue the
endpoint-zero path or choose a zero of the new ratio. Both points extend
the given point on every old element. -/
theorem exists_zero_point_extensions {A k : Type*} [CommRing A] [Field k] [IsAlgClosed k]
    (P : A →+* k) (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m)
    (hF : F.natDegree < n) (he : P e = 0) :
    (∃ Q : Ring e w F m n →+* k,
      Q.comp (algebraMap A _) = P ∧ Q (endpoint e w F m n) = 0) ∧
    (∃ Q : Ring e w F m n →+* k,
      Q.comp (algebraMap A _) = P ∧ Q (ratio e w F m n) = 0) := by
  let : Algebra A k := P.toAlgebra
  have he' : algebraMap A k e = 0 := he
  have hn : 0 < n := (Nat.zero_le _).trans_lt hF
  have hold (Q : Ring e w F m n →ₐ[A] k) :
      Q.toRingHom.comp (algebraMap A _) = P :=
    RingHom.ext fun a => Q.commutes a
  constructor
  · by_cases h : F.map (algebraMap A k) = C (algebraMap A k w)
    · have hvalue := congrArg (fun f : k[X] => f.eval 0) h
      simp only [eval_map_algebraMap, eval_C] at hvalue
      have hrel : (0 : k)^m + (0 : k)^n + F.aeval (0 : k) = algebraMap A k w := by
        simpa only [zero_pow hm.ne', zero_pow hn.ne', zero_add] using hvalue
      let Q := lift e w F m n (0 : k) 0 (by simp [he']) hrel
      exact ⟨Q.toRingHom, hold Q, by simp [Q]⟩
    · obtain ⟨Q, hQ, _⟩ := exists_endpoint_zero_lift e w F hm hF he' h
      exact ⟨Q.toRingHom, hold Q, hQ⟩
  · obtain ⟨Q, hQ⟩ := exists_ratio_zero_lift e w F hm hn he'
    exact ⟨Q.toRingHom, hold Q, hQ⟩

end HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation

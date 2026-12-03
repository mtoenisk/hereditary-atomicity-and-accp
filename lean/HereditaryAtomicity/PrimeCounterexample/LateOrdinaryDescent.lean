import HereditaryAtomicity.PrimeCounterexample.OrdinaryNormExcess

/-!
# Small divisors of a protected dividend in a late ordinary step

The protected places can split into arbitrarily many closed points. Their
local estimates come from the ordinary equations, reducedness of the fibre,
and the multiplicities of the old dividend. The global size inputs are just
the old and new affine divisor-degree formulas with the chosen pole.
-/

namespace HereditaryAtomicity.PrimeCounterexample.LateOrdinaryDescent

open Polynomial IsDedekindDomain OrdinaryPresentation OrdinaryBasisSize
open CharTwoCounterexample CharTwoCounterexample.SmallDivisorDescent
open OrdinaryFibreRamification OrdinaryNormExcess
open scoped Polynomial WithZero

noncomputable section

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

private theorem weighted_cast {ι : Type*} (s : Finset ι) (degree : ι → ℕ) (order : ι → ℤ) (M : ℕ) :
    divisorSizeOn s (fun P => (M : ℝ) * degree P) (fun P => (order P : ℝ)) =
      (M : ℝ) * (weightedPlaceOrder s degree order : ℝ) := by
  simp only [divisorSizeOn, weightedPlaceOrder, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    Finset.mul_sum, mul_assoc]

omit [IsDedekindDomain A] in
/-- A nonunit old endpoint gives a nonunit new ratio. Choose a geometric
zero of the old endpoint and the ordinary lift killing the ratio. -/
theorem ratio_not_isUnit (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : ¬ IsUnit e) : ¬ IsUnit (ratio e w F m n) := by
  obtain ⟨I, hI, hi⟩ := Ideal.exists_le_maximal (Ideal.span {e}) (by simpa using he)
  let := hI
  let k := AlgebraicClosure I.ResidueField
  let ρ := (algebraMap I.ResidueField k).comp (algebraMap A I.ResidueField)
  let : Algebra A k := ρ.toAlgebra
  have hIe : e ∈ I := hi (Ideal.subset_span (Set.mem_singleton e))
  have hz : algebraMap A k e = 0 := by
    change algebraMap I.ResidueField k (algebraMap A I.ResidueField e) = 0
    rw [Ideal.algebraMap_residueField_eq_zero.mpr hIe, map_zero]
  obtain ⟨Q, hQ⟩ := exists_ratio_zero_lift e w F hm hn hz
  exact fun h => (h.map Q).ne_zero hQ

/-- The fibre-order function of the ordinary ring with its signed free basis. -/
def ordinaryFibreOrder (e w : A) (F : A[X]) {m n : ℕ} (he : e ≠ 0) (hm : 0 < m)
    (hF : F.natDegree < n) [IsDedekindDomain (Ring e w F m n)]
    (P : HeightOneSpectrum A) (g : Ring e w F m n) : ℤ :=
  let := Module.Free.of_basis (signedBasis e w F he hm hF)
  let := Module.Finite.of_basis (signedBasis e w F he hm hF)
  fibreOrder P g

/-- One ordinary step on the actual polynomial presentation. All local norm
constraints and the exponent bound at a ratio-zero prime are consequences of
the reduced protected fibres and the old multiplicity bound. -/
theorem ordinary_descent (e w : A) (F : A[X]) {m n R : ℕ}
    (hm : 0 < m) (he : e ≠ 0) (hunit : ¬ IsUnit e) (hF : F.natDegree < n)
    [IsDedekindDomain (Ring e w F m n)]
    (v : Valuation (Ring e w F m n) ℤᵐ⁰)
    (boundary : PoleClasses (A := A) v (endpoint e w F m n) (ratio e w F m n) m n)
    (hOld : ∀ a : A, a ≠ 0 → 0 ≤ (v (algebraMap A _ a)).log)
    (hx : 0 ≤ (v (endpoint e w F m n)).log)
    (hratio : ((m+n : ℕ) : ℝ) * (v (ratio e w F m n)).log =
      (m : ℝ) * (v (algebraMap A _ e)).log)
    {f : A} (hf : f ≠ 0) {g : Ring e w F m n} (hg : g ∣ algebraMap A _ f)
    (hcut : (v g).log < (v (endpoint e w F m n)).log)
    (hM : 2*m*R ≤ m+n)
    (hgrowth : (2 : ℝ) * (v (algebraMap A _ f)).log < m * ((v (algebraMap A _ e)).log : ℝ))
    (places : Finset (HeightOneSpectrum A)) (degree : HeightOneSpectrum A → ℕ)
    (hcapture : ∀ P : HeightOneSpectrum A, f ∈ P.asIdeal → P ∈ places)
    (hred : ∀ P ∈ places, (P.asIdeal.map (algebraMap A (Ring e w F m n))).IsRadical)
    (hR : ∀ P ∈ places, ord P f ≤ R)
    (hheight : ∀ b : A, b ≠ 0 → (m+n : ℕ) * weightedPlaceOrder places degree (fun P => ord P b) ≤
      (v (algebraMap A _ b)).log)
    (hnew : ∀ z : Ring e w F m n, z ≠ 0 → z ∣ algebraMap A _ f →
      weightedPlaceOrder places degree (fun P => ordinaryFibreOrder e w F he hm hF P z) = (v z).log) :
    ∃ (b : A) (a : ℕ), b ∣ f ∧ a ≤ R ∧ g = (ratio e w F m n)^a * algebraMap A _ b := by
  classical
  let B := Ring e w F m n
  let x : B := endpoint e w F m n
  let y : B := ratio e w F m n
  let base := signedBasis e w F he hm hF
  let : Module.Free A B := Module.Free.of_basis base
  let : Module.Finite A B := Module.Finite.of_basis base
  have hdim : Module.finrank A B = m+n := by
    rw [Module.finrank_eq_card_basis base, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hn := (Nat.zero_le _).trans_lt hF
  have hfB := (map_ne_zero_iff (algebraMap A B) (FaithfulSMul.algebraMap_injective A B)).mpr hf
  have hy : y ≠ 0 := fun h => boundary.y_ne (by rw [show ratio e w F m n = 0 from h, map_zero])
  have hnu : ¬ IsUnit y := ratio_not_isUnit e w F hm hn hunit
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({y} : Set B))
    (fun h => hnu (Ideal.span_singleton_eq_top.mp h))
  have hyI : y ∈ I := hle (Ideal.subset_span (Set.mem_singleton y))
  let Q : HeightOneSpectrum B := ⟨I, hI.isPrime, fun h => hy (by simpa [h] using hyI)⟩
  have hbound : ord Q (algebraMap A B f) ≤ R := by
    let P := Q.under A
    let : Q.asIdeal.LiesOver P.asIdeal := ⟨rfl⟩
    let q : P.asIdeal.primesOver B := ⟨Q.asIdeal, Q.isPrime, inferInstance⟩
    by_cases h : f ∈ P.asIdeal
    · exact (ord_eq_of_radical_map P q (hred P (hcapture P h)) f).le.trans (hR P (hcapture P h))
    · have hv := HeightOneSpectrum.intValuation_eq_one_iff.mpr
        (mt (Q.asIdeal.mem_of_liesOver P.asIdeal f).mpr h)
      simp only [ord, hv, WithZero.log_one, neg_zero, Int.natCast_nonneg]
  apply ordinary_presentation_divisor_descends e w F hm he hF v boundary hOld hx hratio
    hg hcut hM hgrowth places (fun P => ((m+n : ℕ) : ℝ)*degree P) (fun P b => (ord P b : ℝ))
    (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ _ (RingHom.id B) Q hfB hy hyI hbound
  · intro b hb
    rw [weighted_cast]
    exact_mod_cast hheight b hb
  · intro q hc _ hdiv
    have hlocal (P : places) := OrdinaryNormExcess.fibre_excess_le P.val x y e w F hm hn
      (adjoin_coordinates ..) (mul_coordinates ..) (coordinate_equation ..) (hred _ P.property)
      hf q hc hdiv (hR _ P.property)
    choose b hb hmin hnorm using hlocal
    let content (P : HeightOneSpectrum A) : ℝ := if h : P ∈ places then ord P (b ⟨P,h⟩) else 0
    refine ⟨content, fun P => (fibreOrder P (aeval y q) : ℝ), ?_, ?_, ?_⟩
    · intro P hP j hj
      simp only [content, hP, ↓reduceDIte]
      exact_mod_cast hmin ⟨P,hP⟩ j hj
    · intro P hP
      simp only [content, hP, ↓reduceDIte]
      have h := hnorm ⟨P,hP⟩
      rw [hdim] at h
      exact_mod_cast h
    · rw [weighted_cast]
      exact congrArg (fun z : ℤ => ((m+n : ℕ) : ℝ)*z)
        (hnew _ (ne_zero_of_dvd_ne_zero hfB hdiv) hdiv)

end
end HereditaryAtomicity.PrimeCounterexample.LateOrdinaryDescent

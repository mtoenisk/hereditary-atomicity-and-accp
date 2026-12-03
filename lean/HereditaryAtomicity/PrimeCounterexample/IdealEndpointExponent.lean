import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorPoint
import HereditaryAtomicity.PrimeCounterexample.MixedAffineDivisors
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreRamification
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointMarkedDescent

/-! # Exponents at the affine zeros of the marked ratio

A nonzero nonunit ratio has a height-one zero. Over the contraction of that
divisor, the localized stage is Dedekind. The order of a protected dividend
there is its old order if the dividend vanishes, and zero otherwise.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open AffinePerfection IsDedekindDomain MixedHeightOne MixedAffineDivisors Polynomial
open scoped WithZero Polynomial
open CharTwoCounterexample.SmallDivisorDescent

noncomputable section

variable {A B : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra A B] [Module.Finite A B]
    [FaithfulSMul A B]

/-- Old multiplicities bound the upstairs order on every fibre: the reduced
fibre condition is needed only on the support of the dividend. -/
theorem order_le_of_marked_fibres {f : A} {R : ℕ}
    (hred : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal →
      ((closedPoint P).asIdeal.map (algebraMap (Base P) (Stage P B))).IsRadical)
    (hbound : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal →
      ord (closedPoint P) (algebraMap A (Base P) f) ≤ (R : ℤ))
    (P : HeightOnePoint A) (Q : Fibre P B) :
    ord (above (closedPoint P) Q) (algebraMap B (Stage P B) (algebraMap A B f)) ≤ (R : ℤ) := by
  by_cases hm : f ∈ P.val.asIdeal
  · rw [← IsScalarTower.algebraMap_apply A B (Stage P B),
      IsScalarTower.algebraMap_apply A (Base P) (Stage P B),
      OrdinaryFibreRamification.ord_eq_of_radical_map (closedPoint P) Q (hred P hm)]
    exact hbound P hm
  · have hv : algebraMap B (Stage P B) (algebraMap A B f) ∉ Q.val := by
      intro h
      apply hm
      rw [← originalPoint_under P Q]
      exact h
    rw [ord, HeightOneSpectrum.intValuation_eq_one_iff.mpr hv, WithZero.log_one, neg_zero]
    exact Int.natCast_nonneg _

/-- There is a finite place over an old affine prime that sees the zero of
the actual ratio and bounds the dividend's multiplicity. -/
theorem exists_exponent_place {f : A} {y : B} {R : ℕ} (hy : y ≠ 0) (hnu : ¬ IsUnit y)
    (hred : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal →
      ((closedPoint P).asIdeal.map (algebraMap (Base P) (Stage P B))).IsRadical)
    (hbound : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal →
      ord (closedPoint P) (algebraMap A (Base P) f) ≤ (R : ℤ)) :
    ∃ (P : HeightOnePoint A) (Q : Fibre P B),
      algebraMap B (Stage P B) y ∈ Q.val ∧
        ord (above (closedPoint P) Q) (algebraMap B (Stage P B) (algebraMap A B f)) ≤ (R : ℤ) := by
  obtain ⟨P,T,hT,hyT⟩ := IdealEndpointDivisorPoint.exists_point_over_zero A y hy hnu
  let T' : P.val.asIdeal.primesOver B := ⟨T.val.asIdeal, T.val.isPrime, ⟨hT.symm⟩⟩
  let Q := (originalFibreEquiv (B := B) P).symm T'
  have hQ : Q.val.under B = T.val.asIdeal :=
    congrArg Subtype.val ((originalFibreEquiv (B := B) P).apply_symm_apply T')
  refine ⟨P, Q, ?_, order_le_of_marked_fibres hred hbound P Q⟩
  change y ∈ Q.val.under B
  rwa [hQ]

/-- Every power of the ratio dividing a protected old dividend has exponent
bounded by the largest old multiplicity, in arbitrary dimension. -/
theorem exponent_le_of_marked_fibres {f : A} (hf : f ≠ 0) {y : B} (hy : y ≠ 0) (hnu : ¬ IsUnit y)
    {R : ℕ} (hred : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal →
      ((closedPoint P).asIdeal.map (algebraMap (Base P) (Stage P B))).IsRadical)
    (hbound : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal →
      ord (closedPoint P) (algebraMap A (Base P) f) ≤ (R : ℤ))
    {a : ℕ} (hd : y^a ∣ algebraMap A B f) : a ≤ R := by
  obtain ⟨P,Q,hz,hb⟩ := exists_exponent_place hy hnu hred hbound
  let φ := algebraMap B (Stage P B)
  have hφ := FaithfulSMul.algebraMap_injective B (Stage P B)
  have hy' : φ y ≠ 0 := (map_ne_zero_iff _ hφ).mpr hy
  have hf' : φ (algebraMap A B f) ≠ 0 := (map_ne_zero_iff _ hφ).mpr
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hf)
  have hd' : (φ y)^a ∣ φ (algebraMap A B f) := map_pow φ y a ▸ map_dvd φ hd
  exact_mod_cast (CharTwoCounterexample.coordinate_exponent_le_order (above (closedPoint P) Q)
    hf' hy' hz hd').trans hb

/-- Marked norm descent with the ratio exponent bounded on an intrinsic
height-one zero of the stage. The local multiplicity data concern only old
points in the support of the dividend. -/
theorem marked_divisor_descends_intrinsic {E : Type*} [Field E] [Algebra A E]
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
    (hf : f ≠ 0) (hnu : ¬ IsUnit y)
    (hred : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal →
      ((closedPoint P).asIdeal.map (algebraMap (Base P) (Stage P B))).IsRadical)
    (hbound : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal →
      ord (closedPoint P) (algebraMap A (Base P) f) ≤ (R : ℤ)) :
    ∃ b : A, ∃ a : ℕ, b ∣ f ∧ a ≤ R ∧ g = algebraMap A B b*y^a := by
  have hy₀ : y ≠ 0 := fun h => hy (by rw [h,map_zero])
  obtain ⟨P,Q,hz,hb⟩ := exists_exponent_place hy₀ hnu hred hbound
  let ψ := algebraMap B (Stage P B)
  have hψ := FaithfulSMul.algebraMap_injective B (Stage P B)
  exact marked_divisor_descends φ v y hm hM hOld hy hold hprim w hw hpos hdiv hpoly hnorm
    ψ (above (closedPoint P) Q) ((map_ne_zero_iff _ hψ).mpr
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hf))
    ((map_ne_zero_iff _ hψ).mpr hy₀) hz hb

end
end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

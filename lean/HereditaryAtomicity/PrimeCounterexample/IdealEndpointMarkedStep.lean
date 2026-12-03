import HereditaryAtomicity.PrimeCounterexample.IdealEndpointExponent
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointWeightedNorm

/-! # Marked-divisor descent on a finite affine stage in any dimension

The ordinary step uses the protected residue degrees, its unique boundary
and the signed ratio expansion. The local contents, global norm formula,
contraction and old cofactor are derived for the specified divisor.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open AffinePerfection Polynomial IsDedekindDomain IdealEndpointGluing MixedHeightOne MixedDivisorDegree
open MixedPrincipalSize MixedAffineFormula OrdinaryResidueFactors
open scoped Polynomial WithZero

attribute [local instance] FractionRing.liftAlgebra
variable {ι k : Type*} [Finite ι] [Field k]
variable {A B : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra A B] [Module.Finite A B]
    [FaithfulSMul A B] [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra (Seed ι k) B] [IsScalarTower (Seed ι k) A B]
    [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]

/-- Local chart degree data for the entire support of one fixed dividend
suffice, with the weaker marked degree inequality mR<M. -/
theorem marked_divisor_descends_of_sheets {E : Type*} [Field E] [Algebra A E] (φ : B →ₐ[A] E) (v : Valuation E ℤᵐ⁰) (y : B) {m n R : ℕ}
    (hm : 0 < m) (hM : m*R < m+n) (hdegree : Module.finrank (FractionRing A) (FractionRing B) = m+n)
    (hinj : Function.Injective (algebraMap A E)) (hy : φ y ≠ 0)
    (hold : ∀ c : A, c ≠ 0 → ((v (algebraMap A E c)).log : ZMod (m+n)) = 0)
    (hprim : IsUnit ((v (φ y)).log : ZMod (m+n))) (w τ : ℝ) (hw : 0 ≤ w) (hτ : 0 ≤ τ)
    (hpos : 0 < w*(v (φ y)).log)
    (hA : ∀ c : A, c ≠ 0 → τ*size (ι := ι) (k := k) A c = w*(v (algebraMap A E c)).log)
    (hB : ∀ z : B, z ≠ 0 → τ*size (ι := ι) (k := k) B z = w*(v (φ z)).log)
    {f : A} {g : B} (hf : f ≠ 0) (hg : g ∣ algebraMap A B f)
    (hpoly : ∃ p : A[X], p.natDegree < n ∧ g = aeval y p)
    (hr : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal → affineOrder A P f ≤ R)
    (hred : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal →
      ((closedPoint P).asIdeal.map (algebraMap (Base P) (Stage P B))).IsRadical)
    (hNZ : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal → ∀ Q : Fibre P B,
      algebraMap (Stage P B) Q.val.ResidueField (algebraMap B (Stage P B) y) ≠ 0 →
      n ≤ (residuePolynomial (closedPoint P) Q (algebraMap B (Stage P B) y)).natDegree)
    (hZ : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal → ∀ s : Finset (Fibre P B),
      (∀ Q ∈ s, algebraMap (Stage P B) Q.val.ResidueField (algebraMap B (Stage P B) y) = 0) →
      ∑ Q ∈ s, Q.val.inertiaDeg (Base P) ≤ m)
    :
    ∃ b : A, ∃ a : ℕ, b ∣ f ∧ a ≤ R ∧ g = algebraMap A B b*y^a := by
  have hy₀ : y ≠ 0 := fun h => hy (by rw [h,map_zero])
  have hnu : ¬ IsUnit y := by
    intro hu
    have h0 : size (ι := ι) (k := k) B y = 0 := (length (ι := ι) (k := k) B).map_unit y hu
    have hp := hB y hy₀
    rw [h0, mul_zero] at hp
    linarith
  apply marked_divisor_descends_intrinsic φ v y hm hM hinj hy hold hprim w hw hpos hg hpoly _
    hf hnu hred hr
  intro q hc hn hd
  obtain ⟨s, hs, hsum⟩ := marked_weighted_norm (ι := ι) (k := k) y hf hr hred hNZ hZ q hc hn hd
  have hq : q ≠ 0 := fun h => hc (by simp [h])
  have hval := ne_zero_of_dvd_ne_zero ((map_ne_zero_iff (algebraMap A B)
    (FaithfulSMul.algebraMap_injective A B)).mpr hf) hd
  refine ⟨τ*s, ?_, ?_⟩
  · rw [← hA _ (leadingCoeff_ne_zero.mpr hq)]
    exact mul_le_mul_of_nonneg_left hs hτ
  · rw [← hB _ hval, ← hA _ hc]
    rw [hdegree] at hsum
    linarith only [mul_le_mul_of_nonneg_left hsum hτ]

/-- A polynomial expression in the generic field gives the corresponding
intrinsic expression in the actual ordinary extension. -/
theorem polynomial_in_chart {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    (J : Ideal A) (y : E) {n : ℕ} (z : extension J y)
    (h : ∃ p : A[X], p.natDegree < n ∧ aeval y p = (z : E)) :
    ∃ p : A[X], p.natDegree < n ∧ z = aeval (ratio J y) p := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨p,hp,Subtype.ext ?_⟩
  rw [← he]
  exact aeval_algHom_apply (extension J y).val (ratio J y) p

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

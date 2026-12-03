import HereditaryAtomicity.DVRBase.ArithmeticCoefficientBase

/-!
# Global arithmetic coefficient containment

A coordinate in the original ring's Jacobson radical makes every arithmetic
base denominator a unit there. The actual coordinate DVR therefore lies in the
original ring without any locality or full fraction-field hypothesis.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped NNReal Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A polynomial with nonzero constant coefficient is a unit when evaluated
at an element of the Jacobson radical of a ring containing its coefficient field. -/
theorem polynomial_aeval_isUnit_of_mem_jacobson
    {S : Type*} [CommRing S] [Algebra k S]
    (π : S) (hπJ : π ∈ Ideal.jacobson (⊥ : Ideal S))
    (q : k[X]) (hq : q.coeff 0 ≠ 0) : IsUnit (Polynomial.aeval π q) := by
  let : Algebra k[X] S := (Polynomial.aeval π).toRingHom.toAlgebra
  let : IsScalarTower k k[X] S := IsScalarTower.of_algebraMap_eq (fun c => by
    change algebraMap k S c = Polynomial.aeval π (algebraMap k k[X] c)
    simp)
  by_contra hu
  obtain ⟨M, hM, hqM⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hu)
  let : M.IsMaximal := hM
  have hπM : π ∈ M := (show Ideal.jacobson (⊥ : Ideal S) ≤ M from
    sInf_le ⟨bot_le, hM⟩) hπJ
  exact CharP.polynomial_image_not_mem_of_constantCoeff_ne_zero k S M
    (by change Polynomial.aeval π Polynomial.X ∈ M; simpa using hπM) q hq hqM

/-- The literal coordinate arithmetic base lies in the original global ring
when its coordinate is in that ring's Jacobson radical. -/
theorem arithmeticCoefficientRing_le_of_jacobson
    (S : Subring K) [Algebra k S] [IsScalarTower k S K]
    (π : S) (hπ : Transcendental k (π : K))
    (hπJ : π ∈ Ideal.jacobson (⊥ : Ideal S)) :
    arithmeticCoefficientRing (π : K) hπ ≤ S := by
  let := CharP.FunctionField.polynomialAlgebra (k := k) (π : K)
  let := CharP.FunctionField.rationalAlgebra (π : K) hπ
  let := CharP.FunctionField.coordinate_scalarTower (π : K) hπ
  have hpoly (q : k[X]) :
      algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) q) =
        (Polynomial.aeval π q : K) := by
    rw [← IsScalarTower.algebraMap_apply]
    change Polynomial.aeval (π : K) q = algebraMap S K (Polynomial.aeval π q)
    exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k S K) π q
  rintro x ⟨a, ha, rfl⟩
  obtain ⟨f, g, hg, he⟩ := (CharP.mem_arithmeticBase_iff k a).mp ha
  rw [he, map_mul, map_inv₀, hpoly f, hpoly g]
  obtain ⟨u, hu⟩ := polynomial_aeval_isUnit_of_mem_jacobson π hπJ g hg
  apply S.mul_mem (Polynomial.aeval π f).property
  rw [← hu]
  change (S.subtype (u : S))⁻¹ ∈ S
  rw [← map_units_inv S.subtype u]
  exact ((u⁻¹ : Sˣ) : S).property

/-- Characteristic-p global containment needs no chosen source scalar-tower
instances: they come from the unique prime-field maps. -/
theorem primeField_arithmeticCoefficientRing_le_of_jacobson
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (S : Subring K) (π : S) (hπJ : π ∈ Ideal.jacobson (⊥ : Ideal S)) :
    letI := ZMod.algebra K p
    ∀ hπ : Transcendental (ZMod p) (π : K), arithmeticCoefficientRing (π : K) hπ ≤ S := by
  let : Algebra (ZMod p) K := ZMod.algebra K p
  let : CharP S p := S.subtype.charP S.subtype_injective p
  let : Algebra (ZMod p) S := ZMod.algebra S p
  let : SMul (ZMod p) S := (inferInstance : Algebra (ZMod p) S).toSMul
  let : IsScalarTower (ZMod p) S K := IsScalarTower.of_algebraMap_eq fun a =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod p) K)
      ((algebraMap S K).comp (algebraMap (ZMod p) S))) a
  intro hπ
  exact arithmeticCoefficientRing_le_of_jacobson S π hπ hπJ

/-- The same actual coordinate gives a small DVR inside both the model DVR
and the original global ring, with its original uniformizer and division closure. -/
theorem exists_arithmetic_global_coefficient_base
    (S O : Subring K) [IsDiscreteValuationRing O]
    [Algebra k S] [IsScalarTower k S K] [Algebra k O] [IsScalarTower k O K]
    (πS : S) (πO : O) (hπeq : (πS : K) = (πO : K)) (hπirr : Irreducible πO)
    (hπJ : πS ∈ Ideal.jacobson (⊥ : Ideal S))
    (w : Valuation K ℝ≥0) (hO : ∀ a : O, w (a : K) ≤ 1)
    (hnorm : realValuationOrder w (πO : K) = 1) :
    ∃ (htr : Transcendental k (πO : K)) (B : Subring K) (πB : B) (hBO : B ≤ O),
      B = arithmeticCoefficientRing (πO : K) htr ∧ IsDiscreteValuationRing B ∧
      (πB : K) = (πO : K) ∧ Irreducible πB ∧
      Irreducible (Subring.inclusion hBO πB) ∧
      UniformizerDivisionClosed B πB w ∧ (∀ b : B, w (b : K) ≤ 1) ∧ B ≤ S := by
  let htr := uniformizer_transcendental (k := k) O πO hπirr
  let B := arithmeticCoefficientRing (πO : K) htr
  let πB : B := arithmeticCoefficientUniformizer (πO : K) htr
  have hBO : B ≤ O := arithmeticCoefficientRing_le_local O πO htr
    (by simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hπirr.not_isUnit)
  have hπB : (πB : K) = (πO : K) := arithmeticCoefficientUniformizer_coe _ _
  have hirr : Irreducible πB := arithmeticCoefficientUniformizer_irreducible _ _
  have hB : ∀ b : B, w (b : K) ≤ 1 := fun b => hO ⟨b, hBO b.property⟩
  have hnormB : realValuationOrder w (πB : K) = 1 := hπB ▸ hnorm
  refine ⟨htr, B, πB, hBO, rfl, inferInstance, hπB, hirr, ?_,
    uniformizerDivisionClosed_of_dvr B πB hirr w hB hnormB, hB, ?_⟩
  · have he : Subring.inclusion hBO πB = πO := Subtype.ext hπB
    exact he.symm ▸ hπirr
  · have htrS : Transcendental k (πS : K) := hπeq ▸ htr
    have hle := arithmeticCoefficientRing_le_of_jacobson S πS htrS hπJ
    simpa only [hπeq] using hle

/-- The characteristic-p global coefficient base is literally the image of
𝔽_p[X]_(X), with the same original coordinate in both source and model ring. -/
theorem exists_primeField_global_coefficient_base
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (S O : Subring K) [IsDiscreteValuationRing O]
    (πS : S) (πO : O) (hπeq : (πS : K) = (πO : K)) (hπirr : Irreducible πO)
    (hπJ : πS ∈ Ideal.jacobson (⊥ : Ideal S))
    (w : Valuation K ℝ≥0) (hO : ∀ a : O, w (a : K) ≤ 1)
    (hnorm : realValuationOrder w (πO : K) = 1) :
    letI := ZMod.algebra K p
    ∃ (htr : Transcendental (ZMod p) (πO : K)) (B : Subring K) (πB : B) (hBO : B ≤ O),
      B = arithmeticCoefficientRing (πO : K) htr ∧ IsDiscreteValuationRing B ∧
      (πB : K) = (πO : K) ∧ Irreducible πB ∧
      Irreducible (Subring.inclusion hBO πB) ∧
      UniformizerDivisionClosed B πB w ∧ (∀ b : B, w (b : K) ≤ 1) ∧ B ≤ S := by
  let : Algebra (ZMod p) K := ZMod.algebra K p
  let : CharP S p := S.subtype.charP S.subtype_injective p
  let : CharP O p := O.subtype.charP O.subtype_injective p
  let : Algebra (ZMod p) S := ZMod.algebra S p
  let : Algebra (ZMod p) O := ZMod.algebra O p
  let : SMul (ZMod p) S := (inferInstance : Algebra (ZMod p) S).toSMul
  let : SMul (ZMod p) O := (inferInstance : Algebra (ZMod p) O).toSMul
  let : IsScalarTower (ZMod p) S K := IsScalarTower.of_algebraMap_eq fun a =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod p) K)
      ((algebraMap S K).comp (algebraMap (ZMod p) S))) a
  let : IsScalarTower (ZMod p) O K := IsScalarTower.of_algebraMap_eq fun a =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod p) K)
      ((algebraMap O K).comp (algebraMap (ZMod p) O))) a
  exact exists_arithmetic_global_coefficient_base (k := ZMod p) S O πS πO hπeq hπirr hπJ w hO hnorm

end HereditaryAtomicity.DVRBase

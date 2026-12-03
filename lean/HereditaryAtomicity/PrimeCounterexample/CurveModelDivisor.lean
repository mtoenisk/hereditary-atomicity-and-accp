import HereditaryAtomicity.PrimeCounterexample.CurveDivisorPole
import HereditaryAtomicity.PrimeCounterexample.CurveDivisorSupport

/-! # Ordinary divisor descent in an embedded affine curve model

An affine identification transports the rational boundary valuation, the
protected reduced fibres, and divisibility into the presentation. Returning
to the model gives the factorization in its own elements.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open Polynomial OrdinaryPresentation CharTwoCounterexample IsDedekindDomain
open scoped WithZero RatFunc Polynomial

variable {k A C K L ι : Type*} [Field k] [CommRing A] [IsDedekindDomain A]
    [CommRing C] [IsDomain C] [Field K] [Field L] [Fintype ι]
variable [Algebra k[X] A] [Module.Finite k[X] A] [FaithfulSMul k[X] A]
variable [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k[X] k⟮X⟯ K]
    [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
variable [Algebra k[X] L] [Algebra k⟮X⟯ L] [IsScalarTower k[X] k⟮X⟯ L]
    [FunctionField k L] [Algebra.IsSeparable k⟮X⟯ L]
variable [Algebra K L] [IsScalarTower k⟮X⟯ K L] [Algebra A K] [IsFractionRing A K]
variable [Algebra A C] [FaithfulSMul A C] [Algebra C L] [IsFractionRing C L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A C L] [IsScalarTower k[X] A L]

/-- The old coefficient and its divisibility are computed in the old
affine ring; the factorization itself holds in the realized upper ring. -/
theorem CurveEquation.model_divisor_descent {p : ℕ} [Fact p.Prime] {e : A}
    {I : ι ↪ Ideal A} {U : Finset (AlgebraicClosure (ZMod p))ˣ} {r R : ℕ}
    (P : OnePole.RationalInfinity k K) (T : OnePole.RationalInfinity k L)
    (Q : CurveEquation p e (P.point.valuation K) I U r) [IsDedekindDomain Q.affine]
    (hP : 0 < (P.point.valuation K (algebraMap A K e)).log) (hunit : ¬ IsUnit e)
    (φ : Q.affine ≃ₐ[A] C) {f : A} (hf : f ≠ 0) {g : C} (hg : g ∣ algebraMap A C f)
    (hcut : (T.point.valuation L (algebraMap C L g)).log <
      (T.point.valuation L (algebraMap C L (φ (endpoint e 0 Q.lower Q.m Q.n)))).log)
    (hM : 2*Q.m*R ≤ Q.m+Q.n)
    (hgrowth : (2 : ℝ) * (T.point.valuation L (algebraMap C L (algebraMap A C f))).log <
      Q.m * ((T.point.valuation L (algebraMap C L (algebraMap A C e))).log : ℝ))
    (hred : ∀ J : HeightOneSpectrum A, f ∈ J.asIdeal →
      (J.asIdeal.map (algebraMap A C)).IsRadical)
    (hR : ∀ J : HeightOneSpectrum A, f ∈ J.asIdeal → SmallDivisorDescent.ord J f ≤ R) :
    ∃ (b : A) (a : ℕ), b ∣ f ∧ a ≤ R ∧
      g = (φ (ratio e 0 Q.lower Q.m Q.n))^a * algebraMap A C b := by
  let B := Q.affine
  let ψ : B →ₐ[A] L := (IsScalarTower.toAlgHom A C L).comp φ.toAlgHom
  let : Algebra B L := ψ.toRingHom.toAlgebra
  have : IsFractionRing B L := IsFractionRing.of_ringEquiv_left φ.toRingEquiv (fun _ => rfl)
  have : IsScalarTower k[X] B L := IsScalarTower.of_algebraMap_eq (R := k[X]) (S := B) (A := L) fun a => by
    rw [IsScalarTower.algebraMap_apply k[X] A L, IsScalarTower.algebraMap_apply k[X] A B]
    exact (ψ.commutes _).symm
  have he : e ≠ 0 := fun h => by simp [h] at hP
  have hd := Q.finrank_of_affine_model (L := L) he φ
  obtain ⟨hclasses, _, _, hy⟩ := Q.divisor_pole_data P T hP ψ hd
  have hcomp : φ.toRingEquiv.toRingHom.comp (algebraMap A B) = algebraMap A C :=
    RingHom.ext φ.commutes
  have hredB (J : HeightOneSpectrum A) (hfJ : f ∈ J.asIdeal) :
      (J.asIdeal.map (algebraMap A B)).IsRadical := by
    have h := (hred J hfJ).comap φ.toRingEquiv.toRingHom
    rwa [← hcomp, ← Ideal.map_map, Ideal.comap_map_of_bijective φ.toRingEquiv.toRingHom φ.bijective] at h
  have hgB : φ.symm g ∣ algebraMap A B f := by simpa only [φ.symm.commutes] using map_dvd φ.symm hg
  have hc : ((T.point.valuation L).comap ψ.toRingHom (φ.symm g)).log <
      ((T.point.valuation L).comap ψ.toRingHom (endpoint e 0 Q.lower Q.m Q.n)).log := by
    change (T.point.valuation L (algebraMap C L (φ (φ.symm g)))).log < _
    rw [φ.apply_symm_apply]
    exact hcut
  have hgrowthB : (2 : ℝ) * ((T.point.valuation L).comap ψ.toRingHom (algebraMap A B f)).log <
      Q.m * (((T.point.valuation L).comap ψ.toRingHom (algebraMap A B e)).log : ℝ) := by
    change (2 : ℝ) * (T.point.valuation L (algebraMap C L (φ (algebraMap A B f)))).log <
      Q.m * ((T.point.valuation L (algebraMap C L (φ (algebraMap A B e)))).log : ℝ)
    rw [show φ (algebraMap A B f) = algebraMap A C f from φ.commutes f,
      show φ (algebraMap A B e) = algebraMap A C e from φ.commutes e]
    exact hgrowth
  obtain ⟨b, a, hb, ha, h⟩ := CurveDivisorSupport.ordinary_descent k e 0 Q.lower Q.m_pos he hunit
    Q.degree_lt T hclasses hy
    hf hgB hc hM hgrowthB hredB hR
  refine ⟨b, a, hb, ha, ?_⟩
  simpa only [φ.apply_symm_apply, map_mul, map_pow, φ.commutes] using congrArg φ h

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

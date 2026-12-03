import HereditaryAtomicity.PrimeCounterexample.CurveDivisorCutoffs
import HereditaryAtomicity.PrimeCounterexample.CurveModelDivisor
import HereditaryAtomicity.PrimeCounterexample.CurveStageData
import HereditaryAtomicity.PrimeCounterexample.CurveStageDedekind

/-! # Descent of an actual divisor across a scheduled ordinary step

At a sufficiently late round, a divisor smaller than one in the normalized
pole size is an old divisor times a bounded power of the scheduled ratio.
Only the finite-place tests on the zero set of the fixed dividend remain.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open OrdinaryPresentation CharTwoCounterexample IsDedekindDomain SmallDivisorDescent DivisorCutoff
open scoped Polynomial WithZero

variable {p : ℕ} [Fact p.Prime]
local instance (S : Stage (CurveSeed.Ring p) (CommonField p) p) :
    FunctionField (ZMod p) (FractionRing S.ring) := functionField_of_stage p S

attribute [local instance] Stage.dedekind

private theorem descend_at_fractionfields {A B K L ι : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Field K] [Field L] [Fintype ι]
    [Algebra (CurveSeed.Ring p) A] [Algebra (CurveSeed.Ring p) B]
    [Algebra (CurveSeed.Ring p) K] [Algebra (CurveSeed.Ring p) L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [IsScalarTower (CurveSeed.Ring p) A K] [IsScalarTower (CurveSeed.Ring p) B L]
    [Algebra (RatFunc (ZMod p)) K] [Algebra (RatFunc (ZMod p)) L]
    [IsScalarTower (CurveSeed.Ring p) (RatFunc (ZMod p)) K]
    [IsScalarTower (CurveSeed.Ring p) (RatFunc (ZMod p)) L]
    [FunctionField (ZMod p) K] [FunctionField (ZMod p) L]
    [Algebra.IsSeparable (RatFunc (ZMod p)) K] [Algebra.IsSeparable (RatFunc (ZMod p)) L]
    [Module.Finite (CurveSeed.Ring p) A] [FaithfulSMul (CurveSeed.Ring p) A]
    (i : A →ₐ[CurveSeed.Ring p] B) (hi : Function.Injective i)
    (P : OnePole.RationalInfinity (ZMod p) K) (upper : OnePole.RationalInfinity (ZMod p) L) {e : A}
    {I : ι ↪ Ideal A} {U : Finset (AlgebraicClosure (ZMod p))ˣ} {r : ℕ}
    (Q : CurveEquation p e (P.point.valuation K) I U r)
    (hP : 0 < (P.point.valuation K (algebraMap A K e)).log)
    (φ : Q.affine ≃ₐ[CurveSeed.Ring p] B) (hbase : ∀ a : A, φ (algebraMap A Q.affine a) = i a)
    (hunit : ¬ IsUnit e) {f : A} (hf : f ≠ 0) {d : B} (hd : d ∣ i f)
    (hcut : (upper.point.valuation L (algebraMap B L d)).log <
      (upper.point.valuation L (algebraMap B L (φ (endpoint e 0 Q.lower Q.m Q.n)))).log)
    {N : ℕ} (hM : 2*Q.m*N ≤ Q.m+Q.n)
    (hgrowth : (2 : ℝ) * (upper.point.valuation L (algebraMap B L (i f))).log <
      Q.m * ((upper.point.valuation L (algebraMap B L (i e))).log : ℝ))
    (hred : ∀ P : HeightOneSpectrum A, f ∈ P.asIdeal → (P.asIdeal.map i.toRingHom).IsRadical)
    (hR : ∀ P : HeightOneSpectrum A, f ∈ P.asIdeal → ord P f ≤ N) :
    ∃ (b : A) (a : ℕ), b ∣ f ∧ a ≤ N ∧ d = (φ (ratio e 0 Q.lower Q.m Q.n))^a * i b := by
  let j := (algebraMap B L).comp i.toRingHom
  have hj : Function.Injective j := (IsFractionRing.injective B L).comp hi
  let g : K →+* L := IsFractionRing.lift hj
  let : Algebra K L := g.toAlgebra
  have hg (a : A) : algebraMap K L (algebraMap A K a) = algebraMap B L (i a) :=
    IsFractionRing.lift_algebraMap hj a
  have : IsScalarTower (CurveSeed.Ring p) K L :=
    IsScalarTower.of_algebraMap_eq (R := CurveSeed.Ring p) (S := K) (A := L) fun c => by
      rw [IsScalarTower.algebraMap_apply (CurveSeed.Ring p) A K, hg, i.commutes,
        ← IsScalarTower.algebraMap_apply (CurveSeed.Ring p) B L]
  have := ratFunc_tower_of_seed p (F := K) (G := L)
  let : Algebra A B := i.toRingHom.toAlgebra
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective ..).mpr hi
  let : Algebra A L := j.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := L) fun _ => rfl
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := K) (A := L) fun a => (hg a).symm

  have : IsScalarTower (CurveSeed.Ring p) A B := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  have : IsScalarTower (CurveSeed.Ring p) A L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap (CurveSeed.Ring p) L c = algebraMap B L (i (algebraMap (CurveSeed.Ring p) A c))
    rw [i.commutes, ← IsScalarTower.algebraMap_apply]
  let fA : Q.affine ≃ₐ[A] B := AlgEquiv.ofRingEquiv (f := φ.toRingEquiv) hbase
  have he : e ≠ 0 := fun h => by simp [h] at hP
  let : IsDomain Q.affine := Q.affine_domain hP
  let : Module.Finite A Q.affine := Module.Finite.of_basis (signedBasis e 0 Q.lower he Q.m_pos Q.degree_lt)
  let : IsIntegrallyClosed Q.affine := IsIntegrallyClosed.of_equiv φ.symm.toRingEquiv
  have := IsNoetherianRing.of_finite A Q.affine
  have := Ring.DimensionLEOne.of_isIntegral A Q.affine
  let : IsDedekindDomain Q.affine := (isDedekindDomain_iff Q.affine (FractionRing Q.affine)).mpr
    ⟨inferInstance, inferInstance, inferInstance, (isIntegrallyClosed_iff _).mp inferInstance⟩
  exact Q.model_divisor_descent P upper hP hunit fA hf hd hcut hM hgrowth hred hR

set_option maxHeartbeats 900000 in
/-- For the two actual scheduled stages, all upper pole-class, norm-degree,
growth and lattice hypotheses of the ordinary divisor theorem follow from
the ordinary equation, its rational infinities and the cutoff index. -/
theorem CurveEquation.embedded_ordinary_divisor_descent
    (S T : Stage (CurveSeed.Ring p) (CommonField p) p) (H : StageData p S) (H' : StageData p T)
    {ι : Type*} [Fintype ι] {I : ι ↪ Ideal S.ring} {U : Finset (AlgebraicClosure (ZMod p))ˣ} {j : ℕ}
    (Q : CurveEquation p S.endpoint (H.infinity.point.valuation (FractionRing S.ring)) I U j)
    (hST : S.ring ≤ T.ring) (φ : Q.affine ≃ₐ[CurveSeed.Ring p] T.ring)
    (hx : φ (endpoint S.endpoint 0 Q.lower Q.m Q.n) = T.endpoint)
    (hy : φ (ratio S.endpoint 0 Q.lower Q.m Q.n) = T.ratio)
    (hbase : ∀ a : S.ring, (φ (algebraMap S.ring Q.affine a) : CommonField p) = a)
    {f : S.ring} (hf : f ≠ 0) {g : T.ring} (hg : g ∣ Subalgebra.inclusion hST f)
    (hsmall : T.poleLength.degree g < 1) (hold : 1 ≤ S.poleLength.degree S.endpoint)
    (hnew : 1 ≤ T.poleLength.degree T.endpoint)
    {first N : ℕ} (hi : ordinaryDivisorCutoff first N (S.poleLength.degree f) < j)
    (hred : ∀ P : HeightOneSpectrum S.ring, f ∈ P.asIdeal →
      (P.asIdeal.map (Subalgebra.inclusion hST).toRingHom).IsRadical)
    (hR : ∀ P : HeightOneSpectrum S.ring, f ∈ P.asIdeal → ord P f ≤ N) :
    ∃ (b : S.ring) (a : ℕ), b ∣ f ∧ a ≤ N ∧
      (g : CommonField p) = b * (T.ratio : CommonField p)^a := by
  let := S.finite
  have : FaithfulSMul (CurveSeed.Ring p) S.ring :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (fun _ _ h => seedMap_injective p (congrArg Subtype.val h))
  have hg0 := ne_zero_of_dvd_ne_zero ((map_ne_zero_iff _ (Subalgebra.inclusion_injective hST)).mpr hf) hg
  obtain ⟨_, hM, hcut, hgrowth⟩ := Q.ordinary_divisor_cutoffs S T H'.infinity hST f hf g hg0 hsmall hold hnew hi
  have hunit : ¬ IsUnit S.endpoint := fun h => by
    have hz := S.poleLength.map_unit _ h
    linarith
  rw [← hx] at hcut
  obtain ⟨b, a, hb, ha, heq⟩ := descend_at_fractionfields (Subalgebra.inclusion hST)
    (Subalgebra.inclusion_injective hST) H.infinity H'.infinity Q H.positive φ
    (fun a => Subtype.ext (hbase a)) hunit hf hg hcut hM hgrowth hred hR
  rw [hy] at heq
  exact ⟨b, a, hb, ha, (congrArg (fun x : T.ring => (x : CommonField p)) heq).trans (mul_comm ..)⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

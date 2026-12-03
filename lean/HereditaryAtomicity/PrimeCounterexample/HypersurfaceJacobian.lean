import HereditaryAtomicity.PrimeCounterexample.MixedNormality
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Smooth.Locus

/-! # A Jacobian chart for one equation in a smooth algebra -/

namespace HereditaryAtomicity.PrimeCounterexample.HypersurfaceJacobian

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]

/-- In a smooth algebra, the quotient by one equation is smooth where a
derivative of the equation is a unit. The derivation may use the old base
coordinates as well as a newly adjoined variable. -/
theorem smooth_away_derivative [Algebra.Smooth k S] (h : S) (d : Derivation k S S) :
    Algebra.Smooth k (Localization.Away (Ideal.Quotient.mk (Ideal.span {h}) (d h))) := by
  let I := Ideal.span ({h} : Set S)
  let Q := S ⧸ I
  let q := Ideal.Quotient.mkₐ k I
  let a : Q := q (d h)
  let L := Localization.Away a
  let loc := IsScalarTower.toAlgHom k Q L
  have hu : IsUnit (loc a) := IsLocalization.Away.algebraMap_isUnit a
  have : Algebra.FinitePresentation k Q := Algebra.FinitePresentation.quotient
    (Submodule.fg_span (Set.finite_singleton h))
  have : Algebra.FinitePresentation Q L := IsLocalization.Away.finitePresentation a
  change Algebra.Smooth k L
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_, Algebra.FinitePresentation.trans k Q L⟩
  intro B _ _ J hJ φ
  obtain ⟨G, hG⟩ := Algebra.FormallySmooth.comp_surjective k S J hJ (φ.comp (loc.comp q))
  have modJ (s : S) : Ideal.Quotient.mk J (G s) = φ (loc (q s)) := DFunLike.congr_fun hG s
  have hf : G h ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [modJ, show q h = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),
      map_zero, map_zero]
  have hnil : IsNilpotent J := ⟨2, hJ⟩
  have hunit : IsUnit (G (d h)) := hnil.isUnit_quotient_mk_iff.mp (by rw [modJ]; exact hu.map φ)
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hunit
  -- Correct the arbitrary lift by a derivation taking values in the square-zero ideal.
  let δ (s : S) := G h * (G (d s) * b)
  have hδ (s : S) : δ s ∈ J := J.mul_mem_right _ hf
  have hδmul (x y : S) : δ (x*y) = G x * δ y + G y * δ x := by
    simp only [δ, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    ring
  have hδ2 (x y : S) : δ x * δ y = 0 := by
    simpa only [← pow_two, hJ, Submodule.mem_bot] using Ideal.mul_mem_mul (hδ x) (hδ y)
  let H : S →ₐ[k] B := {
    toFun := fun s => G s - δ s
    map_zero' := by simp [δ]
    map_one' := by simp [δ]
    map_add' := fun x y => by simp only [δ, map_add]; ring
    map_mul' := fun x y => by rw [hδmul, map_mul]; linear_combination -(hδ2 x y)
    commutes' := fun r => by simp [δ] }
  have hkill : I ≤ RingHom.ker H.toRingHom := by
    apply Ideal.span_le.mpr
    intro z hz
    have heq : z = h := hz
    subst z
    change G h - δ h = 0
    simp [δ, hb]
  let H' := Ideal.Quotient.liftₐ I H hkill
  have hred (s : S) : Ideal.Quotient.mk J (H' (q s)) = φ (loc (q s)) := by
    change Ideal.Quotient.mk J (G s - δ s) = _
    rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (hδ s), sub_zero, modJ]
  have hunit' : IsUnit (H' a) := by
    apply hnil.isUnit_quotient_mk_iff.mp
    change IsUnit (Ideal.Quotient.mk J (H' (q (d h))))
    rw [hred]
    exact hu.map φ
  refine ⟨IsLocalization.Away.liftAlgHom a hunit', IsLocalization.algHom_ext (Submonoid.powers a) ?_⟩
  apply AlgHom.ext
  intro z
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk J (IsLocalization.Away.lift a hunit' (algebraMap Q L (q s))) = _
  rw [IsLocalization.Away.lift_eq]
  exact hred s

/-- The local ring at every prime in the derivative chart of an integral
hypersurface over a field is integrally closed. -/
theorem isIntegrallyClosed_atPrime_of_derivative {K : Type*} [Field K] [Algebra K S]
    [Algebra.Smooth K S] (h : S) [IsDomain (S ⧸ Ideal.span {h})] (d : Derivation K S S)
    (P : Ideal (S ⧸ Ideal.span {h})) [P.IsPrime] (hP : Ideal.Quotient.mk _ (d h) ∉ P) :
    IsIntegrallyClosed (Localization.AtPrime P) := by
  have : Algebra.FinitePresentation K (S ⧸ Ideal.span {h}) := Algebra.FinitePresentation.quotient
    (Submodule.fg_span (Set.finite_singleton h))
  have hsm := (Algebra.basicOpen_subset_smoothLocus_iff (R := K)
    (f := Ideal.Quotient.mk (Ideal.span {h}) (d h))).mpr (smooth_away_derivative h d).formallySmooth
  have : Algebra.IsSmoothAt K P := hsm
    (show (⟨P, inferInstance⟩ : PrimeSpectrum _) ∈ PrimeSpectrum.basicOpen _ from hP)
  exact MixedNormality.isIntegrallyClosed_atPrime_of_isSmoothAt (k := K) P

end HereditaryAtomicity.PrimeCounterexample.HypersurfaceJacobian

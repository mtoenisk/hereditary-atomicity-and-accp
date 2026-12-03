import HereditaryAtomicity.AffinePerfection.NormalBoundaryOpen
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Jacobson.Ring

/-! # Evaluating the normalization of a divisor over its original label field

A single conductor denominator puts the normalization inside the coordinate
ring of a normal principal open. At a closed point on this open the evaluation
therefore extends to the normalization with the same residue field.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorEvaluation

open AffinePerfection
open scoped nonZeroDivisors

/-- Finiteness of the normalization in an arbitrary identified fraction
field of the affine coordinate ring. -/
theorem finite_normalization (k D K : Type*) [Field k] [CommRing D] [IsDomain D]
    [Algebra k D] [Algebra.FiniteType k D] [Field K] [Algebra D K] [IsFractionRing D K]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] :
    Module.Finite D (integralClosure D K) := by
  have := finite_normalization_of_affine k D p
  let e := IsLocalization.algEquiv (nonZeroDivisors D) (FractionRing D) K
  let g := ((integralClosure D (FractionRing D)).equivMapOfInjective e.toAlgHom e.injective).trans
    (Subalgebra.equivOfEq _ _ (integralClosure_map_algEquiv e))
  exact Module.Finite.equiv g.toLinearEquiv

/-- On one normal principal open, every evaluation extends over the
normalization without any extension of its target field. -/
theorem exists_extension_open (k D K : Type*) [Field k] [CommRing D] [IsDomain D]
    [Algebra k D] [Algebra.FiniteType k D] [Field K] [Algebra D K] [IsFractionRing D K]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] :
    ∃ c : D, c ≠ 0 ∧ IsIntegrallyClosed (Localization.Away c) ∧
      ∀ {E : Type*} [Field E] (u : D →+* E), u c ≠ 0 →
        ∃ v : integralClosure D K →+* E, v.comp (algebraMap D _) = u := by
  obtain ⟨c,hc,hclear⟩ := exists_normalization_conductor_of_affine k D p
  refine ⟨c,hc,isIntegrallyClosed_away_of_dvd_conductor c hclear hc (dvd_refl c) _,?_⟩
  let e := IsLocalization.algEquiv (nonZeroDivisors D) (FractionRing D) K
  have hM : Submonoid.powers c ≤ nonZeroDivisors D :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hc)
  let U := Localization.subalgebra.ofField K (Submonoid.powers c) hM
  have hin : integralClosure D K ≤ U := by
    intro x hx
    change IsIntegral D x at hx
    let z : integralClosure D (FractionRing D) := ⟨e.symm x, hx.map e.symm.toAlgHom⟩
    obtain ⟨a,ha⟩ := hclear z
    have he : algebraMap D K a = algebraMap D K c * x := by
      simpa only [map_mul, AlgEquiv.commutes, z, AlgEquiv.apply_symm_apply] using congrArg e ha
    refine ⟨a,c,Submonoid.mem_powers c,?_⟩
    rw [he, mul_comm (algebraMap D K c) x, mul_assoc, mul_inv_cancel₀, mul_one]
    exact (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr hc
  intro E _ u hu
  let f : U →+* E := IsLocalization.Away.lift c (g := u) (isUnit_iff_ne_zero.mpr hu)
  let j := Subalgebra.inclusion hin
  refine ⟨f.comp j.toRingHom,?_⟩
  ext x
  change f (j (algebraMap D (integralClosure D K) x)) = u x
  rw [j.commutes]
  exact IsLocalization.Away.lift_eq c _ x

/-- A closed point preserving the vanishing status of the specified
dividend. Its residue map extends from the divisor to its normalization
surjectively onto the very same finite field. -/
theorem exists_divisor_evaluation {k A : Type*} [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime] (H : A) :
    ∃ M : Ideal (A ⧸ P), M.IsMaximal ∧ Finite ((A ⧸ P) ⧸ M) ∧
      ∃ v : integralClosure (A ⧸ P) P.ResidueField →+* ((A ⧸ P) ⧸ M),
        v.comp (algebraMap (A ⧸ P) _) = Ideal.Quotient.mk M ∧ Function.Surjective v ∧
          (Ideal.Quotient.mk M (Ideal.Quotient.mk P H) = 0 ↔ H ∈ P) := by
  classical
  let D := A ⧸ P
  let H' : D := Ideal.Quotient.mk P H
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  obtain ⟨c,hc,_,hext⟩ := exists_extension_open k D P.ResidueField (ringChar k)
  let t := c * (if H' = 0 then 1 else H')
  have ht : t ≠ 0 := mul_ne_zero hc (by split <;> simp_all)
  have : IsJacobsonRing D := isJacobsonRing_of_finiteType (A := k)
  have hrad : t ∉ (⊥ : Ideal D).jacobson := by
    rw [← Ideal.radical_eq_jacobson, Ideal.radical_bot_of_isReduced]
    exact ht
  obtain ⟨M, hM, hm⟩ : ∃ M : Ideal D, M.IsMaximal ∧ t ∉ M := by
    by_contra! hall
    exact hrad (Ideal.mem_sInf.mpr fun I hI => hall I hI.2)
  let : M.IsMaximal := hM
  let : Field (D ⧸ M) := Ideal.Quotient.field M
  let : Module.Finite k (D ⧸ M) := finite_of_finite_type_of_isJacobsonRing k _
  let u := Ideal.Quotient.mk M
  have hc' : u c ≠ 0 := fun h => hm (M.mul_mem_right _ (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨v,hv⟩ := hext u hc'
  have hs : Function.Surjective v := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨_, DFunLike.congr_fun hv a⟩
  refine ⟨M,hM,Module.finite_of_finite k,v,hv,hs,?_⟩
  change u H' = 0 ↔ H ∈ P
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change u H' = 0 ↔ H' = 0
  refine ⟨fun hz => ?_,fun hz => by rw [hz,map_zero]⟩
  by_contra h
  apply hm
  simpa only [t,ite_eq_right h] using M.mul_mem_left c (Ideal.Quotient.eq_zero_iff_mem.mp hz)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorEvaluation

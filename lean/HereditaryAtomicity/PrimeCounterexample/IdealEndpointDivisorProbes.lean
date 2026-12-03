import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorEvaluation
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointPointTests

/-! # Finite lists of evaluations certifying the marked divisor arithmetic

On each divisor invert one element of the conductor of its normalization.
A geometric point chosen on this open can subsequently be evaluated in
any field containing its coordinates. The list is independent of the
transverse value, tagged polynomial, degree parameters and final cubic.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees

open Polynomial AffinePerfection
open scoped Polynomial

noncomputable section

/-- The three arithmetic conditions of a protected marked chart. -/
abbrev ResidueTests {A L : Type*} [CommRing A] [Field L] (π : A →+* L)
    (H W : A) (F : A[X]) (m n q : ℕ) :=
  let G := protectedPolynomial (π H) (π H) (π W) (F.map π) m n q
  (π H = 0 → π W - (F.map π).coeff 0 ≠ 0 ∧ (m : L) ≠ 0) ∧ Irreducible G ∧ G.Separable

/-- An evaluation extending to the normalization of a prime divisor
tests irreducibility over the actual residue field of its generic point. -/
theorem residue_tests_of_normalization_point {A E : Type*} [CommRing A] [Field E] [PerfectField E]
    (P : Ideal A) [P.IsPrime] (v : A →+* E)
    (u : integralClosure (A ⧸ P) P.ResidueField →+* E)
    (hu : u.comp ((algebraMap (A ⧸ P) (integralClosure (A ⧸ P) P.ResidueField)).comp
      (Ideal.Quotient.mk P)) = v)
    (H W : A) (F : A[X]) {m n q : ℕ} (hn : 1 < n) (hF : F.natDegree < n)
    (hm : (m : E) ≠ 0) (hbranch : v H = 0 → H ∈ P)
    (hi : Irreducible (protectedPolynomial (v H) (v H) (v W) (F.map v) m n q)) :
    ResidueTests (algebraMap A P.ResidueField) H W F m n q := by
  let D := A ⧸ P
  let L := P.ResidueField
  let N := integralClosure D L
  let j := (algebraMap D N).comp (Ideal.Quotient.mk P)
  let π := algebraMap N L
  let : IsFractionRing N L := integralClosure.isFractionRing_of_finite_extension L L
  let : IsIntegrallyClosed N := IsIntegrallyClosed.of_isIntegrallyClosedIn N L
  have hc : π.comp j = algebraMap A L := by
    ext a
    change algebraMap D L (Ideal.Quotient.mk P a) = _
    exact P.algebraMap_quotient_residueField_mk a
  have hu' : u.comp j = v := hu
  have hu₀ (a) : u (j a) = v a := DFunLike.congr_fun hu' a
  have hz (h : u (j H) = 0) : j H = 0 := by
    change algebraMap D N (Ideal.Quotient.mk P H) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hbranch (hu₀ H ▸ h)),map_zero]
  have h := protected_tests_of_finite_point (L := L) u (j H) (j W) (F.map j)
    hn (natDegree_map_le.trans_lt hF) hm hz (by simpa only [hu₀,Polynomial.map_map,hu'] using hi)
  change ResidueTests π (j H) (j W) (F.map j) m n q at h
  have hh : ResidueTests (π.comp j) H W F m n q := by
    simpa only [ResidueTests, RingHom.comp_apply, Polynomial.map_map] using h
  exact hc ▸ hh

/-- A probe tests a later polynomial in any perfect coefficient field
containing its geometric coordinates. -/
def CertifiesResidueTests {A Ω : Type*} [CommRing A] [Field Ω] (P : Ideal A) [P.IsPrime]
    (v : A →+* Ω) (H : A) : Prop :=
      ∀ {E : Type*} [Field E] [PerfectField E] (i : E →+* Ω) (s : A →+* E),
        i.comp s = v → ∀ (W : A) (F : A[X]) {m n q : ℕ}, 1 < n → F.natDegree < n →
          (m : E) ≠ 0 → Irreducible (protectedPolynomial (s H) (s H) (s W) (F.map s) m n q) →
          ResidueTests (algebraMap A P.ResidueField) H W F m n q

/-- A single point on a selected divisor, chosen before the coefficients,
certifies all later tests in any perfect field realizing its coordinates. -/
theorem exists_arithmetic_probe {k A Ω : Type*} [Field k] [Finite k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (P : Ideal A) [P.IsPrime] (H : A) :
    ∃ v : A →ₐ[k] Ω, P ≤ RingHom.ker v.toRingHom ∧ (v H = 0 ↔ H ∈ P) ∧
      CertifiesResidueTests P v.toRingHom H := by
  let D := A ⧸ P
  obtain ⟨M,hM,_,z,hz,_,hb⟩ := IdealEndpointDivisorEvaluation.exists_divisor_evaluation (k := k) P H
  let : M.IsMaximal := hM
  let B := D ⧸ M
  let : Field B := Ideal.Quotient.field M
  let : Module.Finite k B := finite_of_finite_type_of_isJacobsonRing k B
  let ι : B →ₐ[k] Ω := IsAlgClosed.lift
  let v := (ι.comp (Ideal.Quotient.mkₐ k M)).comp (Ideal.Quotient.mkₐ k P)
  have hP : P ≤ RingHom.ker v.toRingHom := by
    intro a ha
    change ι (Ideal.Quotient.mk M (Ideal.Quotient.mk P a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero,map_zero]
  have hv : v H = 0 ↔ H ∈ P := ((map_eq_zero_iff ι ι.injective)).trans hb
  refine ⟨v,hP,hv,?_⟩
  intro E _ _ i s hs W F m n q hn hd hm hi
  have hs₀ (a) : i (s a) = v a := DFunLike.congr_fun hs a
  have hsP : P ≤ RingHom.ker s := fun a ha => i.injective (by rw [map_zero,hs₀]; exact hP ha)
  let sD := Ideal.Quotient.lift P s hsP
  have hsD (a : D) : i (sD a) = ι (Ideal.Quotient.mk M a) := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact hs₀ x
  have hsM : M ≤ RingHom.ker sD := by
    intro a ha
    apply i.injective
    rw [map_zero,hsD,Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  let j := Ideal.Quotient.lift M sD hsM
  apply residue_tests_of_normalization_point P s (j.comp z) _ H W F hn hd hm
    (fun h => hv.mp ((hs₀ H).symm.trans (by rw [h,map_zero]))) hi
  ext a
  exact congrArg j (DFunLike.congr_fun hz (Ideal.Quotient.mk P a))

/-- The point requests for a finite list of old divisors can all be fixed
on the arithmetic stage before the constants and cubic are chosen. -/
theorem finite_arithmetic_probes {k A D Ω : Type*} [Field k] [Finite k] [CommRing A] [CommRing D]
    [Algebra k D] [Algebra.FiniteType k D] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (j : A →+* D)
    (S : Finset (HeightOnePoint D)) (H : D) :
    ∃ points : Finset (A →+* Ω), ∀ P ∈ S, ∃ v : D →ₐ[k] Ω, v.toRingHom.comp j ∈ points ∧
      P.val.asIdeal ≤ RingHom.ker v.toRingHom ∧ (v H = 0 ↔ H ∈ P.val.asIdeal) ∧
      CertifiesResidueTests P.val.asIdeal v.toRingHom H := by
  classical
  choose v hv using fun P : S => exists_arithmetic_probe (k := k) (Ω := Ω) P.val.val.asIdeal H
  refine ⟨Finset.univ.image (fun P : S => (v P).toRingHom.comp j),?_⟩
  intro P hP
  exact ⟨v ⟨P,hP⟩, Finset.mem_image.mpr ⟨⟨P,hP⟩,Finset.mem_univ _,rfl⟩, hv ⟨P,hP⟩⟩

end
end HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees

import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryChoice
import HereditaryAtomicity.PrimeCounterexample.CurveFirstStep
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibres
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Geometry of the selected fixed-field ordinary cover

Irreducibility at protected closed points gives the separability required
for smoothness. The Artinian quotient by the old endpoint lets the same
test prove that the new endpoint divisor is reduced.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open Polynomial OrdinaryPresentation
open scoped Polynomial WithZero

variable {p : ℕ} [Fact p.Prime]
variable {A K ι : Type*} [CommRing A] [Field K] [Algebra A K] [Fintype ι]
variable {e : A} {v : Valuation K ℤᵐ⁰} {I : ι ↪ Ideal A}
variable {twists : Finset (AlgebraicClosure (ZMod p))ˣ} {round : ℕ}
variable (Q : CurveEquation p e v I twists round)

abbrev CurveEquation.affine := Ring e 0 Q.lower Q.m Q.n

theorem CurveEquation.affine_domain [IsDomain A] [IsFractionRing A K]
    (hP : 0 < (v (algebraMap A K e)).log) : IsDomain Q.affine := by
  have he : algebraMap A K e ≠ 0 := fun h => by simp [h] at hP
  have heA : e ≠ 0 := fun h => he (by simp [h])
  apply CurveFirstStep.isDomain_of_irreducible_generic (K := K) e 0 Q.lower heA Q.m_pos Q.degree_lt
  rw [CurveFirstStep.map_ratioEliminant, map_zero]
  exact OrdinaryInfinity.irreducible_ratioEliminant v Q.m_pos
    (natDegree_map_le.trans_lt Q.degree_lt) he
    (OrdinaryInfinity.coprime_constant_pole_of_prime v Q.prime Q.m_pos
      (Int.natAbs_pos.mpr hP.ne') Q.newtonDegree) Q.side

theorem CurveEquation.residue_separable [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A]
    {i : ι} (hI : (I i).IsMaximal) :
    (ordinarySpecialization (Ideal.Quotient.mk (I i) e) (Q.lower.map (Ideal.Quotient.mk (I i)))
      Q.m Q.n).Separable := by
  let := hI
  let : Field (A ⧸ I i) := Ideal.Quotient.field (I i)
  have : Module.Finite (ZMod p) (A ⧸ I i) := finite_of_finite_type_of_isJacobsonRing (ZMod p) _
  let : Finite (A ⧸ I i) := Module.finite_of_finite (ZMod p)
  exact PerfectField.separable_of_irreducible (Q.irreducible i)

private theorem specialize_map {L E : Type*} [CommRing L] [CommRing E]
    (f : L →+* E) (hf : Function.Injective f) (a : L) (F : L[X]) (m n : ℕ) :
    (ordinarySpecialization a F m n).map f = ordinarySpecialization (f a) (F.map f) m n := by
  by_cases h : a = 0
  · simp [ordinarySpecialization, h]
  · simp [ordinarySpecialization, h, (map_ne_zero_iff _ hf).mpr h,
      CurveFirstStep.map_ratioEliminant]

theorem CurveEquation.specialize_separable [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A]
    {E : Type*} [Field E] (φ : A →+* E) {i : ι} (hI : (I i).IsMaximal)
    (hφ : RingHom.ker φ = I i) :
    (ordinarySpecialization (φ e) (Q.lower.map φ) Q.m Q.n).Separable := by
  let g := pointResidueHom φ hφ
  have h := (Q.residue_separable hI).map (f := g)
  rw [specialize_map g (pointResidueHom_injective φ hφ), Polynomial.map_map] at h
  exact h

private theorem geometric_ker_maximal {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] (α : A →ₐ[k] AlgebraicClosure k) : (RingHom.ker α.toRingHom).IsMaximal := by
  let := α.toRingHom.toAlgebra
  let : IsScalarTower k A (AlgebraicClosure k) := IsScalarTower.of_algebraMap_eq' α.comp_algebraMap.symm
  let := Algebra.IsIntegral.tower_top (S := A) (T := AlgebraicClosure k) k
  exact Algebra.ker_algebraMap_isMaximal_of_isIntegral A (AlgebraicClosure k)

section Protected

variable [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A]
variable (hI : ∀ i, (I i).IsMaximal)
variable (hcover : ∀ T : Ideal A, T.IsMaximal → e ∈ T ∨ CriticalAtIdeal (ZMod p) T e →
  ∃ i, T = I i)

include hI hcover

theorem CurveEquation.affine_smooth [Algebra.Smooth (ZMod p) A] [CharP A p] :
    Algebra.Smooth (ZMod p) Q.affine := by
  apply smooth_of_protected_fibres (k := ZMod p) p e 0 Q.lower Q.m_pos
    (Nat.zero_le _ |>.trans_lt Q.degree_lt)
    (fun h => Q.tame ((ZMod.natCast_eq_zero_iff _ _).mp h)) Q.powers (fun d => d.map_zero)
  · intro α he
    obtain ⟨i, hi⟩ := hcover _ (geometric_ker_maximal α) (.inl he)
    have hs := Q.specialize_separable α.toRingHom (hI i) hi
    refine ⟨by rw [← coeff_zero_eq_eval_zero, coeff_map, Q.constant]; simp, ?_⟩
    have hzero : α.toRingHom e = 0 := he
    simpa only [ordinarySpecialization, ite_eq_left hzero, map_zero, sub_zero] using hs
  · intro α he hc
    obtain ⟨i, hi⟩ := hcover _ (geometric_ker_maximal α)
      (.inr ((criticalAt_iff_criticalAtIdeal_ker α e).mp hc))
    have hs := Q.specialize_separable α.toRingHom (hI i) hi
    have hnz : α.toRingHom e ≠ 0 := he
    rw [ordinarySpecialization, ite_eq_right hnz] at hs
    rw [map_zero]
    exact hs

theorem CurveEquation.endpoint_radical [IsArtinianRing (A ⧸ Ideal.span {e})]
    (he : (Ideal.span ({e} : Set A)).IsRadical) :
    (Ideal.span {endpoint e 0 Q.lower Q.m Q.n}).IsRadical := by
  apply endpointDivisor_isRadical e 0 Q.lower Q.m_pos he Q.degree_lt
  intro M
  let J := Ideal.span ({e} : Set A)
  let L := (A ⧸ J) ⧸ M.asIdeal
  let : Field L := Ideal.Quotient.field M.asIdeal
  let φ : A →+* L := (Ideal.Quotient.mk M.asIdeal).comp (Ideal.Quotient.mk J)
  have hs : Function.Surjective φ := (Ideal.Quotient.mk_surjective).comp Ideal.Quotient.mk_surjective
  have hφe : φ e = 0 := by
    change Ideal.Quotient.mk M.asIdeal (Ideal.Quotient.mk (Ideal.span {e}) e) = 0
    rw [Ideal.Quotient.mk_singleton_self, map_zero]
  obtain ⟨i, hi⟩ := hcover _ (RingHom.ker_isMaximal_of_surjective φ hs) (.inl hφe)
  have hsep := Q.specialize_separable φ (hI i) hi
  rw [Polynomial.map_map]
  change ((endpointZeroPolynomial 0 Q.lower Q.n).map φ).Separable
  simpa [ordinarySpecialization, hφe, endpointZeroPolynomial] using hsep

end Protected

/-- A simple nonempty endpoint divisor prevents a pth root in the affine
fraction field. Normality brings a putative root into the affine ring. -/
theorem primitive_of_radical_nonunit {B : Type*} [CommRing B] [IsDomain B]
    [IsIntegrallyClosed B] {x : B} (hx : x ≠ 0) (hnu : ¬ IsUnit x)
    (hr : (Ideal.span {x}).IsRadical) :
    ∀ y : FractionRing B, y ^ p ≠ algebraMap B _ x := by
  intro y hy
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (Nat.zero_lt_of_lt hp) (hy ▸ isIntegral_algebraMap)
  have hzx : z ^ p = x := IsFractionRing.injective B (FractionRing B) (by simpa only [map_pow] using hy)
  have hz : z ≠ 0 := fun h => hx (by rw [← hzx, h, zero_pow (by omega : p ≠ 0)])
  have hmem : z ^ p ∈ Ideal.span {x} := by rw [hzx]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hr ⟨p, hmem⟩)
  have hprod : z ^ (p-1) * c = 1 := by
    apply mul_left_cancel₀ hz
    rw [← mul_assoc z, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), hzx]
    simpa using hc.symm
  have hu : IsUnit (z ^ (p-1)) := IsUnit.of_mul_eq_one _ hprod
  apply hnu
  rw [← hzx]
  exact ((isUnit_pow_iff (by omega : p-1 ≠ 0)).mp hu).pow p

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

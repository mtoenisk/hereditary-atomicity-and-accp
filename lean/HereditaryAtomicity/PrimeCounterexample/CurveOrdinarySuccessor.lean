import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryGeometry
import HereditaryAtomicity.PrimeCounterexample.CurveScheduleSeed
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# The embedded ordinary successor of the fixed-field schedule

The selected affine presentation is a finite smooth curve with a domain
generic fibre. Its normal affine ring embeds over the old ring in the fixed
separable closure. The two coordinates become the next endpoint and ratio.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open Polynomial OrdinaryPresentation
open scoped Polynomial WithZero

variable (p : ℕ) [Fact p.Prime]
attribute [local instance] FractionRing.liftAlgebra

private theorem powers_injective_of_nonunit {B : Type*} [CommRing B] [IsDomain B]
    (x : B) (hx : x ≠ 0) (hnu : ¬ IsUnit x) : Function.Injective (fun n : ℕ => x ^ n) := by
  suffices h : ∀ i j, i < j → x ^ i ≠ x ^ j from fun i j heq => by
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact (h i j hlt heq).elim
    · exact he
    · exact (h j i hgt heq.symm).elim
  intro i j hlt he
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt.le
  have hpos : d ≠ 0 := by omega
  rw [hd, pow_add] at he
  have hone : x ^ d = 1 := mul_left_cancel₀ (pow_ne_zero i hx) (he.symm.trans (mul_one _).symm)
  exact hnu (isUnit_of_dvd_unit (dvd_pow_self x hpos) (hone ▸ isUnit_one))

private theorem radical_map_equiv {A B : Type*} [CommRing A] [CommRing B]
    (φ : A ≃+* B) {x : A} (hx : (Ideal.span {x}).IsRadical) :
    (Ideal.span {φ x}).IsRadical := by
  have h := hx.comap (f := φ.symm)
  rwa [Ideal.comap_symm, Ideal.map_span, Set.image_singleton] at h

private theorem separable_of_degree {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP K p] {d : ℕ} (hd : Module.finrank K L = d) (hprime : d.Prime) (hne : d ≠ p) :
    Algebra.IsSeparable K L := by
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (hd ▸ hprime.pos)
  apply (isSeparable_iff_finInsepDegree_eq_one K L).mpr
  obtain ⟨r, hr⟩ := finInsepDegree_eq_pow K L p
  cases r with
  | zero => simpa using hr
  | succ r =>
    have hdiv : p ∣ d := ⟨Field.finSepDegree K L * p ^ r, by
      rw [← hd, ← Field.finSepDegree_mul_finInsepDegree K L, hr, pow_succ]; ring⟩
    exact ((Nat.dvd_prime hprime).mp hdiv |>.elim (Fact.out : p.Prime).ne_one hne.symm).elim

private theorem embedded_successor {R Ω : Type*} [CommRing R] [IsDomain R] [Field Ω]
    [Algebra R Ω] [FaithfulSMul R Ω] [CharP Ω p] [IsSepClosed Ω]
    [Algebra.IsSeparable (FractionRing R) Ω] (S : Stage R Ω p)
    (B : Type*) [CommRing B] [IsDomain B] [Algebra S.ring B] [FaithfulSMul S.ring B]
    [Algebra R B] [IsScalarTower R S.ring B] [Module.Finite S.ring B]
    [IsIntegrallyClosed B] [Algebra.IsSeparable (FractionRing S.ring) (FractionRing B)]
    (x y : B) (hx : x ≠ 0) (hnu : ¬ IsUnit x) (hr : (Ideal.span {x}).IsRadical)
    (hxy : x*y = algebraMap S.ring B S.endpoint) :
    ∃ T : Stage R Ω p, S.Ordinary T ∧ ∃ f : B ≃ₐ[R] T.ring,
      f x = T.endpoint ∧ f y = T.ratio ∧ (∀ a : S.ring, (f (algebraMap S.ring B a) : Ω) = a) ∧
      (Ideal.span {T.endpoint}).IsRadical := by
  let C := realizedRing S.ring B
  let f := realizedEquiv S.ring B
  let : IsIntegrallyClosed C := normal_realizedRing S.ring B
  let := S.finite
  have hradC := radical_map_equiv f.toRingEquiv hr
  have hneC : f x ≠ 0 := (map_ne_zero_iff f f.injective).mpr hx
  have hnuC : ¬ IsUnit (f x) := fun h => hnu (by simpa using h.map f.symm)
  let T : Stage R Ω p :=
    ⟨C, finite_realizedRing S.ring B, inferInstance, f x, f y,
      (primitive_iff_stage p C (f x)).mpr (primitive_of_radical_nonunit hneC hnuC hradC),
      powers_injective_of_nonunit _ hneC hnuC⟩
  have hbase (a : S.ring) : (f (algebraMap S.ring B a) : Ω) = a := (realize S.ring B).commutes a
  refine ⟨T, ⟨le_realizedRing S.ring B, ?_⟩, f, rfl, rfl, hbase, hradC⟩
  change (S.endpoint : Ω) = (f x : Ω) * (f y : Ω)
  rw [← hbase S.endpoint, ← hxy, map_mul, Subalgebra.coe_mul]

private theorem fraction_degree {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra A B] [FaithfulSMul A B] [Module.Finite A B]
    {m n : ℕ} (hm : 0 < m) (b : Module.Basis (Fin (n+1) ⊕ Fin (m-1)) A B) :
    Module.finrank (FractionRing A) (FractionRing B) = m+n := by
  rw [IsFractionRing.finrank_eq A (FractionRing A) B (FractionRing B), Module.finrank_eq_card_basis b]
  simp; omega

section Embedded

variable {p} {R Ω : Type*} [CommRing R] [IsDomain R] [Ring.DimensionLEOne R]
variable [Field Ω] [Algebra R Ω] [FaithfulSMul R Ω] [CharP Ω p] [IsSepClosed Ω]
variable [Algebra.IsSeparable (FractionRing R) Ω] (S : Stage R Ω p)
variable {ι : Type*} [Fintype ι] {I : ι ↪ Ideal S.ring}
variable {twists : Finset (AlgebraicClosure (ZMod p))ˣ} {round : ℕ}
variable {v : Valuation (FractionRing S.ring) ℤᵐ⁰}
variable (Q : CurveEquation p S.endpoint v I twists round)

local instance stageChar : CharP S.ring p := S.ring.val.toRingHom.charP Subtype.val_injective p

local instance stageConstants : Algebra (ZMod p) S.ring := ZMod.algebra _ _

/-- Geometric points at an old endpoint can choose either the zero ratio
with nonzero endpoint, or the zero endpoint with nonzero ratio. -/
theorem CurveEquation.lifts {A K ι : Type*} [CommRing A] [Field K] [Algebra A K] [Fintype ι]
    {e : A} {v : Valuation K ℤᵐ⁰} {I : ι ↪ Ideal A} {round : ℕ}
    {twists : Finset (AlgebraicClosure (ZMod p))ˣ} (Q : CurveEquation p e v I twists round)
    {E : Type*} [Field E] [IsAlgClosed E] (φ : A →+* E) (he : φ e = 0) :
    (∃ ψ : Q.affine →+* E, ψ.comp (algebraMap A Q.affine) = φ ∧
      ψ (ratio e 0 Q.lower Q.m Q.n) = 0 ∧ ψ (endpoint e 0 Q.lower Q.m Q.n) ≠ 0) ∧
    ∃ ψ : Q.affine →+* E, ψ.comp (algebraMap A Q.affine) = φ ∧
      ψ (endpoint e 0 Q.lower Q.m Q.n) = 0 ∧ ψ (ratio e 0 Q.lower Q.m Q.n) ≠ 0 := by
  let := φ.toAlgebra
  have hn : 0 < Q.n := (Nat.zero_le _).trans_lt Q.degree_lt
  obtain ⟨ψ, hψ⟩ := exists_ratio_zero_lift (k := E) e 0 Q.lower Q.m_pos hn he
  have hne : ψ (endpoint e 0 Q.lower Q.m Q.n) ≠ 0 := by
    intro hz
    have h := congrArg ψ (coordinate_equation e 0 Q.lower Q.m Q.n)
    simp only [map_add, map_pow, hz, hψ, zero_pow Q.m_pos.ne', zero_pow hn.ne',
      zero_add, ← aeval_algHom_apply, ← coeff_zero_eq_aeval_zero', Q.constant] at h
    simp at h
  refine ⟨⟨ψ.toRingHom, ψ.comp_algebraMap, hψ, hne⟩, ?_⟩
  have hdiff : Q.lower.map φ ≠ C (φ 0) := by
    intro h
    have hc := congrArg (fun f : Polynomial E => f.coeff 0) h
    simp [Q.constant] at hc
  obtain ⟨ψ', hx, hy⟩ := exists_endpoint_zero_lift (k := E) e 0 Q.lower Q.m_pos Q.degree_lt he hdiff
  exact ⟨ψ'.toRingHom, ψ'.comp_algebraMap, hx, hy⟩

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Build the actual next ordinary stage. Its new endpoint divisor is
reduced, the old inclusion is preserved, and the output is the selected
two-equation ring in the common separable closure. -/
theorem CurveEquation.exists_ordinary_successor
    [Algebra.Smooth (ZMod p) S.ring] [IsArtinianRing (S.ring ⧸ Ideal.span {S.endpoint})]
    (hP : 0 < (v (algebraMap S.ring (FractionRing S.ring) S.endpoint)).log)
    (hI : ∀ i, (I i).IsMaximal)
    (hcover : ∀ T : Ideal S.ring, T.IsMaximal →
      S.endpoint ∈ T ∨ CriticalAtIdeal (ZMod p) T S.endpoint → ∃ i, T = I i)
    (hrad : (Ideal.span {S.endpoint}).IsRadical)
    (φ : S.ring →+* AlgebraicClosure (ZMod p)) (hφ : φ S.endpoint = 0) :
    ∃ T : Stage R Ω p, S.Ordinary T ∧
      ∃ f : Q.affine ≃ₐ[R] T.ring,
        f (endpoint S.endpoint 0 Q.lower Q.m Q.n) = T.endpoint ∧
        f (ratio S.endpoint 0 Q.lower Q.m Q.n) = T.ratio ∧
        (∀ a : S.ring, (f (algebraMap S.ring Q.affine a) : Ω) = a) ∧
        (Ideal.span {T.endpoint}).IsRadical ∧
        Algebra.Smooth (ZMod p) Q.affine := by
  have he : S.endpoint ≠ 0 := fun h => by simp [h] at hP
  let : IsDomain Q.affine := Q.affine_domain hP
  let basis := signedBasis S.endpoint 0 Q.lower he Q.m_pos Q.degree_lt
  have hf := Module.Free.of_basis basis
  have hfin := Module.Finite.of_basis basis
  let := S.finite
  let : Ring.DimensionLEOne S.ring := Ring.DimensionLEOne.of_isIntegral R S.ring
  let : Ring.DimensionLEOne Q.affine := Ring.DimensionLEOne.of_isIntegral S.ring Q.affine
  let : Algebra.Smooth (ZMod p) Q.affine := Q.affine_smooth hI hcover
  let : IsDedekindDomain Q.affine := isDedekindDomain_of_smooth_curve (ZMod p) Q.affine
  have hd := fraction_degree Q.m_pos basis
  let : CharP (FractionRing S.ring) p := IsFractionRing.charP_of_isFractionRing S.ring p
  have hs := separable_of_degree p hd Q.prime Q.different
  let x := endpoint S.endpoint 0 Q.lower Q.m Q.n
  let y := ratio S.endpoint 0 Q.lower Q.m Q.n
  have hxy : x * y = algebraMap S.ring Q.affine S.endpoint := mul_coordinates ..
  have hx : x ≠ 0 := left_ne_zero_of_mul (hxy.trans_ne
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective S.ring Q.affine)).mpr he))
  obtain ⟨ψ, _, hψ, _⟩ := (Q.lifts φ hφ).2
  have hnu : ¬ IsUnit x := fun h => (h.map ψ).ne_zero hψ
  obtain ⟨T, hST, f, hfx, hfy, hbase, hr⟩ := embedded_successor p S Q.affine x y hx hnu
    (Q.endpoint_radical hI hcover hrad) hxy
  exact ⟨T, hST, f, hfx, hfy, hbase, hr, inferInstance⟩

end Embedded

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

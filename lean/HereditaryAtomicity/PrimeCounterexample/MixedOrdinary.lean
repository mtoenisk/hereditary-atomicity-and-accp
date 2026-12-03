import HereditaryAtomicity.PrimeCounterexample.MixedNormality
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibres
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Jacobian charts in the higher-dimensional mixed ordinary step

The older coefficient functions have their own differentials. The four cubic
parameters are constants. The arguments apply on each smooth affine chart
of the old variety.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrdinary

open OrdinaryPresentation

attribute [local instance] RingHom.ker_isPrime

section Charts

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]

/-- Inverting a Jacobian minor makes the corresponding principal open of the
two-equation quotient smooth, including when it has singularities elsewhere. -/
theorem smooth_away_minor [Algebra.Smooth k S] (f g : S) (u v : Derivation k S S)
    (I : Ideal S) (hI : I = Ideal.span ({f,g} : Set S)) :
    Algebra.Smooth k (Localization.Away (Ideal.Quotient.mk I (jacobianMinor f g u v))) := by
  let Q := S ⧸ I
  let det := jacobianMinor f g u v
  let q := Ideal.Quotient.mkₐ k I
  let a : Q := q det
  let L := Localization.Away a
  let loc := IsScalarTower.toAlgHom k Q L
  let U := (v g) • u - (u g) • v
  let V := (u f) • v - (v f) • u
  have hUf : U f = det := by
    simp only [U, det, jacobianMinor, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    ring
  have hUg : U g = 0 := by
    simp only [U, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    ring
  have hVf : V f = 0 := by
    simp only [V, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    ring
  have hVg : V g = det := by
    simp only [V, det, jacobianMinor, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  have hu : IsUnit (loc a) := IsLocalization.Away.algebraMap_isUnit a
  have hQ : Algebra.FinitePresentation k Q := Algebra.FinitePresentation.quotient
    (by rw [hI]; exact Submodule.fg_span (by simp))
  have hL : Algebra.FinitePresentation Q L := IsLocalization.Away.finitePresentation a
  change Algebra.Smooth k L
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_, Algebra.FinitePresentation.trans k Q L⟩
  intro B _ _ J hJ φ
  obtain ⟨G, hG⟩ := Algebra.FormallySmooth.comp_surjective k S J hJ (φ.comp (loc.comp q))
  have modJ (s : S) : Ideal.Quotient.mk J (G s) = φ (loc (q s)) := DFunLike.congr_fun hG s
  have hmem {s : S} (hs : s ∈ I) : G s ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [modJ, show q s = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero, map_zero]
  have hf : G f ∈ J := hmem (by rw [hI]; exact Ideal.subset_span (by simp))
  have hg : G g ∈ J := hmem (by rw [hI]; exact Ideal.subset_span (by simp))
  have hnil : IsNilpotent J := ⟨2, hJ⟩
  have hunit : IsUnit (G det) := hnil.isUnit_quotient_mk_iff.mp (by rw [modJ]; exact hu.map φ)
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hunit
  let δ (s : S) := (G f * G (U s) + G g * G (V s)) * b
  have hδ (s : S) : δ s ∈ J := J.mul_mem_right _ (J.add_mem (J.mul_mem_right _ hf) (J.mul_mem_right _ hg))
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
    rw [hI]
    apply Ideal.span_le.mpr
    intro s hs
    rcases hs with hs | hs
    · have heq : s = f := hs
      subst s
      change G f - δ f = 0
      simp [δ, hUf, hVf, mul_assoc, hb]
    · have heq : s = g := Set.mem_singleton_iff.mp hs
      subst s
      change G g - δ g = 0
      simp [δ, hUg, hVg, mul_assoc, hb]
  let H' := Ideal.Quotient.liftₐ I H hkill
  have hred (s : S) : Ideal.Quotient.mk J (H' (q s)) = φ (loc (q s)) := by
    change Ideal.Quotient.mk J (G s - δ s) = _
    rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (hδ s), sub_zero, modJ]
  have hunit' : IsUnit (H' a) := by
    apply hnil.isUnit_quotient_mk_iff.mp
    change IsUnit (Ideal.Quotient.mk J (H' (q det)))
    rw [hred]
    exact hu.map φ
  refine ⟨IsLocalization.Away.liftAlgHom a hunit', IsLocalization.algHom_ext (Submonoid.powers a) ?_⟩
  apply AlgHom.ext
  intro z
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk J (IsLocalization.Away.lift a hunit' (algebraMap Q L (q s))) = _
  rw [IsLocalization.Away.lift_eq]
  exact hred s

end Charts


section OrdinaryCharts

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The regular function cutting out a Jacobian chart of the presentation. -/
def chartMinor (e w : A) (F : Polynomial A) (m n : ℕ)
    (u v : Derivation k (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) A)) :
    Ring e w F m n :=
  Ideal.Quotient.mk _ (jacobianMinor (relation e w F m n 0) (relation e w F m n 1) u v)

/-- On a smooth old chart, every explicit minor certifies smoothness of its
principal open in the actual mixed ordinary ring. -/
theorem smooth_chart [Algebra.Smooth k A] (e w : A) (F : Polynomial A) (m n : ℕ)
    (u v : Derivation k (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) A)) :
    Algebra.Smooth k (Localization.Away (chartMinor e w F m n u v)) := by
  let S := MvPolynomial (Fin 2) A
  have : Algebra.Smooth k S :=
    ⟨Algebra.FormallySmooth.comp k A S, Algebra.FinitePresentation.mvPolynomial_of_finitePresentation _⟩
  let f := relation e w F m n 0
  let g := relation e w F m n 1
  have hr : Set.range (relation e w F m n) = {f, g} := Matrix.range_cons_cons_empty _ _ ![]
  exact smooth_away_minor f g u v _ (congrArg Ideal.span hr)

/-- A smooth chart gives the local criterion at any prime avoiding its
minor, in particular at a height-one prime. -/
theorem smoothAt_of_minor [Algebra.Smooth k A] (e w : A) (F : Polynomial A) (m n : ℕ)
    (u v : Derivation k (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) A))
    (P : Ideal (Ring e w F m n)) [P.IsPrime]
    (hP : chartMinor e w F m n u v ∉ P) : Algebra.IsSmoothAt k P := by
  let S := MvPolynomial (Fin 2) A
  have : Algebra.FinitePresentation k S := Algebra.FinitePresentation.mvPolynomial_of_finitePresentation _
  have : Algebra.FinitePresentation k (Ring e w F m n) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))
  have hsm := smooth_chart e w F m n u v
  have h := (Algebra.basicOpen_subset_smoothLocus_iff (R := k)
    (f := chartMinor e w F m n u v)).mpr hsm.formallySmooth
  exact h (show (⟨P, inferInstance⟩ : PrimeSpectrum _) ∈ PrimeSpectrum.basicOpen _ from hP)

/-- Any prime on a Jacobian chart has an integrally closed local ring,
in all dimensions. -/
theorem normalAt_of_minor {K : Type*} [Field K] [Algebra K A] [Algebra.Smooth K A]
    (e w : A) (F : Polynomial A) (m n : ℕ) [IsDomain (Ring e w F m n)]
    (u v : Derivation K (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) A))
    (P : Ideal (Ring e w F m n)) [P.IsPrime]
    (hP : chartMinor e w F m n u v ∉ P) : IsIntegrallyClosed (Localization.AtPrime P) := by
  let S := MvPolynomial (Fin 2) A
  have : Algebra.FinitePresentation K S := Algebra.FinitePresentation.mvPolynomial_of_finitePresentation _
  have : Algebra.FinitePresentation K (Ring e w F m n) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))
  have := smoothAt_of_minor e w F m n u v P hP
  exact MixedNormality.isIntegrallyClosed_atPrime_of_isSmoothAt (k := K) P

/-- Each minor vanishes at a point whose local ring is not smooth. -/
theorem minor_eq_zero_of_not_smoothAt [Algebra.Smooth k A]
    (e w : A) (F : Polynomial A) (m n : ℕ) {K : Type*} [Field K]
    (β : Ring e w F m n →+* K) (hβ : ¬ Algebra.IsSmoothAt k (RingHom.ker β))
    (u v : Derivation k (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) A)) :
    β (chartMinor e w F m n u v) = 0 := by
  by_contra h
  exact hβ (smoothAt_of_minor e w F m n u v (RingHom.ker β) h)

/-- Every point with zero ratio and nonzero endpoint belongs to the vertical
Jacobian chart when the endpoint exponent is nonzero in its residue field. -/
theorem vertical_chart_at_zero_ratio (k : Type*) [CommRing k] [Algebra k A]
    {K : Type*} [Field K] (e w : A) (F : Polynomial A) (m n : ℕ)
    (β : Ring e w F m n →+* K) (hy : β (ratio e w F m n) = 0)
    (hx : β (endpoint e w F m n) ≠ 0) (hm : (m : K) ≠ 0) :
    β (chartMinor e w F m n (verticalDerivation k 0) (verticalDerivation k 1)) ≠ 0 := by
  let φ := β.comp (Ideal.Quotient.mk (Ideal.span (Set.range (relation e w F m n))))
  change φ (MvPolynomial.X 1) = 0 at hy
  change φ (MvPolynomial.X 0) ≠ 0 at hx
  change φ (jacobianMinor _ _ _ _) ≠ 0
  simp only [jacobianMinor, verticalDerivation_zero_relation_zero k e w F m n,
    verticalDerivation_zero_relation_one k e w F m n, verticalDerivation_one_relation_zero k e w F m n,
    map_sub, map_mul, map_natCast, map_pow, hy, zero_mul, zero_sub, neg_ne_zero]
  exact mul_ne_zero hx (mul_ne_zero hm (pow_ne_zero _ hx))


/-- A geometric point outside the smooth locus gives a double root of the
specialized ratio eliminant. This identifies the two parameter conditions
on the nonzero-ratio chart. -/
theorem double_root_of_not_smoothAt [Algebra.Smooth k A] (e w : A) (F : Polynomial A)
    {m n : ℕ} (hm : 0 < m) {K : Type*} [Field K] (β : Ring e w F m n →+* K)
    (hβ : ¬ Algebra.IsSmoothAt k (RingHom.ker β)) :
    let α := β.comp (algebraMap A (Ring e w F m n))
    let y := β (ratio e w F m n)
    let P := ratioEliminant (α e) (α w) (F.map α) m n
    P.eval y = 0 ∧ P.derivative.eval y = 0 := by
  let α := β.comp (algebraMap A (Ring e w F m n))
  let x := β (endpoint e w F m n)
  let y := β (ratio e w F m n)
  let G := F.map α
  have hxy : x*y = α e := by
    simpa only [x, y, α, RingHom.comp_apply, ← map_mul] using congrArg β (mul_coordinates e w F m n)
  have hrel := congrArg β (coordinate_equation e w F m n)
  have hmap := Polynomial.map_aeval_eq_aeval_map (ψ := β) (φ := α)
    (by ext; simp [α]) F (ratio e w F m n)
  rw [map_add, map_add, map_pow, map_pow, hmap] at hrel
  change x^m + y^n + G.eval y = α w at hrel
  refine ⟨aeval_ratioEliminant (D := K) (α e) (α w) G (by simpa using hxy)
    (by simpa using hrel), ?_⟩
  let φ := β.comp (Ideal.Quotient.mk (Ideal.span (Set.range (relation e w F m n))))
  have hv := minor_eq_zero_of_not_smoothAt e w F m n β hβ (verticalDerivation k 0) (verticalDerivation k 1)
  change φ (jacobianMinor _ _ _ _) = 0 at hv
  simp only [jacobianMinor, verticalDerivation_zero_relation_zero k e w F m n,
    verticalDerivation_zero_relation_one k e w F m n, verticalDerivation_one_relation_zero k e w F m n,
    verticalDerivation_one_relation_one k e w F m n, map_sub, map_mul, map_add, map_natCast, map_pow] at hv
  have hder := Polynomial.map_aeval_eq_aeval_map (ψ := φ) (φ := α)
    (by ext; rfl) F.derivative (MvPolynomial.X 1)
  change φ (F.derivative.aeval (MvPolynomial.X 1)) = (F.derivative.map α).eval y at hder
  rw [hder, ← Polynomial.derivative_map] at hv
  change y * (_ + _) - x * (_ * x ^ (m-1)) = 0 at hv
  rw [mul_left_comm x, ← pow_succ', Nat.sub_add_cancel hm] at hv
  change verticalMinor G m n x y = 0 at hv
  change (ratioEliminant (α e) (α w) G m n).derivative.eval y = 0
  rw [eval_derivative_ratioEliminant (α e) (α w) G hm hrel, hv, mul_zero]


attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Pulling the ordinary cover back to an old principal open is localization
of the actual coordinate ring at the image of that old function. -/
def oldOpenEquiv (a e w : A) (F : Polynomial A) (m n : ℕ) :
    Localization.Away (algebraMap A (Ring e w F m n) a) ≃+*
      Ring (algebraMap A (Localization.Away a) e) (algebraMap A (Localization.Away a) w)
        (F.map (algebraMap A (Localization.Away a))) m n :=
  (IsLocalization.Away.tensorRightEquiv (R := A) (A := Localization.Away a)
    (r := a) (Ring e w F m n)).toRingEquiv.symm.trans
    (baseChangeEquiv (Localization.Away a) e w F m n).toRingEquiv

/-- The prime on the ordinary presentation over the localized old ring. -/
def primeOnOldOpen (a e w : A) (F : Polynomial A) (m n : ℕ) (Q : Ideal (Ring e w F m n)) :
    Ideal (Ring (algebraMap A (Localization.Away a) e) (algebraMap A (Localization.Away a) w)
      (F.map (algebraMap A (Localization.Away a))) m n) :=
  (Q.map (algebraMap (Ring e w F m n) (Localization.Away (algebraMap A _ a)))).comap
    (oldOpenEquiv a e w F m n).symm.toRingHom

private theorem normal_atPrime_of_comap_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (P : Ideal S) [P.IsPrime]
    (H : IsIntegrallyClosed (Localization.AtPrime (P.comap e))) :
    IsIntegrallyClosed (Localization.AtPrime P) :=
  IsIntegrallyClosed.of_equiv (R := Localization.AtPrime (P.comap e))
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (P.comap e))
      (Localization.AtPrime P) e (e.map_primeCompl_comap_eq P))

private theorem normal_atPrime_under_away {R : Type*} [CommRing R]
    (f : R) (P : Ideal (Localization.Away f)) [P.IsPrime]
    (H : IsIntegrallyClosed (Localization.AtPrime P)) :
    IsIntegrallyClosed (Localization.AtPrime (P.under R)) :=
  IsIntegrallyClosed.of_equiv (R := Localization.AtPrime P)
    (S := Localization.AtPrime (P.under R))
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (.powers f) P).symm.toRingEquiv

set_option backward.isDefEq.respectTransparency false in
/-- A minor on any smooth old affine neighborhood suffices for normality
at the chosen prime. The original old stage may have singularities elsewhere. -/
theorem normalAt_of_old_open_minor {K : Type*} [Field K] [Algebra K A]
    (a e w : A) (F : Polynomial A) (m n : ℕ) [IsDomain (Ring e w F m n)]
    [Algebra.Smooth K (Localization.Away a)]
    (Q : Ideal (Ring e w F m n)) [Q.IsPrime] (ha : algebraMap A _ a ∉ Q)
    (u v : Derivation K (MvPolynomial (Fin 2) (Localization.Away a))
      (MvPolynomial (Fin 2) (Localization.Away a)))
    (hminor : chartMinor (algebraMap A (Localization.Away a) e) (algebraMap A (Localization.Away a) w)
      (F.map (algebraMap A (Localization.Away a))) m n u v ∉ primeOnOldOpen a e w F m n Q) :
    IsIntegrallyClosed (Localization.AtPrime Q) := by
  let R := Ring e w F m n
  let f := algebraMap A R a
  let B := Localization.Away f
  let P := Q.map (algebraMap R B)
  let E := oldOpenEquiv a e w F m n
  let C := Localization.Away a
  let T := Ring (algebraMap A C e) (algebraMap A C w) (F.map (algebraMap A C)) m n
  let U := P.comap E.symm
  have hdis := (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr ha
  have hp : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) B Q ‹_› hdis
  have hU : U.IsPrime := hp.comap E.symm.toRingHom
  have hf : f ≠ 0 := by
    intro hf
    exact ha (show f ∈ Q by rw [hf]; exact Q.zero_mem)
  have : IsDomain B := IsLocalization.Away.isDomain B hf
  have : IsDomain T := E.isDomain_iff.mp inferInstance
  have hnorm : IsIntegrallyClosed (Localization.AtPrime U) := normalAt_of_minor
    (algebraMap A C e) (algebraMap A C w) (F.map (algebraMap A C)) m n u v U hminor
  have : IsIntegrallyClosed (Localization.AtPrime P) := normal_atPrime_of_comap_equiv E.symm P hnorm
  have H := normal_atPrime_under_away f P inferInstance
  let N (p : PrimeSpectrum R) := IsIntegrallyClosed (Localization.AtPrime p.asIdeal)
  have hPQ : (⟨P.under R, inferInstance⟩ : PrimeSpectrum R) = ⟨Q, inferInstance⟩ :=
    PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint (.powers f) B ‹_› hdis)
  exact (congrArg N hPQ).mp H


/-- For a finite flat mixed stage over its polynomial seed, it is enough
to cover the height-one primes by computed minors on smooth old principal
opens. This version allows the old stage to be singular in higher codimension. -/
theorem normal_of_old_open_minor_cover {K : Type*} [Field K] [Algebra K A]
    (r : ℕ) (e w : A) (F : Polynomial A) (m n : ℕ) [IsDomain (Ring e w F m n)]
    [Algebra (MvPolynomial (Fin r) K) (Ring e w F m n)]
    [Module.Finite (MvPolynomial (Fin r) K) (Ring e w F m n)]
    [Module.Flat (MvPolynomial (Fin r) K) (Ring e w F m n)]
    (hcover : ∀ P : PrimeSpectrum (Ring e w F m n), P.asIdeal.height = 1 →
      ∃ a : A, algebraMap A _ a ∉ P.asIdeal ∧ Algebra.Smooth K (Localization.Away a) ∧
      ∃ u v : Derivation K (MvPolynomial (Fin 2) (Localization.Away a))
        (MvPolynomial (Fin 2) (Localization.Away a)),
        chartMinor (algebraMap A (Localization.Away a) e) (algebraMap A (Localization.Away a) w)
          (F.map (algebraMap A (Localization.Away a))) m n u v ∉ primeOnOldOpen a e w F m n P.asIdeal) :
    IsIntegrallyClosed (Ring e w F m n) := by
  apply MixedNormality.isIntegrallyClosed_of_integral_flat_over_ufd (MvPolynomial (Fin r) K)
  intro Q hQ
  obtain ⟨a,ha,hsm,u,v,huv⟩ := hcover Q hQ
  exact normalAt_of_old_open_minor a e w F m n Q.asIdeal ha u v huv

end OrdinaryCharts

open Polynomial
open scoped BigOperators

section Tagged

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable {ι : Type*} [Fintype ι]

/-- The four adjustable constant coefficients, in ascending order. -/
def cubic {k : Type*} [CommRing k] (c₀ c₁ c₂ c₃ : k) : k[X] :=
  C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3

private theorem eval_cubic {K : Type*} [CommRing K] (a b c d y : K) :
    (cubic a b c d).eval y = a + b*y + c*y^2 + d*y^3 := by
  simp only [cubic, eval_add, eval_mul, eval_C, eval_X, eval_pow]

private theorem eval_derivative_cubic {K : Type*} [CommRing K] (a b c d y : K) :
    (cubic a b c d).derivative.eval y = b + 2*c*y + 3*d*y^2 := by
  simp only [cubic, derivative_add, derivative_C, derivative_C_mul_X, derivative_C_mul_X_pow,
    eval_add, eval_mul, eval_C, eval_pow, eval_X]
  norm_num
  ring

/-- For fixed quadratic and cubic coefficients the value and first derivative
determine both lower coefficients, in every characteristic. -/
def cubicJetEquiv {k : Type*} [CommRing k] (y c₂ c₃ : k) : (k × k) ≃ (k × k) where
  toFun c := ((cubic c.1 c.2 c₂ c₃).eval y, (cubic c.1 c.2 c₂ c₃).derivative.eval y)
  invFun t :=
    let c₁ := t.2 - 2*c₂*y - 3*c₃*y^2
    (t.1 - c₁*y - c₂*y^2 - c₃*y^3, c₁)
  left_inv c := by ext <;> simp only [eval_cubic, eval_derivative_cubic] <;> ring
  right_inv t := by ext <;> simp only [eval_cubic, eval_derivative_cubic] <;> ring

/-- Addition of a fixed polynomial and multiplication by a polynomial
nonzero at the point induce an invertible affine change of first jets. -/
private def addMulJetEquiv {K : Type*} [Field K] (r s a b : K) (ha : a ≠ 0) :
    (K × K) ≃ (K × K) where
  toFun t := (r + a*t.1, s + b*t.1 + a*t.2)
  invFun u :=
    let v := (u.1-r)/a
    (v, (u.2-s-b*v)/a)
  left_inv t := by ext <;> dsimp <;> field_simp <;> ring
  right_inv u := by ext <;> dsimp <;> field_simp <;> ring

/-- At nonzero ratio, for each fixed quadratic/cubic pair there is precisely
one choice of the constant and linear cubic coefficients making the
eliminant and its derivative vanish. Thus the two incidence equations
impose independent conditions even in characteristics two and three. -/
theorem existsUnique_cubic_double_root {K : Type*} [Field K]
    (e w : K) (T : K[X]) (m n : ℕ) (y c₂ c₃ : K) (hy : y ≠ 0) :
    ∃! c : K × K,
      let P := ratioEliminant e w (T + cubic c.1 c.2 c₂ c₃) m n
      P.eval y = 0 ∧ P.derivative.eval y = 0 := by
  let H := ratioEliminant e w T m n
  let M := (X : K[X])^m
  have hM : M.eval y ≠ 0 := by simpa [M] using pow_ne_zero m hy
  let E := (cubicJetEquiv y c₂ c₃).trans
    (addMulJetEquiv (H.eval y) (H.derivative.eval y) (M.eval y) (M.derivative.eval y) hM)
  have hjet (c : K × K) :
      let P := ratioEliminant e w (T + cubic c.1 c.2 c₂ c₃) m n
      E c = (P.eval y, P.derivative.eval y) := by
    let g := cubic c.1 c.2 c₂ c₃
    have hp : ratioEliminant e w (T + g) m n = H + M*g := by
      unfold H M ratioEliminant
      ring
    change (_, _) = ((ratioEliminant e w (T+g) m n).eval y,
      (ratioEliminant e w (T+g) m n).derivative.eval y)
    rw [hp]
    simp only [derivative_add, derivative_mul, eval_add, eval_mul]
    exact Prod.ext rfl (by
      change H.derivative.eval y + M.derivative.eval y * g.eval y + M.eval y * g.derivative.eval y = _
      ring)
  refine ⟨E.symm (0,0), ?_, ?_⟩
  · have h := (hjet (E.symm (0,0))).symm.trans (E.apply_symm_apply _)
    exact Prod.ext_iff.mp h
  · intro c hc
    apply E.injective
    rw [E.apply_symm_apply, hjet]
    exact Prod.ext hc.1 hc.2

/-- The tagged lower part includes the constant coefficient of the cubic. -/
def taggedTail (h : ι → A) (slot : ι → ℕ) (c₀ c₁ c₂ c₃ : k) : A[X] :=
  X ^ 5 + X ^ 6 + (∑ j, C (h j) * X ^ slot j) + (cubic c₀ c₁ c₂ c₃).map (algebraMap k A)

/-- The constant on the simultaneous-zero locus is the constant of the
cubic because all tag slots are strictly positive. -/
theorem taggedTail_coeff_zero (h : ι → A) (slot : ι → ℕ) (hslot : ∀ j, 0 < slot j)
    (c₀ c₁ c₂ c₃ : k) :
    (taggedTail h slot c₀ c₁ c₂ c₃).coeff 0 = algebraMap k A c₀ := by
  simp [taggedTail, cubic, coeff_add, finsetSum_coeff, fun j => (hslot j).ne]

/-- The transverse linear form in the retained coordinates. -/
def transverse {s : ℕ} (θ : k) (u : Fin s → A) : A :=
  ∑ j : Fin s, algebraMap k A (θ ^ (j : ℕ)) * u j

/-- The actual tagged algebra with a cubic over the constants and the
retained transverse coordinate term on the right. -/
abbrev TaggedRing {s : ℕ} (e : A) (θ : k) (u : Fin s → A) (N : ℕ)
    (h : ι → A) (slot : ι → ℕ) (c₀ c₁ c₂ c₃ : k) (m n : ℕ) :=
  Ring e ((transverse θ u)^N) (taggedTail h slot c₀ c₁ c₂ c₃) m n

/-- Differentiating the generator slots horizontally and clearing the
denominator from the endpoint term gives this polynomial. -/
def horizontalNumerator (e b : A) (N m : ℕ) (h : ι → A) (slot : ι → ℕ)
    (d : Derivation k A A) : A[X] :=
  C ((m : A) * e^(m-1) * d e) +
    (∑ j, C (d (h j)) * X ^ (m + slot j)) - C (d (b^N)) * X^m

/-- A nonvanishing generator differential is isolated by its positive
slot. No cubic coefficient occurs in the horizontal test. -/
theorem coeff_horizontalNumerator (e b : A) (N m : ℕ) (h : ι → A) (slot : ι → ℕ)
    (d : Derivation k A A) (hslot : Function.Injective slot) (j : ι) (hj : 0 < slot j) :
    (horizontalNumerator e b N m h slot d).coeff (m + slot j) = d (h j) := by
  classical
  have hn : m + slot j ≠ 0 := by omega
  have hm : m + slot j ≠ m := by omega
  simp only [horizontalNumerator, coeff_sub, coeff_add, coeff_C, hn, ite_false,
    finsetSum_coeff, coeff_C_mul_X_pow, hm, zero_add, sub_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm (hslot.ne hij)]
  · simp

omit [Fintype ι] in
/-- A tangent direction that is nonzero at a point detects at least one of
any family of algebra generators. -/
theorem exists_detected_tag {K : Type*} [Field K] (α : A →+* K)
    (h : ι → A) (hgen : Algebra.adjoin k (Set.range h) = ⊤) (d : Derivation k A A)
    {a : A} (ha : α (d a) ≠ 0) : ∃ j, α (d (h j)) ≠ 0 := by
  by_contra! hz
  let T : Subalgebra k A := {
    carrier := {u | α (d u) = 0}
    zero_mem' := by simp
    one_mem' := by simp
    add_mem' := by intro x y hx hy; change α (d (x+y)) = 0; simp_all
    mul_mem' := by
      intro x y hx hy
      change α (d x) = 0 at hx
      change α (d y) = 0 at hy
      change α (d (x*y)) = 0
      simp [d.leibniz, smul_eq_mul, hx, hy]
    algebraMap_mem' := fun z => by simp }
  have hle : Algebra.adjoin k (Set.range h) ≤ T := Algebra.adjoin_le (by
    rintro _ ⟨j,rfl⟩; exact hz j)
  rw [hgen] at hle
  exact ha (hle (show a ∈ (⊤ : Subalgebra k A) from trivial))

open scoped TensorProduct in
omit [Fintype ι] in
/-- On a positive-cotangent-rank smooth old chart, at least one generating
tag has a differential detected by a global tangent direction at the point. -/
theorem exists_detected_tag_of_cotangent [Algebra.FormallySmooth k A] {K : Type*}
    [Field K] [Algebra A K] [Nontrivial (K ⊗[A] KaehlerDifferential k A)]
    (h : ι → A) (hgen : Algebra.adjoin k (Set.range h) = ⊤) :
    ∃ (d : Derivation k A A) (j : ι), algebraMap A K (d (h j)) ≠ 0 := by
  obtain ⟨a,ha⟩ : ∃ a : A, (1 : K) ⊗ₜ[A] KaehlerDifferential.D k A a ≠ 0 := by
    by_contra! hz
    have hz' (m : KaehlerDifferential k A) : (1 : K) ⊗ₜ[A] m = 0 := by
      have hm : m ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hm using Submodule.span_induction with
      | mem a ha => obtain ⟨x,rfl⟩ := ha; exact hz x
      | zero => simp
      | add a b _ _ ha hb => rw [TensorProduct.tmul_add, ha, hb, add_zero]
      | smul r m _ h => rw [TensorProduct.tmul_smul, h, smul_zero]
    have hz'' (z : K ⊗[A] KaehlerDifferential k A) : z = 0 := by
      induction z using TensorProduct.inductionOn with
      | tmul x m =>
        have H := congrArg (fun z : K ⊗[A] KaehlerDifferential k A => x • z) (hz' m)
        simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_zero] using H
      | add z t hz ht => rw [hz, ht, add_zero]
    obtain ⟨z,t,hne⟩ := exists_pair_ne (K ⊗[A] KaehlerDifferential k A)
    exact hne ((hz'' z).trans (hz'' t).symm)
  obtain ⟨d,hd⟩ := (OrdinaryPresentation.noncritical_iff_exists_derivation (k := k) (K := K) a).mp ha
  exact ⟨d, exists_detected_tag (algebraMap A K) h hgen d hd⟩

/-- For any geometric specialization at which some tagged derivative
survives, only finitely many ratio values can pass the horizontal singularity
test. -/
theorem finite_horizontal_candidates {K : Type*} [Field K] (α : A →+* K)
    (e b : A) (N m : ℕ) (h : ι → A) (slot : ι → ℕ) (d : Derivation k A A)
    (hslot : Function.Injective slot) (j : ι) (hj : 0 < slot j) (hd : α (d (h j)) ≠ 0) :
    {y : K | ((horizontalNumerator e b N m h slot d).map α).eval y = 0}.Finite := by
  let P := (horizontalNumerator e b N m h slot d).map α
  have hn : P ≠ 0 := by
    intro hz
    have hc := congrArg (fun f : K[X] => f.coeff (m + slot j)) hz
    exact hd (by simpa [P, coeff_horizontalNumerator e b N m h slot d hslot j hj] using hc)
  exact Polynomial.finite_setOfPred_isRoot hn


/-- The horizontal derivative of the defining equation consists precisely of
the differentiated tags and the differentiated transverse term. -/
theorem horizontal_relation_tagged (e b : A) (N m n : ℕ)
    (h : ι → A) (slot : ι → ℕ) (c₀ c₁ c₂ c₃ : k) (d : Derivation k A A) :
    horizontalDerivation d (relation e (b^N) (taggedTail h slot c₀ c₁ c₂ c₃) m n 1) =
      (∑ j, MvPolynomial.C (d (h j)) * MvPolynomial.X 1 ^ slot j) - MvPolynomial.C (d (b^N)) := by
  simp [relation, taggedTail, cubic, MvPolynomial.algebraMap_eq,
    Derivation.leibniz, Derivation.leibniz_pow]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The horizontal Jacobian minor becomes the displayed obstruction
polynomial after multiplication by the ratio to the power m−1. -/
theorem eval_horizontalNumerator (e b : A) (N m n : ℕ) (hm : 0 < m)
    (h : ι → A) (slot : ι → ℕ) (c₀ c₁ c₂ c₃ : k) (d : Derivation k A A)
    {K : Type*} [Field K] (β : Ring e (b^N) (taggedTail h slot c₀ c₁ c₂ c₃) m n →+* K) :
    let F := taggedTail h slot c₀ c₁ c₂ c₃
    let y := β (ratio e (b^N) F m n)
    let α := β.comp (algebraMap A (Ring e (b^N) F m n))
    ((horizontalNumerator e b N m h slot d).map α).eval y =
      y^(m-1) * β (chartMinor e (b^N) F m n (verticalDerivation k 0) (horizontalDerivation d)) := by
  let F := taggedTail h slot c₀ c₁ c₂ c₃
  let R := Ring e (b^N) F m n
  let α := β.comp (algebraMap A R)
  let x := β (endpoint e (b^N) F m n)
  let y := β (ratio e (b^N) F m n)
  let W := ∑ j, α (d (h j)) * y^slot j
  let φ := β.comp (Ideal.Quotient.mk (Ideal.span (Set.range (relation e (b^N) F m n))))
  have hxy : x*y = α e := by
    simpa only [x, y, α, RingHom.comp_apply, ← map_mul] using
      congrArg β (mul_coordinates e (b^N) F m n)
  have hsum : (∑ j, α (d (h j)) * y ^ (m + slot j)) = y^m * W := by
    unfold W
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
  have hnum : ((horizontalNumerator e b N m h slot d).map α).eval y =
      (m : K) * (α e)^(m-1) * α (d e) + y^m * W - α (d (b^N)) * y^m := by
    simpa [horizontalNumerator, Polynomial.map_sum, eval_finsetSum] using congrArg
      (fun z => (m : K) * (α e)^(m-1) * α (d e) + z - α (d (b^N)) * y^m) hsum
  have hminor : β (chartMinor e (b^N) F m n (verticalDerivation k 0) (horizontalDerivation d)) =
      y * (W - α (d (b^N))) + α (d e) * ((m : K) * x^(m-1)) := by
    change φ (jacobianMinor _ _ _ _) = _
    simp only [jacobianMinor, verticalDerivation_zero_relation_zero k e (b^N) F m n,
      verticalDerivation_zero_relation_one k e (b^N) F m n, horizontalDerivation_relation_zero d e (b^N) F m n,
      show horizontalDerivation d (relation e (b^N) F m n 1) = _ from
        horizontal_relation_tagged e b N m n h slot c₀ c₁ c₂ c₃ d,
      map_sub, map_add, map_mul, map_pow, map_natCast, map_sum, neg_mul, sub_neg_eq_add]
    rfl
  change ((horizontalNumerator e b N m h slot d).map α).eval y =
    y^(m-1) * β (chartMinor e (b^N) F m n (verticalDerivation k 0) (horizontalDerivation d))
  rw [hminor, hnum, ← hxy, mul_pow]
  have hy : y ^ m = y^(m-1) * y := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [hy]
  ring

/-- At a point outside the horizontal chart its ratio is a root of the
same test polynomial for every choice of the four cubic coefficients. -/
theorem horizontal_root_of_missing_chart (e b : A) (N m n : ℕ) (hm : 0 < m)
    (h : ι → A) (slot : ι → ℕ) (c₀ c₁ c₂ c₃ : k) (d : Derivation k A A)
    {K : Type*} [Field K] (β : Ring e (b^N) (taggedTail h slot c₀ c₁ c₂ c₃) m n →+* K)
    (hmiss : β (chartMinor e (b^N) (taggedTail h slot c₀ c₁ c₂ c₃) m n
      (verticalDerivation k 0) (horizontalDerivation d)) = 0) :
    let F := taggedTail h slot c₀ c₁ c₂ c₃
    let α := β.comp (algebraMap A (Ring e (b^N) F m n))
    ((horizontalNumerator e b N m h slot d).map α).eval (β (ratio e (b^N) F m n)) = 0 := by
  dsimp only
  rw [eval_horizontalNumerator e b N m n hm h slot c₀ c₁ c₂ c₃ d β, hmiss, mul_zero]

/-- Over a fixed smooth old point with a detected tagged differential,
the possible ratios of singular points form a finite set independent of all
four cubic coefficients. -/
theorem finite_singular_ratios [Algebra.Smooth k A] {K : Type*} [Field K]
    (α : A →+* K) (e b : A) (N m n : ℕ) (hm : 0 < m)
    (h : ι → A) (slot : ι → ℕ) (d : Derivation k A A) (hslot : Function.Injective slot)
    (j : ι) (hj : 0 < slot j) (hd : α (d (h j)) ≠ 0) :
    {y : K | ∃ (c₀ c₁ c₂ c₃ : k) (β : Ring e (b^N) (taggedTail h slot c₀ c₁ c₂ c₃) m n →+* K),
      β.comp (algebraMap A _) = α ∧ β (ratio e (b^N) (taggedTail h slot c₀ c₁ c₂ c₃) m n) = y ∧
      ¬ Algebra.IsSmoothAt k (RingHom.ker β)}.Finite := by
  apply (finite_horizontal_candidates α e b N m h slot d hslot j hj hd).subset
  rintro y ⟨c₀,c₁,c₂,c₃,β,hα,rfl,hβ⟩
  have hz := minor_eq_zero_of_not_smoothAt e (b^N) (taggedTail h slot c₀ c₁ c₂ c₃)
    m n β hβ (verticalDerivation k 0) (horizontalDerivation d)
  have H := horizontal_root_of_missing_chart e b N m n hm h slot c₀ c₁ c₂ c₃ d β hz
  dsimp only at H
  rw [hα] at H
  exact H



set_option maxHeartbeats 600000 in
/-- At a fixed old point and with the top two cubic coefficients fixed, only
finitely many constant and linear coefficient pairs produce a singular point
with nonzero ratio. -/
theorem finite_bad_cubic_pairs {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Algebra.Smooth K A]
    (α : A →ₐ[K] K) (e b : A) (N m n : ℕ) (hm : 0 < m) (h : ι → A) (slot : ι → ℕ)
    (d : Derivation K A A) (hslot : Function.Injective slot) (j : ι) (hj : 0 < slot j)
    (hd : α (d (h j)) ≠ 0) (c₂ c₃ : K) :
    {c : K × K | ∃ β : Ring e (b^N) (taggedTail h slot c.1 c.2 c₂ c₃) m n →+* K,
      β.comp (algebraMap A _) = α.toRingHom ∧
      β (ratio e (b^N) (taggedTail h slot c.1 c.2 c₂ c₃) m n) ≠ 0 ∧
      ¬ Algebra.IsSmoothAt K (RingHom.ker β)}.Finite := by
  classical
  let T : K[X] := X^5 + X^6 + ∑ i, C (α (h i)) * X^slot i
  let pair (y : K) := if hy : y ≠ 0 then
    (existsUnique_cubic_double_root (α e) (α (b^N)) T m n y c₂ c₃ hy).exists.choose else 0
  have hfin := finite_horizontal_candidates α.toRingHom e b N m h slot d hslot j hj hd
  apply (hfin.image pair).subset
  rintro c ⟨β,hα,hy,hβ⟩
  let F := taggedTail h slot c.1 c.2 c₂ c₃
  let y := β (ratio e (b^N) F m n)
  have hz := minor_eq_zero_of_not_smoothAt e (b^N) F m n β hβ (verticalDerivation K 0) (horizontalDerivation d)
  have H := horizontal_root_of_missing_chart e b N m n hm h slot c.1 c.2 c₂ c₃ d β hz
  dsimp only at H
  rw [hα] at H
  refine ⟨y, H, ?_⟩
  have heq : F.map α.toRingHom = T + cubic c.1 c.2 c₂ c₃ := by
    simp [F, T, taggedTail, Polynomial.map_sum, Polynomial.map_map, α.comp_algebraMap]
  have hp := double_root_of_not_smoothAt e (b^N) F hm β hβ
  dsimp only at hp
  rw [hα, heq] at hp
  have Huni := existsUnique_cubic_double_root (α e) (α (b^N)) T m n y c₂ c₃ hy
  change (if h : y ≠ 0 then _ else _) = c
  split_ifs with h
  · exact Huni.unique Huni.exists.choose_spec hp
  · contradiction

/-- With at least one retained variable, the transverse equation of a
simultaneous axis zero cuts out a nonzero polynomial, for every scalar c. -/
theorem transverse_polynomial_pow_sub_ne_zero {K : Type*} [Field K] {s N : ℕ}
    (θ c : K) (hN : 0 < N) :
    (transverse θ (fun j : Fin (s+1) => (MvPolynomial.X j : MvPolynomial (Fin (s+1)) K)))^N
      - MvPolynomial.C c ≠ 0 := by
  let ev : MvPolynomial (Fin (s+1)) K →ₐ[K] K[X] :=
    MvPolynomial.aeval (fun i => if i = 0 then X else 0)
  have hev : ev (transverse θ (fun j : Fin (s+1) => MvPolynomial.X j)) = X := by
    simp only [transverse, map_sum, map_mul, AlgHom.commutes, ev, MvPolynomial.aeval_X]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  intro hz
  have h := congrArg ev (sub_eq_zero.mp hz)
  rw [map_pow, hev, show ev (MvPolynomial.C c) = C c from ev.commutes c] at h
  have hc := congrArg Polynomial.natDegree h
  rw [natDegree_X_pow, natDegree_C] at hc
  omega

section Axis

/-- The independent endpoint variable and a nonzero polynomial in the
retained variables cannot both vanish at a height-one prime upstairs.
The going-down hypothesis holds for the normal polynomial base and an
integral dominating domain, and also for flat extensions. -/
theorem two_le_height_coordinate_intersection
    {B S : Type*} [CommRing B] [IsDomain B] [CommRing S] [Algebra B[X] S]
    [Algebra.HasGoingDown B[X] S] (Q : Ideal S) [Q.IsPrime] (t : B) (ht : t ≠ 0)
    (hX : algebraMap B[X] S X ∈ Q) (htQ : algebraMap B[X] S (C t) ∈ Q) : 2 ≤ Q.height := by
  let P := Q.under B[X]
  let I := Ideal.span ({X} : Set B[X])
  have hprime : I.IsPrime := by
    rw [show I = RingHom.ker Polynomial.constantCoeff from Polynomial.ker_constantCoeff.symm]
    exact RingHom.ker_isPrime _
  have hIp : I < P := by
    apply lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem P).mpr hX)
    intro heq
    have ht' : C t ∈ Ideal.span ({X} : Set B[X]) := by rw [heq]; exact htQ
    have : (C t).coeff 0 = 0 := X_dvd_iff.mp (Ideal.mem_span_singleton.mp ht')
    exact ht (by simpa using this)
  obtain ⟨U,hUQ,hUp,hUI⟩ := Ideal.exists_ideal_lt_liesOver_of_lt Q hIp
  have hbot : (⊥ : Ideal B[X]) < I := bot_lt_iff_ne_bot.mpr
    (fun hz => Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp hz))
  obtain ⟨V,hVU,hVp,_⟩ := Ideal.exists_ideal_lt_liesOver_of_lt U hbot
  have h1 : 1 ≤ U.height := le_trans (by simp : (1 : ℕ∞) ≤ V.height + 1)
    (Ideal.height_add_one_le_of_lt_of_isPrime hVU)
  exact (show (2 : ℕ∞) ≤ U.height + 1 from add_le_add_left h1 1).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime hUQ)

/-- Simultaneous endpoint and ratio zeros in the actual ring satisfy
the two old equations e=0 and w−F(0)=0. -/
theorem old_equations_of_axis_zero (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Q : Ideal (Ring e w F m n)) (hx : endpoint e w F m n ∈ Q) (hy : ratio e w F m n ∈ Q) :
    algebraMap A _ e ∈ Q ∧ algebraMap A _ (w - F.coeff 0) ∈ Q := by
  refine ⟨mul_coordinates e w F m n ▸ Q.mul_mem_right _ hx, ?_⟩
  obtain ⟨G,hG⟩ := X_dvd_sub_C (p := F)
  have h := congrArg (Polynomial.aeval (ratio e w F m n)) hG
  simp only [map_sub, map_mul, aeval_C, aeval_X] at h
  rw [map_sub, ← coordinate_equation e w F m n, add_sub_assoc, h]
  exact Q.add_mem (Q.add_mem (Q.pow_mem_of_mem hx m hm) (Q.pow_mem_of_mem hy n hn))
    (Q.mul_mem_right _ hy)

/-- The simultaneous zero locus of the coordinate pair in the ordinary
ring has codimension at least two whenever e is the polynomial endpoint
coordinate and w−F(0) is a nonzero retained-coordinate polynomial. -/
theorem two_le_height_of_axis_zero {B : Type*} [CommRing B] [IsDomain B]
    (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    [Algebra B[X] (Ring e w F m n)] [Algebra.HasGoingDown B[X] (Ring e w F m n)]
    (t : B) (ht : t ≠ 0)
    (hX : algebraMap B[X] _ X = algebraMap A (Ring e w F m n) e)
    (hC : algebraMap B[X] _ (C t) = algebraMap A (Ring e w F m n) (w - F.coeff 0))
    (Q : Ideal (Ring e w F m n)) [Q.IsPrime] (hx : endpoint e w F m n ∈ Q)
    (hy : ratio e w F m n ∈ Q) : 2 ≤ Q.height := by
  obtain ⟨he,hc⟩ := old_equations_of_axis_zero e w F hm hn Q hx hy
  exact two_le_height_coordinate_intersection Q t ht (hX.symm ▸ he) (hC.symm ▸ hc)

/-- The nonzero-ratio incidence test is the only remaining rank test at
height one on a smooth old affine patch once the simultaneous zero locus
has codimension at least two. -/
theorem smooth_heightOne_of_nonzero_ratio_charts {K : Type*} [Field K] [Algebra K A]
    [Algebra.Smooth K A] (e w : A) (F : A[X]) (m n : ℕ) (hm : (m : K) ≠ 0)
    (haxis : ∀ P : PrimeSpectrum (Ring e w F m n), endpoint e w F m n ∈ P.asIdeal →
      ratio e w F m n ∈ P.asIdeal → 2 ≤ P.asIdeal.height)
    (hchart : ∀ P : PrimeSpectrum (Ring e w F m n), P.asIdeal.height = 1 →
      ratio e w F m n ∉ P.asIdeal →
      ∃ u v : Derivation K (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) A),
        chartMinor e w F m n u v ∉ P.asIdeal)
    (P : PrimeSpectrum (Ring e w F m n)) (hP : P.asIdeal.height = 1) : Algebra.IsSmoothAt K P.asIdeal := by
  by_cases hy : ratio e w F m n ∈ P.asIdeal
  · have hx : endpoint e w F m n ∉ P.asIdeal := by
      intro h
      have H := haxis P h hy
      rw [hP] at H
      exact (by decide : ¬(2 : ℕ∞) ≤ 1) H
    let β := algebraMap (Ring e w F m n) P.asIdeal.ResidueField
    let κ := β.comp (algebraMap K (Ring e w F m n))
    have hmc : (m : P.asIdeal.ResidueField) ≠ 0 := by simpa using κ.injective.ne hm
    have hv := vertical_chart_at_zero_ratio K e w F m n β (Ideal.algebraMap_residueField_eq_zero.mpr hy)
      (fun h => hx (Ideal.algebraMap_residueField_eq_zero.mp h)) hmc
    exact smoothAt_of_minor e w F m n (verticalDerivation K 0) (verticalDerivation K 1) P.asIdeal
      (fun h => hv (Ideal.algebraMap_residueField_eq_zero.mpr h))
  · obtain ⟨u,v,huv⟩ := hchart P hP hy
    exact smoothAt_of_minor e w F m n u v P.asIdeal huv

/-- Normality for a finite flat domain over the polynomial seed, with the
actual mixed axis checked by the independent endpoint and transverse
coordinates. Only the nonzero-ratio chart condition remains for the cubic
parameter choice. This statement applies to each smooth old affine patch. -/
theorem normal_of_nonzero_ratio_charts {K B : Type*} [Field K] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra.Smooth K A] (r : ℕ) (e w : A) (F : A[X]) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hmc : (m : K) ≠ 0) [IsDomain (Ring e w F m n)]
    [Algebra (MvPolynomial (Fin r) K) (Ring e w F m n)]
    [Module.Finite (MvPolynomial (Fin r) K) (Ring e w F m n)]
    [Module.Flat (MvPolynomial (Fin r) K) (Ring e w F m n)]
    [Algebra B[X] (Ring e w F m n)] [Algebra.HasGoingDown B[X] (Ring e w F m n)]
    (t : B) (ht : t ≠ 0)
    (hX : algebraMap B[X] _ X = algebraMap A (Ring e w F m n) e)
    (hC : algebraMap B[X] _ (C t) = algebraMap A (Ring e w F m n) (w - F.coeff 0))
    (hchart : ∀ P : PrimeSpectrum (Ring e w F m n), P.asIdeal.height = 1 →
      ratio e w F m n ∉ P.asIdeal →
      ∃ u v : Derivation K (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) A),
        chartMinor e w F m n u v ∉ P.asIdeal) : IsIntegrallyClosed (Ring e w F m n) := by
  let S := MvPolynomial (Fin 2) A
  have : Algebra.FinitePresentation K S := Algebra.FinitePresentation.mvPolynomial_of_finitePresentation _
  have : Algebra.FinitePresentation K (Ring e w F m n) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))
  apply MixedNormality.isIntegrallyClosed_of_polynomial_stage_of_smooth_heightOne (k := K) r
  exact smooth_heightOne_of_nonzero_ratio_charts e w F m n hmc
    (fun P hx hy => two_le_height_of_axis_zero e w F hm hn t ht hX hC P.asIdeal hx hy) hchart

end Axis

end Tagged

end HereditaryAtomicity.PrimeCounterexample.MixedOrdinary

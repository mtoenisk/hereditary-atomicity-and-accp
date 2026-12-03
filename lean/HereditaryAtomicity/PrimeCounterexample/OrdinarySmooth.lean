import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Finsupp.Defs
import HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Tactic

/-!
# Smoothness for the prime-field ordinary step

Jacobian minors are computed in the two-coordinate presentation. A unit ideal
of such minors supplies derivations splitting both relations simultaneously.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation

section Lifting

open scoped BigOperators

/-- A finite system of equations cuts out a formally smooth quotient if its
Jacobian against a family of ambient derivations is the identity on the quotient. -/
theorem formallySmooth_quotient_of_dual_derivations
    {A S ι : Type*} [CommRing A] [CommRing S] [Algebra A S] [Algebra.FormallySmooth A S]
    [Fintype ι] [DecidableEq ι] (F : ι → S) (D : ι → Derivation A S S)
    (hD : ∀ i j, Ideal.Quotient.mk (Ideal.span (Set.range F)) (D i (F j)) =
      if i = j then 1 else 0) :
    Algebra.FormallySmooth A (S ⧸ Ideal.span (Set.range F)) := by
  let J := Ideal.span (Set.range F)
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I hI f
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective A S I hI
    (f.comp (Ideal.Quotient.mkₐ A J))
  have modI (x : S) : Ideal.Quotient.mk I (g x) = f (Ideal.Quotient.mk J x) :=
    DFunLike.congr_fun hg x
  have hgen (i : ι) : g (F i) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [modI, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i)),
      map_zero]
  have hsquare {x y : B} (hx : x ∈ I) (hy : y ∈ I) : x*y = 0 := by
    have h := Ideal.mul_mem_mul hx hy
    simpa only [← pow_two, hI, Submodule.mem_bot] using h
  let δ (x : S) := ∑ i, g (F i) * g (D i x)
  have hδ (x : S) : δ x ∈ I :=
    I.sum_mem fun i _ => Ideal.mul_mem_right _ _ (hgen i)
  have hLeibniz (x y : S) : δ (x*y) = g x * δ y + g y * δ x := by
    simp only [δ, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  let t : S →ₐ[A] B := {
    toFun := fun x => g x - δ x
    map_zero' := by simp [δ]
    map_one' := by simp [δ]
    map_add' := fun x y => by simp only [δ, map_add, mul_add, Finset.sum_add_distrib]; ring
    map_mul' := fun x y => by
      rw [map_mul, hLeibniz]
      linear_combination -(hsquare (hδ x) (hδ y))
    commutes' := fun r => by simp [δ] }
  have corrected (j : ι) : δ (F j) = g (F j) := by
    have each (i : ι) : g (F i) * g (D i (F j)) = if i = j then g (F i) else 0 := by
      have hmem : g (D i (F j)) - (if i = j then 1 else 0) ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_sub, modI, hD]
        by_cases h : i = j <;> simp [h]
      have hterm := hsquare (hgen i) hmem
      by_cases h : i = j
      · simpa [h, mul_sub, sub_eq_zero] using hterm
      · simpa [h] using hterm
    simp only [δ, each, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hker : J ≤ RingHom.ker t.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change g (F i) - δ (F i) = 0
    rw [corrected, sub_self]
  refine ⟨Ideal.Quotient.liftₐ J t hker, ?_⟩
  ext b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  change Ideal.Quotient.mk I (g a - δ a) = f (Ideal.Quotient.mk J a)
  rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (hδ a), sub_zero, modI]

/-- The two-equation lifting criterion for an ordinary affine step. -/
theorem formallySmooth_quotient_pair_of_dual_derivations
    {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] [Algebra.FormallySmooth A S]
    (F G : S) (D₁ D₂ : Derivation A S S)
    (h₁₁ : Ideal.Quotient.mk (Ideal.span {F, G}) (D₁ F) = 1)
    (h₁₂ : Ideal.Quotient.mk (Ideal.span {F, G}) (D₁ G) = 0)
    (h₂₁ : Ideal.Quotient.mk (Ideal.span {F, G}) (D₂ F) = 0)
    (h₂₂ : Ideal.Quotient.mk (Ideal.span {F, G}) (D₂ G) = 1) :
    Algebra.FormallySmooth A (S ⧸ Ideal.span {F,G}) := by
  rw [← Matrix.range_cons_cons_empty F G ![]] at h₁₁ h₁₂ h₂₁ h₂₂ ⊢
  apply formallySmooth_quotient_of_dual_derivations ![F,G] ![D₁,D₂]
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all

end Lifting

section VerticalMinors

open Polynomial

variable {k : Type*} [Field k]

/-- The Jacobian determinant for the two equations in the endpoint and ratio
directions, expressed on their common zero locus. -/
noncomputable def verticalMinor (F : k[X]) (m n : ℕ) (x y : k) : k :=
  y * ((n : k) * y ^ (n - 1) + F.derivative.eval y) - (m : k) * x ^ m

/-- On every solution, the derivative of the ratio eliminant is the vertical
minor times the power cleared in eliminating the endpoint. -/
theorem eval_derivative_ratioEliminant (e w : k) (F : k[X]) {m n : ℕ} {x y : k}
    (hm : 0 < m) (hrel : x ^ m + y ^ n + F.eval y = w) :
    (ratioEliminant e w F m n).derivative.eval y = y ^ (m - 1) * verticalMinor F m n x y := by
  have hform : ratioEliminant e w F m n = X ^ m * (X ^ n + F - C w) + C (e ^ m) := by
    unfold ratioEliminant
    rw [pow_add]
    ring
  rw [hform]
  simp only [derivative_add, derivative_C, derivative_mul, derivative_sub, derivative_X_pow,
    add_zero, sub_zero, eval_add, eval_mul, eval_sub, eval_C, eval_pow, eval_X, verticalMinor]
  have hpow : y ^ m = y ^ (m - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [show y ^ n + F.eval y - w = -(x ^ m) by linear_combination hrel, hpow]
  ring

/-- A separable whole eliminant gives a nonzero vertical Jacobian minor. -/
theorem verticalMinor_ne_zero_of_separable (e w : k) (F : k[X]) {m n : ℕ} {x y : k}
    (hm : 0 < m) (hxy : x * y = e) (hrel : x ^ m + y ^ n + F.eval y = w)
    (hsep : (ratioEliminant e w F m n).Separable) : verticalMinor F m n x y ≠ 0 := by
  have hr := aeval_ratioEliminant e w F (A := k) (D := k) (m := m) (n := n)
    (x := x) (y := y) (by simpa using hxy) (by simpa using hrel)
  have hd : (ratioEliminant e w F m n).derivative.eval y ≠ 0 := hsep.aeval_derivative_ne_zero hr
  rw [eval_derivative_ratioEliminant e w F hm hrel] at hd
  exact right_ne_zero_of_mul hd

/-- At an endpoint zero the two sheets are nonsingular when the zero-ratio
sheet has invertible exponent and the nonzero-ratio polynomial is separable. -/
theorem verticalMinor_ne_zero_of_zero (w : k) (F : k[X]) {m n : ℕ} {x y : k}
    (hm : 0 < m) (hn : 0 < n) (hmc : (m : k) ≠ 0) (hxy : x * y = 0)
    (hrel : x ^ m + y ^ n + F.eval y = w) (hconst : w - F.eval 0 ≠ 0)
    (hsep : (X ^ n + F - C w).Separable) : verticalMinor F m n x y ≠ 0 := by
  by_cases hy : y = 0
  · subst y
    have hx : x ^ m = w - F.eval 0 := by
      rw [zero_pow hn.ne', add_zero] at hrel
      linear_combination hrel
    simpa only [verticalMinor, zero_mul, zero_sub, neg_ne_zero] using
      mul_ne_zero hmc (hx ▸ hconst)
  · have hx : x = 0 := (mul_eq_zero.mp hxy).resolve_right hy
    subst x
    have hr : (X ^ n + F - C w).eval y = 0 := by
      simpa [zero_pow hm.ne', sub_eq_zero] using hrel
    have hd : ((X ^ n + F - C w).derivative.eval y) ≠ 0 := hsep.aeval_derivative_ne_zero hr
    simp only [derivative_add, derivative_sub, derivative_C, derivative_X_pow, sub_zero,
      eval_add, eval_mul, eval_C, eval_pow, eval_X] at hd
    simpa only [verticalMinor, zero_pow hm.ne', mul_zero, sub_zero] using mul_ne_zero hy hd

/-- Off the endpoint fibre, a horizontal derivation can be paired with the
endpoint partial provided the exponent is nonzero in the residue field. -/
theorem endpoint_partial_ne_zero {m : ℕ} {x y e : k}
    (hmc : (m : k) ≠ 0) (hxy : x * y = e) (he : e ≠ 0) : (m : k) * x ^ (m - 1) ≠ 0 := by
  have hx : x ≠ 0 := left_ne_zero_of_mul (hxy ▸ he)
  exact mul_ne_zero hmc (pow_ne_zero _ hx)

end VerticalMinors

open scoped TensorProduct
open TensorProduct

section CotangentFibre

/-- Dual maps of a projective module detect elements after scalar extension. -/
theorem one_tmul_ne_zero_iff_exists_dual
    {A K M : Type*} [CommRing A] [CommRing K] [Algebra A K]
    [AddCommGroup M] [Module A M] [Module.Projective A M] (x : M) :
    (1 : K) ⊗ₜ[A] x ≠ 0 ↔ ∃ f : M →ₗ[A] A, algebraMap A K (f x) ≠ 0 := by
  classical
  constructor
  · contrapose!
    intro h
    obtain ⟨s, hs⟩ := Module.Projective.out (R := A) (P := M)
    have hx := hs x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hx
    conv_lhs => rhs; rw [← hx]
    rw [tmul_sum]
    apply Finset.sum_eq_zero
    intro y _
    have hz : algebraMap A K (s x y) = 0 := h ((Finsupp.lapply y).comp s)
    simp only [id_eq, ← smul_tmul, Algebra.smul_def, hz, zero_mul, zero_tmul]
  · rintro ⟨f, hf⟩ hz
    have := congrArg (fun t => TensorProduct.rid A K (f.lTensor K t)) hz
    exact hf (by simpa [Algebra.smul_def] using this)

/-- At a geometric point of a formally smooth algebra, the differential of an
element survives in the cotangent fibre precisely when a global derivation
has nonzero value there. -/
theorem noncritical_iff_exists_derivation
    {k A K : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing K] [Algebra A K] [Algebra.FormallySmooth k A] (e : A) :
    (1 : K) ⊗ₜ[A] (KaehlerDifferential.D k A e) ≠ 0 ↔
      ∃ d : Derivation k A A, algebraMap A K (d e) ≠ 0 := by
  rw [one_tmul_ne_zero_iff_exists_dual]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.compDer (KaehlerDifferential.D k A), hf⟩
  · rintro ⟨d, hd⟩
    exact ⟨d.liftKaehlerDifferential, by rwa [d.liftKaehlerDifferential_comp_D]⟩

end CotangentFibre

section Jacobian

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]

/-- The Jacobian determinant of two equations in two derivation directions. -/
def jacobianMinor (f g : S) (d d' : Derivation k S S) : S :=
  d f * d' g - d' f * d g

/-- Scalars by which the two coordinate tangent vectors can simultaneously
be lifted through the derivatives of the equations. -/
private def derivativeScalars (k : Type*) [CommRing k] [Algebra k S] (f g : S) : Ideal S where
  carrier := {a | ∃ u v : Derivation k S S, u f = a ∧ u g = 0 ∧ v f = 0 ∧ v g = a}
  zero_mem' := ⟨0, 0, rfl, rfl, rfl, rfl⟩
  add_mem' := by
    rintro a b ⟨u, v, huf, hug, hvf, hvg⟩ ⟨t, s, htf, htg, hsf, hsg⟩
    exact ⟨u + t, v + s, by simp [huf, htf], by simp [hug, htg],
      by simp [hvf, hsf], by simp [hvg, hsg]⟩
  smul_mem' := by
    rintro a b ⟨u, v, huf, hug, hvf, hvg⟩
    exact ⟨a • u, a • v, by simp [huf], by simp [hug], by simp [hvf], by simp [hvg]⟩

private theorem minor_mem_derivativeScalars (f g : S) (d d' : Derivation k S S) :
    jacobianMinor f g d d' ∈ derivativeScalars k f g := by
  refine ⟨(d' g) • d - (d g) • d', (d f) • d' - (d' f) • d, ?_, ?_, ?_, ?_⟩ <;>
    simp only [jacobianMinor, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul] <;> ring

/-- Nonvanishing of some minor at each maximal ideal containing both
equations gives dual derivations modulo the two equations. -/
theorem exists_derivations_of_jacobian_minors (f g : S)
    (hjac : ∀ M : Ideal S, M.IsMaximal → f ∈ M → g ∈ M →
      ∃ d d' : Derivation k S S, jacobianMinor f g d d' ∉ M) :
    ∃ u v : Derivation k S S, u f - 1 ∈ Ideal.span ({f,g} : Set S) ∧ u g = 0 ∧
      v f = 0 ∧ v g - 1 ∈ Ideal.span ({f,g} : Set S) := by
  let I := derivativeScalars k f g
  let J := Ideal.span ({f,g} : Set S)
  have htop : I ⊔ J = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    have hJ : J ≤ M := le_sup_right.trans hle
    obtain ⟨d, d', hd⟩ := hjac M hM (hJ (Ideal.subset_span (by simp)))
      (hJ (Ideal.subset_span (by simp)))
    exact hd ((le_sup_left.trans hle : I ≤ M) (minor_mem_derivativeScalars f g d d'))
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (show (1:S) ∈ I ⊔ J by rw [htop]; trivial)
  obtain ⟨u, v, huf, hug, hvf, hvg⟩ := ha
  have hmem : a - 1 ∈ J := by rw [← hab, sub_add_cancel_left]; exact J.neg_mem hb
  exact ⟨u, v, huf ▸ hmem, hug, hvf, hvg ▸ hmem⟩

end Jacobian

/-- Over a field it suffices to check some Jacobian minor at each
geometric point of the simultaneous zero locus. -/
theorem smooth_quotient_pair_of_geometric_minors {k S : Type*} [Field k] [CommRing S]
    [Algebra k S] [Algebra.Smooth k S] (f g : S)
    (hjac : ∀ φ : S →ₐ[k] AlgebraicClosure k, φ f = 0 → φ g = 0 →
      ∃ d d' : Derivation k S S, φ (jacobianMinor f g d d') ≠ 0) :
    Algebra.Smooth k (S ⧸ Ideal.span ({f,g} : Set S)) := by
  obtain ⟨u, v, huf, hug, hvf, hvg⟩ := exists_derivations_of_jacobian_minors (k := k) f g (by
    intro M hM hf hg
    let := Ideal.Quotient.field M
    have : Module.Finite k (S ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (S ⧸ M)
    let i : (S ⧸ M) →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
    obtain ⟨d, d', hd⟩ := hjac (i.comp (Ideal.Quotient.mkₐ k M))
      (by simp [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hf])
      (by simp [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hg])
    refine ⟨d, d', fun hin => hd ?_⟩
    change i (Ideal.Quotient.mk M _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hin, map_zero])
  refine ⟨formallySmooth_quotient_pair_of_dual_derivations f g u v ?_ ?_ ?_ ?_,
    Algebra.FinitePresentation.quotient (Submodule.fg_span (by simp))⟩
  · exact sub_eq_zero.mp (by simpa only [map_sub, map_one] using
      Ideal.Quotient.eq_zero_iff_mem.mpr huf)
  · simp [hug]
  · simp [hvf]
  · exact sub_eq_zero.mp (by simpa only [map_sub, map_one] using
      Ideal.Quotient.eq_zero_iff_mem.mpr hvg)

section Tangent

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]

/-- The three signed minors give a derivation tangent to the two equations. -/
def tangentDerivation (f g : S) (h u v : Derivation k S S) : Derivation k S S :=
  jacobianMinor f g u v • h - jacobianMinor f g h v • u - jacobianMinor f g u h • v

theorem tangentDerivation_f (f g : S) (h u v : Derivation k S S) :
    tangentDerivation f g h u v f = 0 := by
  simp only [tangentDerivation, jacobianMinor, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  ring

theorem tangentDerivation_g (f g : S) (h u v : Derivation k S S) :
    tangentDerivation f g h u v g = 0 := by
  simp only [tangentDerivation, jacobianMinor, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  ring

/-- The Leibniz rule makes the generated ideal invariant when the derivatives
of its generators belong to that ideal. -/
private theorem derivation_mem_span (T : Set S) (d : Derivation k S S)
    (hT : ∀ t ∈ T, d t ∈ Ideal.span T) {a : S} (ha : a ∈ Ideal.span T) :
    d a ∈ Ideal.span T := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x y _ _ hdx hdy => simpa using (Ideal.span T).add_mem hdx hdy
  | smul c x hx hdx =>
      change d (c * x) ∈ Ideal.span T
      rw [d.leibniz, smul_eq_mul, smul_eq_mul]
      exact (Ideal.span T).add_mem ((Ideal.span T).mul_mem_left c hdx)
        ((Ideal.span T).mul_mem_right (d c) hx)

/-- A derivation killing the defining equations descends to the quotient,
where it differentiates representatives by the original derivation. -/
theorem exists_quotient_derivation_of_generators {ι : Type*}
    (F : ι → S) (d : Derivation k S S) (h : ∀ i, d (F i) = 0) :
    ∃ d' : Derivation k (S ⧸ Ideal.span (Set.range F)) (S ⧸ Ideal.span (Set.range F)),
      ∀ a, d' (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (d a) := by
  let J := Ideal.span (Set.range F)
  let q := Ideal.Quotient.mkₐ k J
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k J
  have hd : ∀ a, q a = 0 → q (d a) = 0 := by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply derivation_mem_span _ d _ (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    rintro _ ⟨i,rfl⟩
    rw [h]
    exact J.zero_mem
  exact ⟨Derivation.liftOfSurjective hq hd,
    fun a => Derivation.liftOfSurjective_apply hq hd a⟩

end Tangent

section Directions
open MvPolynomial

noncomputable section

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

private def horizontalLinear (d : Derivation k A A) :
    MvPolynomial (Fin 2) A →ₗ[k] MvPolynomial (Fin 2) A :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap d.toLinearMap ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

private theorem coeff_horizontalLinear (d : Derivation k A A) (f : MvPolynomial (Fin 2) A)
    (s : Fin 2 →₀ ℕ) : (horizontalLinear d f).coeff s = d (f.coeff s) := rfl

/-- Extend a base derivation to the two-variable polynomial ring by differentiating
its coefficients and holding the two coordinates fixed. -/
def horizontalDerivation (d : Derivation k A A) :
    Derivation k (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) A) where
  toLinearMap := horizontalLinear d
  map_one_eq_zero' := by
    ext s
    rw [coeff_horizontalLinear]
    by_cases hs : 0 = s <;> simp [coeff_one, hs]
  leibniz' f g := by
    classical
    change horizontalLinear d (f * g) = f * horizontalLinear d g + g * horizontalLinear d f
    rw [mul_comm g]
    ext s
    change (horizontalLinear d (f * g)).coeff s =
      (f * horizontalLinear d g).coeff s + (horizontalLinear d f * g).coeff s
    simp only [coeff_horizontalLinear, coeff_mul, map_sum, d.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    exact mul_comm _ _

@[simp] theorem horizontalDerivation_C (d : Derivation k A A) (a : A) :
    horizontalDerivation d (C a) = C (d a) := by
  ext s
  change (horizontalLinear d (C a)).coeff s = _
  rw [coeff_horizontalLinear]
  by_cases hs : 0 = s <;> simp [coeff_C, hs]

@[simp] theorem horizontalDerivation_X (d : Derivation k A A) (i : Fin 2) :
    horizontalDerivation d (X i) = 0 := by
  ext s
  change (horizontalLinear d (X i)).coeff s = _
  rw [coeff_horizontalLinear]
  by_cases hs : Finsupp.single i 1 = s <;> simp [coeff_X, hs]

/-- The partial derivative in one ambient coordinate, considered over the constant field. -/
def verticalDerivation (k : Type*) [CommRing k] [Algebra k A] (i : Fin 2) :
    Derivation k (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) A) :=
  (pderiv i).restrictScalars k

@[simp] theorem verticalDerivation_zero_relation_zero (k : Type*) [CommRing k] [Algebra k A]
    (e w : A) (F : Polynomial A) (m n : ℕ) :
    verticalDerivation k 0 (relation e w F m n 0) = X 1 := by
  simp [verticalDerivation, relation, Derivation.leibniz, smul_eq_mul,
    Pi.single_eq_of_ne, show (1 : Fin 2) ≠ 0 by decide]

@[simp] theorem verticalDerivation_one_relation_zero (k : Type*) [CommRing k] [Algebra k A]
    (e w : A) (F : Polynomial A) (m n : ℕ) :
    verticalDerivation k 1 (relation e w F m n 0) = X 0 := by
  simp [verticalDerivation, relation, Derivation.leibniz, smul_eq_mul,
    Pi.single_eq_of_ne, show (0 : Fin 2) ≠ 1 by decide]

@[simp] theorem verticalDerivation_zero_relation_one (k : Type*) [CommRing k] [Algebra k A]
    (e w : A) (F : Polynomial A) (m n : ℕ) :
    verticalDerivation k 0 (relation e w F m n 1) =
      (m : MvPolynomial (Fin 2) A) * X 0 ^ (m - 1) := by
  simp [verticalDerivation, relation, Derivation.leibniz_pow,
    smul_eq_mul, nsmul_eq_mul, Pi.single_eq_of_ne, show (1 : Fin 2) ≠ 0 by decide]

@[simp] theorem verticalDerivation_one_relation_one (k : Type*) [CommRing k] [Algebra k A]
    (e w : A) (F : Polynomial A) (m n : ℕ) :
    verticalDerivation k 1 (relation e w F m n 1) =
      (n : MvPolynomial (Fin 2) A) * X 1 ^ (n - 1) + F.derivative.aeval (X 1) := by
  simp [verticalDerivation, relation, Derivation.leibniz_pow,
    smul_eq_mul, nsmul_eq_mul, Pi.single_eq_of_ne, show (0 : Fin 2) ≠ 1 by decide]

@[simp] theorem horizontalDerivation_relation_zero (d : Derivation k A A)
    (e w : A) (F : Polynomial A) (m n : ℕ) :
    horizontalDerivation d (relation e w F m n 0) = -C (d e) := by
  simp [relation, Derivation.leibniz]

/-- A derivation of the old ring kills every coefficient of a polynomial in
which all coefficients are characteristic powers. -/
theorem derivation_coeff_eq_zero_of_powers (p : ℕ) [CharP A p] (d : Derivation k A A)
    (F : Polynomial A) (hF : ∀ i, ∃ a : A, F.coeff i = a ^ p) (i : ℕ) :
    d (F.coeff i) = 0 := by
  obtain ⟨a, ha⟩ := hF i
  rw [ha, d.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero]
  simp

private theorem horizontalDerivation_aeval (d : Derivation k A A) (i : Fin 2)
    (F : Polynomial A) (hF : ∀ j, d (F.coeff j) = 0) :
    horizontalDerivation d (F.aeval (X i)) = 0 := by
  conv_lhs => rw [F.as_sum_support_C_mul_X_pow]
  simp [MvPolynomial.algebraMap_eq, Derivation.leibniz, Derivation.leibniz_pow, hF]

theorem horizontalDerivation_relation_one (d : Derivation k A A) (e w : A)
    (F : Polynomial A) (m n : ℕ) (hF : ∀ i, d (F.coeff i) = 0) (hw : d w = 0) :
    horizontalDerivation d (relation e w F m n 1) = 0 := by
  simp [relation, Derivation.leibniz_pow, horizontalDerivation_aeval d 1 F hF, hw]

end
end Directions

section Ordinary

open Polynomial

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A base point is critical for the endpoint if its absolute differential
dies in the cotangent fibre. -/
def CriticalAt (α : A →ₐ[k] AlgebraicClosure k) (e : A) : Prop :=
  letI := α.toRingHom.toAlgebra
  (1 : AlgebraicClosure k) ⊗ₜ[A] (KaehlerDifferential.D k A e) = 0

private theorem exists_derivation_of_not_critical [Algebra.FormallySmooth k A]
    {α : A →ₐ[k] AlgebraicClosure k} {e : A} (h : ¬ CriticalAt α e) :
    ∃ d : Derivation k A A, α (d e) ≠ 0 := by
  let := α.toRingHom.toAlgebra
  exact (noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) e).mp h

private theorem not_critical_of_derivation (α : A →ₐ[k] AlgebraicClosure k)
    (d : Derivation k A A) {a : A} (hd : α (d a) ≠ 0) : ¬ CriticalAt α a := by
  let := α.toRingHom.toAlgebra
  change algebraMap A (AlgebraicClosure k) (d a) ≠ 0 at hd
  intro hcrit
  let l := d.liftKaehlerDifferential
  have hz := congrArg (fun z => TensorProduct.rid A (AlgebraicClosure k)
    (l.lTensor (AlgebraicClosure k) z)) hcrit
  exact hd (by simpa [Algebra.smul_def, l] using hz)

private theorem point_aeval {S K : Type*} [CommRing S] [Field K] [Algebra A S]
    (φ : S →+* K) (F : A[X]) (t : S) :
    φ (F.aeval t) = (F.map (φ.comp (algebraMap A S))).eval (φ t) := by
  have h := map_aeval_eq_aeval_map (ψ := φ) (φ := φ.comp (algebraMap A S))
    (by ext; simp) F t
  exact h

/-- A point of the two-relation zero locus induces a solution of the
ordinary equations over its residue field. -/
private theorem point_solves {K : Type*} [Field K]
    (φ : MvPolynomial (Fin 2) A →+* K) (e w : A) (F : A[X]) (m n : ℕ)
    (h₀ : φ (relation e w F m n 0) = 0) (h₁ : φ (relation e w F m n 1) = 0) :
    let α := φ.comp (algebraMap A _)
    let x := φ (MvPolynomial.X 0)
    let y := φ (MvPolynomial.X 1)
    x * y = α e ∧ x ^ m + y ^ n + (F.map α).eval y = α w := by
  change φ (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C e) = 0 at h₀
  change φ (MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ n +
    F.aeval (MvPolynomial.X 1) - MvPolynomial.C w) = 0 at h₁
  rw [map_sub, sub_eq_zero, map_mul] at h₀
  rw [map_sub, sub_eq_zero, map_add, map_add, map_pow, map_pow, point_aeval] at h₁
  exact ⟨h₀, h₁⟩

/-- A fixed-characteristic ordinary step over a smooth affine base is smooth.
At a zero of the old endpoint we require a nonzero constant on the nonzero-ratio
sheet and separability of that sheet. At the other critical points we require
separability of the full eliminant. Away from these protected points the base
differential proves smoothness even if the relative fibre is nonreduced. -/
theorem smooth_of_protected_fibres [Algebra.Smooth k A] (p : ℕ) [CharP A p]
    (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmc : (m : k) ≠ 0) (hF : ∀ i, ∃ a : A, F.coeff i = a ^ p)
    (hw : ∀ d : Derivation k A A, d w = 0)
    (hzero : ∀ α : A →ₐ[k] AlgebraicClosure k, α e = 0 →
      α w - (F.map α.toRingHom).eval 0 ≠ 0 ∧
        (X ^ n + F.map α.toRingHom - C (α w)).Separable)
    (hcrit : ∀ α : A →ₐ[k] AlgebraicClosure k, α e ≠ 0 → CriticalAt α e →
      (ratioEliminant (α e) (α w) (F.map α.toRingHom) m n).Separable) :
    Algebra.Smooth k (Ring e w F m n) := by
  let S := MvPolynomial (Fin 2) A
  have : Algebra.Smooth k S :=
    ⟨Algebra.FormallySmooth.comp k A S, Algebra.FinitePresentation.mvPolynomial_of_finitePresentation _⟩
  let f := relation e w F m n 0
  let g := relation e w F m n 1
  have hr : Set.range (relation e w F m n) = {f, g} :=
    Matrix.range_cons_cons_empty _ _ ![]
  change Algebra.Smooth k (S ⧸ Ideal.span (Set.range (relation e w F m n)))
  rw [hr]
  apply smooth_quotient_pair_of_geometric_minors
  intro φ hf hg
  let α := φ.comp (IsScalarTower.toAlgHom k A S)
  let x := φ (MvPolynomial.X 0)
  let y := φ (MvPolynomial.X 1)
  let G := F.map α.toRingHom
  obtain ⟨hxy, hrel⟩ := point_solves φ.toRingHom e w F m n hf hg
  change x * y = α e at hxy
  change x ^ m + y ^ n + G.eval y = α w at hrel
  have hmc' : (m : AlgebraicClosure k) ≠ 0 := by
    simpa using (algebraMap k (AlgebraicClosure k)).injective.ne hmc
  have hvertical (hv : verticalMinor G m n x y ≠ 0) :
      ∃ d d' : Derivation k S S, φ (jacobianMinor f g d d') ≠ 0 := by
    refine ⟨verticalDerivation k 0, verticalDerivation k 1, ?_⟩
    convert hv using 1
    simp only [f, g, jacobianMinor, verticalDerivation_zero_relation_zero k e w F m n,
      verticalDerivation_zero_relation_one k e w F m n, verticalDerivation_one_relation_zero k e w F m n,
      verticalDerivation_one_relation_one k e w F m n, map_add, map_mul, map_pow, map_sub, map_natCast]
    have hder := point_aeval φ.toRingHom F.derivative (MvPolynomial.X 1)
    change φ (F.derivative.aeval (MvPolynomial.X 1)) = (F.derivative.map α.toRingHom).eval y at hder
    rw [hder, ← derivative_map]
    change y * (_ + _) - x * (_ * x ^ (m - 1)) = verticalMinor G m n x y
    rw [verticalMinor, mul_left_comm x, ← pow_succ', Nat.sub_add_cancel hm]
  by_cases hz : α e = 0
  · obtain ⟨hc, hs⟩ := hzero α hz
    exact hvertical (verticalMinor_ne_zero_of_zero (α w) G hm hn hmc' (hxy.trans hz) hrel hc hs)
  by_cases hc : CriticalAt α e
  · exact hvertical (verticalMinor_ne_zero_of_separable _ _ G hm hxy hrel (hcrit α hz hc))
  obtain ⟨d, hd⟩ := exists_derivation_of_not_critical hc
  refine ⟨horizontalDerivation d, verticalDerivation k 0, ?_⟩
  simp only [f, g, jacobianMinor, horizontalDerivation_relation_zero d e w F m n, verticalDerivation_zero_relation_one k e w F m n,
    horizontalDerivation_relation_one d e w F m n (derivation_coeff_eq_zero_of_powers p d F hF) (hw d),
    mul_zero, sub_zero, map_mul, map_neg, map_natCast, map_pow]
  exact mul_ne_zero (neg_ne_zero.mpr hd) (endpoint_partial_ne_zero hmc' hxy hz)


/-- A simple old zero, detected by its cotangent differential, stays simple
on the endpoint sheet over a separable protected fibre. -/
theorem endpoint_not_critical_of_separable [Algebra.FormallySmooth k A]
    (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m)
    (β : Ring e w F m n →ₐ[k] AlgebraicClosure k)
    (hx : β (endpoint e w F m n) = 0)
    (hbase : ¬ CriticalAt (β.comp (IsScalarTower.toAlgHom k A _)) e)
    (hsep : (X ^ n + F.map (β.comp (IsScalarTower.toAlgHom k A _)).toRingHom
      - C ((β.comp (IsScalarTower.toAlgHom k A _)) w)).Separable) :
    ¬ CriticalAt β (endpoint e w F m n) := by
  let S := MvPolynomial (Fin 2) A
  let J := Ideal.span (Set.range (relation e w F m n))
  let φ := β.comp (Ideal.Quotient.mkₐ k J)
  let α := β.comp (IsScalarTower.toAlgHom k A _)
  let y := φ (MvPolynomial.X 1)
  let G := F.map α.toRingHom
  obtain ⟨d, hd⟩ := exists_derivation_of_not_critical hbase
  let f := relation e w F m n 0
  let g := relation e w F m n 1
  let h := horizontalDerivation d
  let u : Derivation k S S := verticalDerivation k 0
  let v : Derivation k S S := verticalDerivation k 1
  let t := tangentDerivation f g h u v
  have ht (i : Fin 2) : t (relation e w F m n i) = 0 := by
    fin_cases i
    · exact tangentDerivation_f f g h u v
    · exact tangentDerivation_g f g h u v
  obtain ⟨D, hD⟩ := exists_quotient_derivation_of_generators (relation e w F m n) t ht
  have hφ (i : Fin 2) : φ (relation e w F m n i) = 0 := by
    change β (Ideal.Quotient.mk J _) = 0
    have hmem : relation e w F m n i ∈ J := Ideal.subset_span (Set.mem_range_self i)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have hrel := (point_solves φ.toRingHom e w F m n (hφ 0) (hφ 1)).2
  change φ (MvPolynomial.X 0) ^ m + y ^ n + G.eval y = α w at hrel
  change φ (MvPolynomial.X 0) = 0 at hx
  rw [hx, zero_pow hm.ne', zero_add] at hrel
  have hroot : (X ^ n + G - C (α w)).eval y = 0 := by simpa [sub_eq_zero] using hrel
  change (X ^ n + G - C (α w)).Separable at hsep
  have hder : (X ^ n + G - C (α w)).derivative.eval y ≠ 0 :=
    hsep.aeval_derivative_ne_zero (x := y) hroot
  simp only [derivative_sub, derivative_C, sub_zero, derivative_add, derivative_X_pow,
    eval_add, eval_mul, eval_pow, eval_X, eval_C] at hder
  have hpartial : φ (v g) ≠ 0 := by
    rw [show v g = _ from verticalDerivation_one_relation_one k e w F m n]
    simp only [map_add, map_mul, map_natCast, map_pow]
    have hf := point_aeval φ.toRingHom F.derivative (MvPolynomial.X 1)
    change φ (F.derivative.aeval (MvPolynomial.X 1)) = (F.derivative.map α.toRingHom).eval y at hf
    rw [hf, ← derivative_map]
    exact hder
  have hux : u (MvPolynomial.X 0) = 1 := MvPolynomial.pderiv_X_self 0
  have hvx : v (MvPolynomial.X 0) = 0 := MvPolynomial.pderiv_X_of_ne (by decide)
  have hDX : β (D (endpoint e w F m n)) ≠ 0 := by
    rw [endpoint, hD]
    change φ (t (MvPolynomial.X 0)) ≠ 0
    simp only [t, tangentDerivation, Derivation.sub_apply, Derivation.smul_apply,
      smul_eq_mul, h, horizontalDerivation_X, hux, hvx, mul_zero, mul_one, zero_sub, sub_zero]
    simp only [jacobianMinor, show horizontalDerivation d f = -MvPolynomial.C (d e) from
      horizontalDerivation_relation_zero d e w F m n, show v f = MvPolynomial.X 0 from verticalDerivation_one_relation_zero k e w F m n,
      map_neg, map_sub, map_mul, hx, zero_mul, sub_zero, neg_mul, neg_neg]
    exact mul_ne_zero hd hpartial
  exact not_critical_of_derivation β D hDX

end Ordinary

section ClosedFibres

open Polynomial

/-- The differential of the endpoint is zero in the cotangent fibre over `T`. -/
def CriticalAtIdeal (k : Type*) [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
    (T : Ideal A) (e : A) : Prop :=
  (1 : A ⧸ T) ⊗ₜ[A] (KaehlerDifferential.D k A e) = 0

private theorem isMaximal_ker_geometricPoint {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] (α : A →ₐ[k] AlgebraicClosure k) :
    (RingHom.ker α.toRingHom).IsMaximal := by
  let := α.toRingHom.toAlgebra
  let : IsScalarTower k A (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq' α.comp_algebraMap.symm
  let := Algebra.IsIntegral.tower_top (S := A) (T := AlgebraicClosure k) k
  exact Algebra.ker_algebraMap_isMaximal_of_isIntegral A (AlgebraicClosure k)

/-- An endpoint is critical at a geometric point precisely when it is critical
in the residue field of the underlying closed point. -/
theorem criticalAt_iff_criticalAtIdeal_ker {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FormallySmooth k A]
    (α : A →ₐ[k] AlgebraicClosure k) (e : A) :
    CriticalAt α e ↔ CriticalAtIdeal k (RingHom.ker α.toRingHom) e := by
  let := α.toRingHom.toAlgebra
  apply not_iff_not.mp
  unfold CriticalAt CriticalAtIdeal
  change (1 : AlgebraicClosure k) ⊗ₜ[A] (KaehlerDifferential.D k A e) ≠ 0 ↔
    (1 : A ⧸ RingHom.ker α.toRingHom) ⊗ₜ[A] (KaehlerDifferential.D k A e) ≠ 0
  rw [noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) e,
    noncritical_iff_exists_derivation (k := k) (K := A ⧸ RingHom.ker α.toRingHom) e]
  apply exists_congr
  intro d
  change α (d e) ≠ 0 ↔ Ideal.Quotient.mk (RingHom.ker α.toRingHom) (d e) ≠ 0
  exact not_congr (Ideal.Quotient.eq_zero_iff_mem (I := RingHom.ker α.toRingHom)).symm

private theorem map_zeroFibrePol {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (G : A[X]) (n : ℕ) : (X ^ n + G + 1).map f = X ^ n + G.map f + 1 := by
  simp

private theorem map_ratioEliminant_closed {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (e w : A) (F : A[X]) (m n : ℕ) :
    (ratioEliminant e w F m n).map f = ratioEliminant (f e) (f w) (F.map f) m n := by
  simp [ratioEliminant]

set_option maxHeartbeats 500000 in
/-- Over the fixed prime field, smoothness of the mixed presentation follows
from separability of the indicated polynomials in the closed residue fields
over the zero and critical loci of the endpoint. -/
theorem smooth_of_protected_closed_fibres (p : ℕ) [Fact p.Prime]
    {A : Type*} [CommRing A] [Algebra (ZMod p) A] [CharP A p] [Algebra.Smooth (ZMod p) A]
    (e : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hpm : ¬ p ∣ m)
    (hF : ∀ i, ∃ a : A, F.coeff i = a ^ p) (hF0 : F.coeff 0 = 0)
    (hzero : ∀ T : Ideal A, T.IsMaximal → e ∈ T →
      (X ^ n + F.map (Ideal.Quotient.mk T) + 1).Separable)
    (hcrit : ∀ T : Ideal A, T.IsMaximal → e ∉ T → CriticalAtIdeal (ZMod p) T e →
      (ratioEliminant (Ideal.Quotient.mk T e) (-1) (F.map (Ideal.Quotient.mk T)) m n).Separable) :
    Algebra.Smooth (ZMod p) (Ring e (-1) F m n) := by
  refine smooth_of_protected_fibres (k := ZMod p) p e (-1) F hm hn
    (fun h ↦ hpm ((ZMod.natCast_eq_zero_iff m p).mp h)) hF (fun d ↦ by simp) ?_ ?_
  · intro α he
    refine ⟨by rw [← coeff_zero_eq_eval_zero, coeff_map, hF0]; simp, ?_⟩
    have hs := (hzero (RingHom.ker α.toRingHom) (isMaximal_ker_geometricPoint α) he).map
      (f := α.toRingHom.kerLift)
    have hcomp : α.toRingHom.kerLift.comp (Ideal.Quotient.mk (RingHom.ker α.toRingHom)) =
        α.toRingHom := by ext; rfl
    rw [map_zeroFibrePol, Polynomial.map_map, hcomp] at hs
    simpa using hs
  · intro α he hc
    have hs := (hcrit (RingHom.ker α.toRingHom) (isMaximal_ker_geometricPoint α) he
      ((criticalAt_iff_criticalAtIdeal_ker α e).mp hc)).map (f := α.toRingHom.kerLift)
    have hcomp : α.toRingHom.kerLift.comp (Ideal.Quotient.mk (RingHom.ker α.toRingHom)) =
        α.toRingHom := by ext; rfl
    rw [map_ratioEliminant_closed, Polynomial.map_map, hcomp, RingHom.kerLift_mk, map_neg, map_one] at hs
    rw [map_neg, map_one]
    exact hs

end ClosedFibres

end HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation

import HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Artinian.Module

/-!
# Specialization and endpoint fibres of an ordinary step

The mixed presentation commutes with base change. Over an endpoint zero the
constant term on the two axes decides when the fibre is their disjoint union.
-/

noncomputable section
open scoped TensorProduct
open Polynomial

namespace HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation

variable {A : Type*} [CommRing A]

/-- The images of the endpoint and ratio determine an algebra map. -/
theorem hom_ext {e w : A} {F : A[X]} {m n : ℕ} {B : Type*} [CommRing B] [Algebra A B]
    {u v : Ring e w F m n →ₐ[A] B}
    (hx : u (endpoint e w F m n) = v (endpoint e w F m n))
    (hy : u (ratio e w F m n) = v (ratio e w F m n)) : u = v := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_coordinates e w F m n)
  intro z hz
  rcases hz with rfl | hz
  · exact hx
  · obtain rfl := Set.mem_singleton_iff.mp hz
    exact hy

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual tensor product of an ordinary algebra is again the same
presentation over the new base, including when the endpoint specializes to zero. -/
def baseChangeEquiv (B : Type*) [CommRing B] [Algebra A B] (e w : A) (F : A[X]) (m n : ℕ) :
    B ⊗[A] Ring e w F m n ≃ₐ[B]
      Ring (algebraMap A B e) (algebraMap A B w) (F.map (algebraMap A B)) m n := by
  let e' := algebraMap A B e
  let w' := algebraMap A B w
  let G := F.map (algebraMap A B)
  let T := Ring e' w' G m n
  let x := endpoint e' w' G m n
  let y := ratio e' w' G m n
  let u₀ : Ring e w F m n →ₐ[A] T := lift e w F m n x y
    (by rw [IsScalarTower.algebraMap_apply A B T]; exact mul_coordinates ..)
    (by rw [← aeval_map_algebraMap B y F, IsScalarTower.algebraMap_apply A B T]
        exact coordinate_equation ..)
  let u := (AlgHom.liftEquiv A B (Ring e w F m n) T) u₀
  let inc : Ring e w F m n →ₐ[A] B ⊗[A] Ring e w F m n := Algebra.TensorProduct.includeRight
  let v : T →ₐ[B] B ⊗[A] Ring e w F m n :=
    lift e' w' G m n (inc (endpoint e w F m n)) (inc (ratio e w F m n))
      (by rw [← map_mul, mul_coordinates, inc.commutes]; exact IsScalarTower.algebraMap_apply ..)
      (by
        rw [show G = F.map (algebraMap A B) by rfl, aeval_map_algebraMap]
        calc
          _ = inc (endpoint e w F m n ^ m + ratio e w F m n ^ n + F.aeval (ratio e w F m n)) :=
            (congrArg₂ (· + ·) ((congrArg₂ (· + ·) (inc.map_pow _ _).symm
              (inc.map_pow _ _).symm).trans (inc.map_add _ _).symm)
              (aeval_algHom_apply inc _ F)).trans (inc.map_add _ _).symm
          _ = inc (algebraMap A _ w) := congrArg inc (coordinate_equation ..)
          _ = _ := (inc.commutes w).trans (IsScalarTower.algebraMap_apply ..))
  have ux : u (inc (endpoint e w F m n)) = x := by
    change (AlgHom.liftEquiv A B (Ring e w F m n) T u₀) (1 ⊗ₜ[A] _) = x
    rw [AlgHom.liftEquiv_tmul, one_smul]
    exact lift_endpoint ..
  have uy : u (inc (ratio e w F m n)) = y := by
    change (AlgHom.liftEquiv A B (Ring e w F m n) T u₀) (1 ⊗ₜ[A] _) = y
    rw [AlgHom.liftEquiv_tmul, one_smul]
    exact lift_ratio ..
  have vx : v x = inc (endpoint e w F m n) := lift_endpoint e' w' G m n _ _ _ _
  have vy : v y = inc (ratio e w F m n) := lift_ratio e' w' G m n _ _ _ _
  refine AlgEquiv.ofAlgHom u v ?_ ?_
  · apply hom_ext
    · exact (congrArg u vx).trans ux
    · exact (congrArg u vy).trans uy
  · apply Algebra.TensorProduct.ext_ring
    apply hom_ext (A := A) (e := e) (w := w) (F := F) (m := m) (n := n)
      (B := B ⊗[A] Ring e w F m n) (u := ((v.comp u).restrictScalars A).comp inc) (v := inc)
    · exact (congrArg v ux).trans vx
    · exact (congrArg v uy).trans vy

@[simp] theorem baseChangeEquiv_endpoint (B : Type*) [CommRing B] [Algebra A B]
    (e w : A) (F : A[X]) (m n : ℕ) :
    baseChangeEquiv B e w F m n (1 ⊗ₜ[A] endpoint e w F m n) =
      endpoint (algebraMap A B e) (algebraMap A B w) (F.map (algebraMap A B)) m n := by
  simp [baseChangeEquiv, AlgEquiv.ofAlgHom_apply]

@[simp] theorem baseChangeEquiv_ratio (B : Type*) [CommRing B] [Algebra A B]
    (e w : A) (F : A[X]) (m n : ℕ) :
    baseChangeEquiv B e w F m n (1 ⊗ₜ[A] ratio e w F m n) =
      ratio (algebraMap A B e) (algebraMap A B w) (F.map (algebraMap A B)) m n := by
  simp [baseChangeEquiv, AlgEquiv.ofAlgHom_apply]

section Polynomials

variable {k : Type*} [CommRing k]

/-- The ratio polynomial on the component where the new endpoint is zero. -/
def endpointZeroPolynomial (w : k) (F : k[X]) (n : ℕ) : k[X] :=
  X ^ n + (F - C w)

/-- The endpoint polynomial on the component where the new ratio is zero. -/
def ratioZeroPolynomial (w : k) (F : k[X]) (m : ℕ) : k[X] :=
  X ^ m - C (w - F.coeff 0)

theorem endpointZeroPolynomial_monic (w : k) (F : k[X]) {n : ℕ}
    (hF : F.natDegree < n) : (endpointZeroPolynomial w F n).Monic := by
  apply monic_X_pow_add
  apply degree_le_natDegree.trans_lt
  rw [natDegree_sub_C]
  exact_mod_cast hF

end Polynomials

section Endpoint

variable {k : Type*} [Field k]

theorem endpointZeroPolynomial_isMonicOfDegree (w : k) (F : k[X]) {n : ℕ}
    (hF : F.natDegree < n) : (endpointZeroPolynomial w F n).IsMonicOfDegree n :=
  (isMonicOfDegree_X_pow k n).add_right (by rw [natDegree_sub_C]; exact hF)

theorem ratioZeroPolynomial_isMonicOfDegree (w : k) (F : k[X]) {m : ℕ}
    (hm : 0 < m) : (ratioZeroPolynomial w F m).IsMonicOfDegree m := by
  unfold ratioZeroPolynomial
  rw [sub_eq_add_neg]
  apply (isMonicOfDegree_X_pow k m).add_right
  simpa only [natDegree_neg, natDegree_C] using hm

/-- When the ratio vanishes, each geometric endpoint has multiplicity one
provided the exponent is invertible in the residue field. -/
theorem ratioZeroPolynomial_separable (w : k) (F : k[X]) {m : ℕ}
    (hm : (m : k) ≠ 0) (hc : w - F.coeff 0 ≠ 0) :
    (ratioZeroPolynomial w F m).Separable :=
  separable_X_pow_sub_C (w - F.coeff 0) hm hc

private theorem endpointZeroPolynomial_equation (w : k) (F : k[X]) (n : ℕ) :
    let y := AdjoinRoot.root (endpointZeroPolynomial w F n)
    y ^ n + F.aeval y = algebraMap k _ w := by
  let P := endpointZeroPolynomial w F n
  have hz : P.aeval (AdjoinRoot.root P) = 0 :=
    (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self)
  change aeval (AdjoinRoot.root P) (X ^ n + (F - C w)) = 0 at hz
  simp only [map_add, map_sub, map_pow, aeval_X, aeval_C] at hz
  dsimp only
  linear_combination hz

private theorem ratioZeroPolynomial_equation (w : k) (F : k[X]) (m : ℕ) :
    AdjoinRoot.root (ratioZeroPolynomial w F m) ^ m =
      algebraMap k _ (w - F.coeff 0) := by
  let Q := ratioZeroPolynomial w F m
  have hz : Q.aeval (AdjoinRoot.root Q) = 0 :=
    (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self)
  change aeval (AdjoinRoot.root Q) (X ^ m - C (w - F.coeff 0)) = 0 at hz
  simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using hz

private def toEndpointZero (w : k) (F : k[X]) {m n : ℕ} (hm : 0 < m) :
    Ring 0 w F m n →ₐ[k] AdjoinRoot (endpointZeroPolynomial w F n) :=
  lift 0 w F m n 0 (AdjoinRoot.root _) (by simp)
    (by simpa only [zero_pow hm.ne', zero_add] using endpointZeroPolynomial_equation w F n)

private def toRatioZero (w : k) (F : k[X]) {m n : ℕ} (hn : 0 < n) :
    Ring 0 w F m n →ₐ[k] AdjoinRoot (ratioZeroPolynomial w F m) :=
  lift 0 w F m n (AdjoinRoot.root _) 0 (by simp) (by
    rw [zero_pow hn.ne', add_zero, ← coeff_zero_eq_aeval_zero', ratioZeroPolynomial_equation,
      map_sub, sub_add_cancel])

private theorem axis_maps_surjective (w : k) (F : k[X]) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hc : w - F.coeff 0 ≠ 0) :
    Function.Surjective ((toEndpointZero w F hm).prod (toRatioZero w F hn) :
      Ring 0 w F m n →ₐ[k] _) := by
  let P := endpointZeroPolynomial w F n
  let Q := ratioZeroPolynomial w F m
  let x := endpoint 0 w F m n
  let y := ratio 0 w F m n
  let f := toEndpointZero w F (n := n) hm
  let g := toRatioZero w F (m := m) hn
  have fx : f x = 0 := lift_endpoint ..
  have fy : f y = AdjoinRoot.root P := lift_ratio ..
  have gx : g x = AdjoinRoot.root Q := lift_endpoint ..
  have gy : g y = 0 := lift_ratio ..
  let c := w - F.coeff 0
  let t := algebraMap k (Ring 0 w F m n) c⁻¹ * x ^ m
  have ft : f t = 0 := by simp [t, map_pow, fx, zero_pow hm.ne']
  have gt : g t = 1 := by
    change g (algebraMap k _ c⁻¹ * x ^ m) = 1
    rw [map_mul, map_pow, g.commutes, gx, ratioZeroPolynomial_equation, ← map_mul]
    simp [c, hc]
  rintro ⟨a,b⟩
  obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective b
  refine ⟨(1-t) * u.aeval y + t * v.aeval x, Prod.ext ?_ ?_⟩
  · change f _ = _
    rw [map_add, map_mul, map_mul, map_sub, map_one, ft, sub_zero, one_mul,
      zero_mul, add_zero, ← aeval_algHom_apply, fy, AdjoinRoot.aeval_eq]
  · change g _ = _
    rw [map_add, map_mul, map_mul, map_sub, map_one, gt, sub_self, zero_mul,
      one_mul, zero_add, ← aeval_algHom_apply, gx, AdjoinRoot.aeval_eq]

/-- At an endpoint zero with distinct axes, the full algebra, including
multiplicities, splits as the two polynomial quotients of degrees n and m.
The first component has zero endpoint, the second zero ratio. -/
def endpointFibreEquiv (w : k) (F : k[X]) {m n : ℕ} (hm : 0 < m)
    (hF : F.natDegree < n) (hc : w - F.coeff 0 ≠ 0) :
    Ring 0 w F m n ≃ₐ[k]
      AdjoinRoot (endpointZeroPolynomial w F n) × AdjoinRoot (ratioZeroPolynomial w F m) := by
  have hn : 0 < n := by omega
  have hP := endpointZeroPolynomial_isMonicOfDegree w F hF
  have hQ := ratioZeroPolynomial_isMonicOfDegree w F hm
  let := hP.monic.finite_adjoinRoot
  let := hQ.monic.finite_adjoinRoot
  let := finite (0 : k) w F hm hF
  let φ := (toEndpointZero w F (n := n) hm).prod (toRatioZero w F (m := m) hn)
  apply AlgEquiv.ofBijective φ
  apply OrzechProperty.bijective_of_surjective_of_finrank_le φ.toLinearMap
    (axis_maps_surjective w F hm hn hc)
  have dimP : Module.finrank k (AdjoinRoot (endpointZeroPolynomial w F n)) = n :=
    finrank_quotient_span_eq_natDegree.trans hP.natDegree_eq
  have dimQ : Module.finrank k (AdjoinRoot (ratioZeroPolynomial w F m)) = m :=
    finrank_quotient_span_eq_natDegree.trans hQ.natDegree_eq
  rw [Module.finrank_prod, dimP, dimQ]
  have h := finrank_le_of_span_eq_top (span_signedPowers 0 w F _ _ hm hF
    (mul_coordinates ..) (coordinate_equation ..) (adjoin_coordinates ..))
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

@[simp] theorem endpointFibreEquiv_endpoint (w : k) (F : k[X]) {m n : ℕ} (hm : 0 < m)
    (hF : F.natDegree < n) (hc : w - F.coeff 0 ≠ 0) :
    endpointFibreEquiv w F hm hF hc (endpoint 0 w F m n) = (0, AdjoinRoot.root _) :=
  Prod.ext (lift_endpoint ..) (lift_endpoint ..)

@[simp] theorem endpointFibreEquiv_ratio (w : k) (F : k[X]) {m n : ℕ} (hm : 0 < m)
    (hF : F.natDegree < n) (hc : w - F.coeff 0 ≠ 0) :
    endpointFibreEquiv w F hm hF hc (ratio 0 w F m n) = (AdjoinRoot.root _, 0) :=
  Prod.ext (lift_ratio ..) (lift_ratio ..)

/-- Over any algebraically closed extension the two sheets have respectively
`n` and `m` distinct roots when the chosen first polynomial is separable
and the second exponent is invertible. -/
theorem endpointFibre_root_counts (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K]
    (w : k) (F : k[X]) {m n : ℕ} (hF : F.natDegree < n) (hc : w - F.coeff 0 ≠ 0)
    (hm : (m : k) ≠ 0) (hsep : (endpointZeroPolynomial w F n).Separable) :
    Fintype.card ((endpointZeroPolynomial w F n).rootSet K) = n ∧
      Fintype.card ((ratioZeroPolynomial w F m).rootSet K) = m := by
  have hpos : 0 < m := Nat.pos_of_ne_zero fun h => hm (by simp [h])
  constructor
  · exact (card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)).trans
      (endpointZeroPolynomial_isMonicOfDegree w F hF).natDegree_eq
  · exact (card_rootSet_eq_natDegree (ratioZeroPolynomial_separable w F hm hc)
        (IsAlgClosed.splits _)).trans (ratioZeroPolynomial_isMonicOfDegree w F hpos).natDegree_eq

/-- Both branches have reduced coordinate rings at a protected endpoint. -/
theorem endpointFibre_isReduced (w : k) (F : k[X]) {m n : ℕ}
    (hF : F.natDegree < n) (hc : w - F.coeff 0 ≠ 0)
    (hm : (m : k) ≠ 0) (hsep : (endpointZeroPolynomial w F n).Separable) :
    IsReduced (Ring 0 w F m n) := by
  have hred (P : k[X]) (hP : P.Separable) : IsReduced (AdjoinRoot P) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp
      (isRadical_iff_span_singleton.mp hP.squarefree.isRadical)
  let := hred _ hsep
  let := hred _ (ratioZeroPolynomial_separable w F hm hc)
  have hpos : 0 < m := Nat.pos_of_ne_zero fun h => hm (by simp [h])
  let φ := endpointFibreEquiv w F hpos hF hc
  exact isReduced_of_injective φ φ.injective

/-- The scheme-theoretic fibre at any field-valued point where the old endpoint
vanishes and the constant terms are distinct. -/
def specializedEndpointFibreEquiv (k : Type*) [Field k] [Algebra A k]
    (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hF : F.natDegree < n)
    (he : algebraMap A k e = 0)
    (hc : algebraMap A k w - (F.map (algebraMap A k)).coeff 0 ≠ 0) :
    k ⊗[A] Ring e w F m n ≃ₐ[k]
      AdjoinRoot (endpointZeroPolynomial (algebraMap A k w) (F.map (algebraMap A k)) n) ×
      AdjoinRoot (ratioZeroPolynomial (algebraMap A k w) (F.map (algebraMap A k)) m) := by
  let u := baseChangeEquiv k e w F m n
  rw [he] at u
  exact u.trans (endpointFibreEquiv _ _ hm (natDegree_map_le.trans_lt hF) hc)

/-- Away from the old endpoint the full fibre is monogenic in the ratio.
The comparison keeps any repeated factors of the ratio eliminant. -/
def nonzeroEndpointFibreEquiv (e w : k) (F : k[X]) {m n : ℕ} (he : e ≠ 0)
    (hm : 0 < m) (hF : F.natDegree < n) :
    Ring e w F m n ≃ₐ[k] AdjoinRoot (ratioEliminant e w F m n) := by
  let P := ratioEliminant e w F m n
  let y := AdjoinRoot.root P
  have h := exists_comparison_endpoint e w F m n he hm hF
  let f := lift e w F m n h.choose y h.choose_spec.1 h.choose_spec.2.1
  have fy : f (ratio e w F m n) = y := lift_ratio ..
  have hs : Function.Surjective f := by
    intro t
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective t
    refine ⟨g.aeval (ratio e w F m n), ?_⟩
    rw [← aeval_algHom_apply, fy, AdjoinRoot.aeval_eq]
  let := finite e w F hm hF
  let := (isMonicOfDegree_ratioEliminant e w F (m := m) hF).monic.finite_adjoinRoot
  apply AlgEquiv.ofBijective f
  apply OrzechProperty.bijective_of_surjective_of_finrank_le f.toLinearMap hs
  rw [h.choose_spec.2.2.2, Module.finrank_eq_card_basis (signedBasis e w F he hm hF)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

@[simp] theorem nonzeroEndpointFibreEquiv_ratio (e w : k) (F : k[X]) {m n : ℕ}
    (he : e ≠ 0) (hm : 0 < m) (hF : F.natDegree < n) :
    nonzeroEndpointFibreEquiv e w F he hm hF (ratio e w F m n) = AdjoinRoot.root _ := by
  have h := exists_comparison_endpoint e w F m n he hm hF
  exact lift_ratio e w F m n h.choose _ h.choose_spec.1 h.choose_spec.2.1

end Endpoint

section Divisors

private abbrev Modulo {R : Type*} [CommRing R] (a : R) := R ⧸ Ideal.span {a}

private def liftAtZero {R T : Type*} [CommRing R] [CommRing T] [Algebra A R] [Algebra A T]
    (z : R) (f : R →ₐ[A] T) (h : f z = 0) : Modulo z →ₐ[A] T :=
  Ideal.Quotient.liftₐ _ f fun _ hx =>
    (Ideal.span_singleton_le_iff_mem (RingHom.ker f.toRingHom)).2 h hx

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private def axisQuotientEquiv {R : Type*} [CommRing R] [Algebra A R]
    (z a : R) (e : A) (P : A[X])
    (hgen : Algebra.adjoin A ({z, a} : Set R) = ⊤)
    (he : algebraMap A (Modulo z) e = 0)
    (hP : P.aeval (Ideal.Quotient.mk (Ideal.span {z}) a) = 0)
    (f : R →ₐ[A] AdjoinRoot (P.map (Ideal.Quotient.mk (Ideal.span {e}))))
    (hfz : f z = 0) (hfa : f a = AdjoinRoot.root _) :
    Modulo z ≃ₐ[A] AdjoinRoot (P.map (Ideal.Quotient.mk (Ideal.span {e}))) := by
  let q := Ideal.Quotient.mkₐ A (Ideal.span {z})
  let P' := P.map (Ideal.Quotient.mk (Ideal.span {e}))
  let u := liftAtZero z f hfz
  let c := liftAtZero e (Algebra.ofId A (Modulo z)) he
  have hcoeff : c.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {e})) = algebraMap A _ := rfl
  let v : AdjoinRoot P' →ₐ[A] Modulo z := AdjoinRoot.liftAlgHom P' c (q a)
    (by unfold P'; rw [eval₂_map]
        change P.eval₂ (c.toRingHom.comp _) (q a) = 0
        rw [hcoeff]
        exact hP)
  have qz : q z = 0 := Ideal.Quotient.mk_singleton_self _
  have vr : v (AdjoinRoot.root P') = q a := AdjoinRoot.liftAlgHom_root ..
  refine AlgEquiv.ofAlgHom u v ?_ ?_
  · apply AdjoinRoot.algHom_ext'
    · apply Ideal.Quotient.algHom_ext A
      apply AlgHom.ext
      intro r
      exact (u.comp v |>.commutes r)
    · exact (congrArg u vr).trans hfa
  · apply Ideal.Quotient.algHom_ext A
    apply AlgHom.ext_of_adjoin_eq_top hgen
    intro t ht
    rcases ht with rfl | ht
    · change v (f t) = q t
      rw [hfz, map_zero, qz]
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact (congrArg v hfa).trans vr

private theorem mapped_equation {D : Type*} [CommRing D] [Algebra A D] (e w : A)
    (F : A[X]) (m n : ℕ) (q : Ring e w F m n →ₐ[A] D) :
    q (endpoint e w F m n) ^ m + q (ratio e w F m n) ^ n +
      F.aeval (q (ratio e w F m n)) = algebraMap A D w := by
  simpa only [map_add, map_pow, ← aeval_algHom_apply, q.commutes] using
    congrArg q (coordinate_equation e w F m n)

private theorem root_modulo (e : A) (P : A[X]) :
    P.aeval (AdjoinRoot.root (P.map (Ideal.Quotient.mk (Ideal.span {e})))) = 0 := by
  rw [← aeval_map_algebraMap (Modulo e)]
  exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self

private theorem constant_modulo_eq_zero (e : A) (P : A[X]) :
    algebraMap A (AdjoinRoot (P.map (Ideal.Quotient.mk (Ideal.span {e})))) e = 0 := by
  rw [IsScalarTower.algebraMap_apply A (Modulo e)]
  exact (congrArg (algebraMap (Modulo e) _) (Ideal.Quotient.mk_singleton_self e)).trans
    (map_zero _)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The closed subscheme cut out by the new endpoint is the monogenic family
with equation `Y^n+F(Y)-w` over the old endpoint divisor. This description
also holds when that divisor has nilpotents. -/
def endpointDivisorEquiv (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) :
    (Ring e w F m n ⧸ Ideal.span {endpoint e w F m n}) ≃ₐ[A]
      AdjoinRoot ((endpointZeroPolynomial w F n).map (Ideal.Quotient.mk (Ideal.span {e}))) := by
  let x := endpoint e w F m n
  let y := ratio e w F m n
  let P := endpointZeroPolynomial w F n
  let q := Ideal.Quotient.mkₐ A (Ideal.span {x})
  let t := AdjoinRoot.root (P.map (Ideal.Quotient.mk (Ideal.span {e})))
  have hr := root_modulo e P
  change (aeval t) (X ^ n + (F - C w)) = 0 at hr
  simp only [map_add, map_sub, map_pow, aeval_X, aeval_C] at hr
  let f := lift e w F m n 0 t (by rw [zero_mul, constant_modulo_eq_zero e P])
    (by rw [zero_pow hm.ne', zero_add]; linear_combination hr)
  have qx : q x = 0 := Ideal.Quotient.mk_singleton_self _
  apply axisQuotientEquiv x y e P (adjoin_coordinates ..) _ _ f (lift_endpoint ..) (lift_ratio ..)
  · rw [← q.commutes, ← mul_coordinates e w F m n, map_mul]
    exact mul_eq_zero_of_left qx _
  · have h := mapped_equation (D := Modulo x) e w F m n q
    change q x ^ m + q y ^ n + F.aeval (q y) = _ at h
    have hpow : q x ^ m = 0 := by rw [qx]; exact (zero_pow hm.ne' : (0 : Modulo x) ^ m = 0)
    rw [hpow, zero_add] at h
    change (aeval (q y)) (X ^ n + (F - C w)) = 0
    simp only [map_add, map_pow, map_sub, aeval_X, aeval_C]
    linear_combination h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The closed subscheme cut out by the ratio is the family of `m`th roots
of `w-F(0)` over the old endpoint divisor. -/
def ratioDivisorEquiv (e w : A) (F : A[X]) {m n : ℕ} (hn : 0 < n) :
    (Ring e w F m n ⧸ Ideal.span {ratio e w F m n}) ≃ₐ[A]
      AdjoinRoot ((ratioZeroPolynomial w F m).map (Ideal.Quotient.mk (Ideal.span {e}))) := by
  let x := endpoint e w F m n
  let y := ratio e w F m n
  let Q := ratioZeroPolynomial w F m
  let q := Ideal.Quotient.mkₐ A (Ideal.span {y})
  let t := AdjoinRoot.root (Q.map (Ideal.Quotient.mk (Ideal.span {e})))
  have hr := root_modulo e Q
  change (aeval t) (X ^ m - C (w - F.coeff 0)) = 0 at hr
  simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hr
  let f := lift e w F m n t 0 (by rw [mul_zero, constant_modulo_eq_zero e Q])
    (by rw [zero_pow hn.ne', add_zero, ← coeff_zero_eq_aeval_zero', hr, sub_add_cancel])
  have qy : q y = 0 := Ideal.Quotient.mk_singleton_self _
  apply axisQuotientEquiv y x e Q _ _ _ f (lift_ratio ..) (lift_endpoint ..)
  · rw [Set.pair_comm]
    exact adjoin_coordinates ..
  · rw [← q.commutes, ← mul_coordinates e w F m n, map_mul]
    exact mul_eq_zero_of_right _ qy
  · have h := mapped_equation (D := Modulo y) e w F m n q
    change q x ^ m + q y ^ n + F.aeval (q y) = _ at h
    have hpow : q y ^ n = 0 := by rw [qy]; exact (zero_pow hn.ne' : (0 : Modulo y) ^ n = 0)
    rw [hpow, add_zero, qy, ← coeff_zero_eq_aeval_zero'] at h
    change (aeval (q x)) (X ^ m - C (w - F.coeff 0)) = 0
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    linear_combination h

/-- A monic polynomial over a reduced Artinian base defines a reduced algebra
if it is separable at every closed point of that base. -/
theorem isReduced_adjoinRoot_of_separable_residues {R : Type*} [CommRing R] [IsReduced R]
    [IsArtinianRing R] (P : R[X]) (hP : P.Monic)
    (hsep : ∀ I : MaximalSpectrum R, (P.map (Ideal.Quotient.mk I.asIdeal)).Separable) :
    IsReduced (AdjoinRoot P) := by
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  apply isRadical_iff_span_singleton.mp
  intro n g hdiv
  apply (modByMonic_eq_zero_iff_dvd hP).mp
  ext j
  simp only [coeff_zero]
  apply (IsArtinianRing.equivPi R).injective
  funext I
  let π := Ideal.Quotient.mk I.asIdeal
  let : Field (R ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
  have hd : P.map π ∣ g.map π ^ n := by simpa using Polynomial.map_dvd π hdiv
  have hr : (g %ₘ P).map π = 0 :=
    (map_modByMonic π hP).trans ((modByMonic_eq_zero_iff_dvd (hP.map π)).2
      ((hsep I).squarefree.isRadical _ _ hd))
  change π ((g %ₘ P).coeff j) = π 0
  simpa only [coeff_map, coeff_zero, map_zero] using congrArg (fun p : (R ⧸ I.asIdeal)[X] =>
    p.coeff j) hr

/-- Reducedness propagates from an Artinian endpoint divisor once all the
chosen endpoint polynomials are separable at its closed points. -/
theorem endpointDivisor_isRadical (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m)
    (he : (Ideal.span ({e} : Set A)).IsRadical) [IsArtinianRing (A ⧸ Ideal.span {e})]
    (hF : F.natDegree < n)
    (hsep : ∀ I : MaximalSpectrum (A ⧸ Ideal.span {e}),
      (((endpointZeroPolynomial w F n).map (Ideal.Quotient.mk (Ideal.span {e}))).map
        (Ideal.Quotient.mk I.asIdeal)).Separable) :
    (Ideal.span ({endpoint e w F m n} : Set (Ring e w F m n))).IsRadical := by
  let := (Ideal.isRadical_iff_quotient_reduced _).mp he
  let := isReduced_adjoinRoot_of_separable_residues _ ((endpointZeroPolynomial_monic w F hF).map _) hsep
  let φ := endpointDivisorEquiv e w F (n := n) hm
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr (isReduced_of_injective φ φ.injective)

end Divisors

end HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation

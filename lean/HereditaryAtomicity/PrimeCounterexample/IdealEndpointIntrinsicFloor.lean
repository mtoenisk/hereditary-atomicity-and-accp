import HereditaryAtomicity.PrimeCounterexample.IdealEndpointIntrinsicChart
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointOrdinaryMinimum
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointChartDescent

/-! # The fractional loss in the actual next affine ideal -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open IdealEndpointGluing Polynomial
open scoped WithZero Polynomial

variable {A B U E : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Field U] [Field E] [Algebra A B] [Algebra A U] [Algebra B E] [IsFractionRing B E]
    [Algebra A E] [IsScalarTower A B E]

omit [IsDomain B] in
/-- A single chosen affine model, carrying the marked ideal recurrence and
the signed Newton pole, loses at most m/(m+n) of the marked ideal minimum.
The proof takes place in the fraction field, then returns to the actual ideal. -/
theorem selected_component_ideal_floor (j : B →ₐ[A] U) (hj : Function.Injective j)
    (J : Ideal A) (y : B) (gen : j.range = extension J (j y)) (J' : Ideal B)
    (recurrence : J.map (algebraMap A B) = Ideal.span {y}*J')
    (H W : A) (F : A[X]) {m n q ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ)
    (hmq : m=ℓ*q) (hF : F.natDegree < n) (hy : y ≠ 0) (hH : H ≠ 0)
    (power : J^ℓ = Ideal.span {H}) (root : aeval y (eliminant H W F m n q) = 0)
    (v : Valuation E ℤᵐ⁰) (injective : Function.Injective (algebraMap A E))
    (classes : ∀ a : A, a≠0 → ((v (algebraMap A E a)).log : ZMod (m+n))=0)
    (primitive : IsUnit ((v (algebraMap B E y)).log : ZMod (m+n)))
    (L : NonnegativeAdditiveLength A) (sizeB : B → ℝ) (w θ μ : ℝ)
    (hw : 0 ≤ w) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hμ : 0 ≤ μ)
    (base : ∀ a : A, a≠0 → L.degree a = w*(v (algebraMap A E a)).log)
    (size : ∀ b : B, b≠0 → sizeB b = w*(v (algebraMap B E b)).log)
    (old : ∀ a ∈ J, a ≠ 0 → μ ≤ L.degree a)
    (ratio : w*(v (algebraMap B E y)).log = θ*(L.degree H/(ℓ : ℝ))) :
    ∀ z ∈ J', z ≠ 0 → (1-θ)*μ ≤ sizeB z := by
  let y' := algebraMap B E y
  have hy' : y' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B E)).mpr hy
  let T := extension J y'
  let e := intrinsicChartEquiv (E := E) j hj J y gen
  have he (z : T) : algebraMap B E (e z) = z := intrinsicChartEquiv_coe j hj J y gen z
  have he' : e.symm.toRingHom.comp (algebraMap A B) = algebraMap A T := RingHom.ext e.symm.commutes
  have hroot : aeval y' (eliminant H W F m n q) = 0 :=
    (aeval_algHom_apply (IsScalarTower.toAlgHom A B E) y _).trans
      ((congrArg (algebraMap B E) root).trans (map_zero _))
  have hy_eq : e.symm.toRingHom y = IdealEndpointGluing.ratio J y' :=
    e.symm_apply_eq.mpr (intrinsicChartEquiv_ratio (E := E) j hj J y gen).symm
  have hrec : J'.map e.symm.toRingHom = nextIdeal J y' := by
    apply (Ideal.span_singleton_mul_right_inj
      (show IdealEndpointGluing.ratio J y' ≠ 0 from fun h => hy' (congrArg Subtype.val h))).mp
    have h := congrArg (Ideal.map e.symm.toRingHom) recurrence
    rw [Ideal.map_map,he',Ideal.map_mul,Ideal.map_span,Set.image_singleton,hy_eq] at h
    exact h.symm.trans (ratio_mul_nextIdeal J y' hy').symm
  intro z hz hn
  have ht : e.symm z ∈ nextIdeal J y' := hrec ▸ Ideal.mem_map_of_mem _ hz
  have h := ordinary_next_ideal_floor J hm hℓ hmq hF hy' hH power hroot
    (independent_powers_of_pole_classes v injective hy' classes primitive) v injective
    classes primitive L w θ μ hw base hθ hθ' hμ old ratio (e.symm z) ht
    ((map_ne_zero_iff _ e.symm.injective).mpr hn)
  have hval : (e.symm z : E) = algebraMap B E z :=
    (he (e.symm z)).symm.trans (congrArg (algebraMap B E) (e.apply_symm_apply z))
  rw [hval,← size z hn] at h
  exact h

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

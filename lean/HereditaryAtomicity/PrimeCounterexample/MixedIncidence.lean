import HereditaryAtomicity.PrimeCounterexample.MixedOrdinary
import HereditaryAtomicity.AffinePerfection.BertiniBirational
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Polynomial
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Specializing the incidence equations of the marked cubic

Two independent graph equations persist as a regular pair over a principal
open in the parameter space. Quasi-finiteness of the horizontal candidate
scheme then transfers their height bound to the old stage.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedIncidence

open scoped TensorProduct Polynomial

/-- Every prime containing a regular pair has height at least two,
including when the ambient ring has several components. -/
theorem two_le_height_of_regular_pair {B : Type*} [CommRing B] (h g : B)
    (hh : IsLeftRegular h) (hg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {h}) g))
    (P : Ideal B) [P.IsPrime] (hhP : h ∈ P) (hgP : g ∈ P) : 2 ≤ P.height := by
  let I : Ideal B := Ideal.span {h}
  obtain ⟨M, hM, hMP⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := P)
    (P.span_singleton_le_iff_mem.mpr hhP)
  have : M.IsPrime := hM.isPrime
  have h₁ : 1 ≤ M.height := (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp hh))).trans
    (Ideal.height_mono hM.le)
  have hgM : g ∉ M := by
    rw [Ideal.minimalPrimes_eq_comap] at hM
    obtain ⟨q, hq, rfl⟩ := hM
    intro hqg
    change Ideal.Quotient.mk I g ∈ q at hqg
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hqg hq
      (isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp hg))
  have hlt := lt_of_le_of_ne hMP (fun he => hgM (he ▸ hgP))
  exact (add_le_add_left h₁ 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

/-- Quasi-finite maps preserve strict chains under contraction. -/
theorem height_le_height_under_of_quasiFinite {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.QuasiFinite A B] (P : PrimeSpectrum B) :
    P.asIdeal.height ≤ (P.asIdeal.under A).height := by
  let φ := PrimeSpectrum.comap (algebraMap A B)
  have hφ : StrictMono φ := by
    intro p q hpq
    refine lt_of_le_of_ne (Ideal.comap_mono hpq.le) ?_
    intro he
    apply hpq.ne
    apply PrimeSpectrum.ext
    exact Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) _ _ hpq.le
      (congrArg PrimeSpectrum.asIdeal he)
  change P.asIdeal.height ≤ (φ P).asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
  exact Order.height_le_height_apply_of_strictMono _ hφ P

private theorem regular_tmul_of_flat {R B E : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing E] [Algebra R E] [Module.Flat R E] (h : B) (hr : IsLeftRegular h) :
    IsLeftRegular ((1 : E) ⊗ₜ[R] h) := by
  let g := LinearMap.mulLeft R h
  have hm (z : E ⊗[R] B) : (g.lTensor E) z = ((1 : E) ⊗ₜ[R] h) * z := by
    induction z using TensorProduct.inductionOn with
    | tmul e b => simp [g, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp [map_add, mul_add, hx, hy]
  intro x y hxy
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := E) g hr
  simpa only [hm] using hxy

private theorem regular_congr {B C : Type*} [CommRing B] [CommRing C] (e : B ≃+* C)
    {h : B} (hr : IsLeftRegular h) : IsLeftRegular (e h) := by
  intro x y he
  apply e.symm.injective
  apply hr
  simpa only [map_mul, e.symm_apply_apply] using congrArg e.symm he

/-- A single nonzero parameter function works for both equations, with
arbitrary subsequent specialization. -/
theorem exists_principalOpen_regular_pair {R B : Type*} [CommRing R] [IsDomain R]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B] (h g : B) (hh : IsLeftRegular h)
    (hg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {h}) g)) :
    ∃ a : R, a ≠ 0 ∧ ∀ {E : Type*} [CommRing E] [Algebra R E], IsUnit (algebraMap R E a) →
      IsLeftRegular ((1 : E) ⊗ₜ[R] h) ∧
        IsLeftRegular (Ideal.Quotient.mk (Ideal.span {(1 : E) ⊗ₜ[R] h}) ((1 : E) ⊗ₜ[R] g)) := by
  let I : Ideal B := Ideal.span {h}
  obtain ⟨a, ha, fa⟩ := AffinePerfection.exists_principalOpen_isLeftRegular_of_generic_fiber
    (R := R) (F := FractionRing R) h (regular_tmul_of_flat (R := R) h hh)
  obtain ⟨b, hb, fb⟩ := AffinePerfection.exists_principalOpen_isLeftRegular_of_generic_fiber
    (R := R) (F := FractionRing R) (Ideal.Quotient.mk I g) (regular_tmul_of_flat (R := R) _ hg)
  refine ⟨a*b, mul_ne_zero ha hb, ?_⟩
  intro E _ _ hu
  rw [map_mul, IsUnit.mul_iff] at hu
  refine ⟨fa hu.1, ?_⟩
  let inc : B →ₐ[R] E ⊗[R] B := Algebra.TensorProduct.includeRight
  have he : I.map inc.toRingHom = Ideal.span {(1 : E) ⊗ₜ[R] h} := by
    rw [show I = Ideal.span {h} from rfl, Ideal.map_span, Set.image_singleton]
    rfl
  rw [← he]
  let eqv := Algebra.TensorProduct.tensorQuotientEquiv (R := R) E B E I
  exact regular_congr eqv.toRingEquiv (fb hu.2)

open Polynomial MixedOrdinary OrdinaryPresentation

/-- A fixed coefficient of the horizontal equation is invertible on the
chosen old chart. Every residue polynomial is consequently nonzero,
even at primes where its degree drops. -/
theorem quasiFinite_adjoinRoot_of_isUnit_coeff {A : Type*} [CommRing A]
    (H : A[X]) (j : ℕ) (hj : IsUnit (H.coeff j)) : Algebra.QuasiFinite A (AdjoinRoot H) := by
  constructor
  intro P _
  let K := P.ResidueField
  let H' := H.map (algebraMap A K)
  have hH' : H' ≠ 0 := by
    intro he
    have hu := hj.map (algebraMap A K)
    have hz := congrArg (fun q : K[X] => q.coeff j) he
    exact hu.ne_zero (by simpa [H'] using hz)
  let ψ := AdjoinRoot.mkₐ H
  let eqv := Polynomial.fiberEquivQuotient ψ AdjoinRoot.mk_surjective P
  have hk : RingHom.ker ψ.toRingHom = Ideal.span {H} := Ideal.mk_ker
  have he : (RingHom.ker ψ.toRingHom).map (mapRingHom (algebraMap A K)) = Ideal.span {H'} := by
    rw [hk, Ideal.map_span, Set.image_singleton]
    rfl
  have : Module.Finite P.ResidueField (P.ResidueField[X] ⧸ Ideal.span {H'}) :=
    (AdjoinRoot.powerBasis hH').finite
  exact Module.Finite.equiv ((eqv.trans (Ideal.quotientEquivAlgOfEq K he)).symm.toLinearEquiv)

/-- Inverting the ratio retains the quasi-finiteness of the horizontal
equation. -/
theorem quasiFinite_horizontal_chart {A : Type*} [CommRing A]
    (H : A[X]) (j : ℕ) (hj : IsUnit (H.coeff j)) :
    Algebra.QuasiFinite A (Localization.Away (AdjoinRoot.root H)) := by
  let := quasiFinite_adjoinRoot_of_isUnit_coeff H j hj
  infer_instance

/-- The affine graph cutting out prescribed constant and linear cubic
coefficients is a regular pair over any coefficient ring. The coefficient
ring can already contain the quadratic and cubic parameters. -/
theorem graph_regular_pair {D : Type*} [CommRing D] (u v : D) :
    let h : D[X][X] := X - C (C u)
    let g : D[X][X] := C (X - C v)
    IsLeftRegular h ∧ IsLeftRegular (Ideal.Quotient.mk (Ideal.span {h}) g) := by
  dsimp only
  refine ⟨(monic_X_sub_C _).isRegular.1, ?_⟩
  let e := quotientSpanXSubCAlgEquiv (C u)
  have hv : IsLeftRegular (X - C v) := (monic_X_sub_C _).isRegular.1
  have he : e (Ideal.Quotient.mk _ (C (X - C v))) = X - C v := by
    simp [e, quotientSpanXSubCAlgEquiv_mk]
  rw [← he] at hv
  have hr := regular_congr e.symm.toRingEquiv hv
  change IsLeftRegular (e.symm (e (Ideal.Quotient.mk _ (C (X - C v))))) at hr
  rwa [e.symm_apply_apply] at hr

/-- Over the horizontal chart the invertible ratio identifies the common
roots of the full tagged eliminant and its derivative with the graph of
two regular functions of the remaining cubic coefficients. -/
def prescribedCoefficients {B : Type*} [CommRing B]
    (e w : B) (T : B[X]) (m n : ℕ) (u : Bˣ) (c₂ c₃ : B) : B × B :=
  let H := ratioEliminant e w T m n
  let y : B := u
  let ai : B := ↑((u ^ m : Bˣ)⁻¹)
  let value := ai * (-H.eval y)
  let slope := ai * (-H.derivative.eval y - ((X ^ m : B[X]).derivative.eval y) * value)
  (cubicJetEquiv y c₂ c₃).symm (value, slope)

theorem double_root_iff_prescribedCoefficients {B : Type*} [CommRing B]
    (e w : B) (T : B[X]) (m n : ℕ) (u : Bˣ) (c₀ c₁ c₂ c₃ : B) :
    let P := ratioEliminant e w (T + cubic c₀ c₁ c₂ c₃) m n
    (P.eval (u : B) = 0 ∧ P.derivative.eval (u : B) = 0) ↔
      (c₀, c₁) = prescribedCoefficients e w T m n u c₂ c₃ := by
  let H := ratioEliminant e w T m n
  let M : B[X] := X ^ m
  let g := cubic c₀ c₁ c₂ c₃
  let y : B := u
  let a : Bˣ := u ^ m
  let r := H.eval y
  let s := H.derivative.eval y
  let b := M.derivative.eval y
  let z := g.eval y
  let v := g.derivative.eval y
  have hp : ratioEliminant e w (T + g) m n = H + M * g := by
    unfold H M ratioEliminant
    ring
  have ha : M.eval (u : B) = (a : B) := by simp [M, a]
  dsimp only
  rw [show cubic c₀ c₁ c₂ c₃ = g from rfl, hp]
  simp only [derivative_add, derivative_mul, eval_add, eval_mul, ha]
  change (r + (a : B) * z = 0 ∧ s + (b*z + (a : B)*v) = 0) ↔ _
  rw [prescribedCoefficients, Equiv.eq_symm_apply]
  change _ ↔ (z,v) = ((a⁻¹ : Bˣ) * (-r), (a⁻¹ : Bˣ) * (-s - b * ((a⁻¹ : Bˣ) * (-r))))
  rw [Prod.ext_iff]
  constructor
  · rintro ⟨h₀, h₁⟩
    have hz : z = (a⁻¹ : Bˣ) * (-r) := by
      calc z = (a⁻¹ : Bˣ) * ((a : B) * z) := by simp [← mul_assoc]
           _ = _ := by rw [show (a : B)*z = -r by linear_combination h₀]
    refine ⟨hz, ?_⟩
    change v = (a⁻¹ : Bˣ) * (-s - b * ((a⁻¹ : Bˣ) * (-r)))
    rw [← hz]
    calc v = (a⁻¹ : Bˣ) * ((a : B) * v) := by simp [← mul_assoc]
         _ = _ := by rw [show (a : B)*v = -s - b*z by linear_combination h₁]
  · rintro ⟨hz, hv⟩
    change z = (a⁻¹ : Bˣ) * (-r) at hz
    change v = (a⁻¹ : Bˣ) * (-s - b * ((a⁻¹ : Bˣ) * (-r))) at hv
    rw [hz, hv]
    simp [← mul_assoc]

end HereditaryAtomicity.PrimeCounterexample.MixedIncidence

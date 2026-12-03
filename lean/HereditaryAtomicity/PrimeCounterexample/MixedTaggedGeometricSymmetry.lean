import HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricOpen
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Coefficient automorphisms of the geometric tagged discriminant open -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart

open Polynomial MixedSpecialization MixedTangentLineMap
open scoped Polynomial

variable {k I J : Type*} [Field k] [Fintype I] [Fintype J]

/-- A coefficient automorphism of the constant field fixes all four cubic coordinates. -/
abbrev coefficientEquiv (α : k ≃+* k) : Coeff k ≃+* Coeff k :=
  MvPolynomial.mapEquiv (Fin 4) α

@[simp] theorem coefficientEquiv_X (α : k ≃+* k) (j : Fin 4) :
    coefficientEquiv α (MvPolynomial.X j) = MvPolynomial.X j := by
  simp [coefficientEquiv]

/-- The universal section over an extended constant field is obtained by mapping its coefficients. -/
theorem map_universalTagged_hom {L : Type*} [Field L] (α : k →+* L) (e w : k) (h : J → k)
    (slot : J → ℕ) (m n : ℕ) :
    (universalTagged e w h slot m n).map (MvPolynomial.map α) =
      universalTagged (α e) (α w) (α ∘ h) slot m n := by
  have hC : (MvPolynomial.map (σ := Fin 4) α).comp MvPolynomial.C =
      MvPolynomial.C.comp α := RingHom.ext fun _ => MvPolynomial.map_C _ _
  rw [universalTagged_map, hC, universalTagged, ← map_taggedGraph α,
    Polynomial.map_map, mapRingHom_comp]
  simp [universalCubic]

/-- The entire defining equation of the discriminant open commutes with extension of constants. -/
theorem map_openParameter_hom {L : Type*} [Field L] (α : k →+* L) (e w : I → k)
    (h : I → J → k) (slot : J → ℕ) (m n : ℕ) :
    MvPolynomial.map α (openParameter e w h slot m n) =
      openParameter (α ∘ e) (α ∘ w) (fun i => α ∘ h i) slot m n := by
  let φ := MvPolynomial.map (σ := Fin 4) α
  have hinj : Function.Injective φ := MvPolynomial.map_injective α α.injective
  let Q := ∏ i, family e w h slot m n i
  have hQ : Q.map φ = ∏ i, family (α ∘ e) (α ∘ w) (fun i => α ∘ h i) slot m n i := by
    change (∏ i, family e w h slot m n i).map φ = _
    rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ => map_universalTagged_hom α (e i) (w i) (h i) slot m n
  change φ (MvPolynomial.X 3 * Q.resultant Q.derivative) = MvPolynomial.X 3 * _
  have hX : φ (MvPolynomial.X 3) = MvPolynomial.X 3 := MvPolynomial.map_X α _
  rw [map_mul, hX, ← hQ, derivative_map]
  apply congrArg (MvPolynomial.X 3 * ·)
  simp only [natDegree_map_eq_of_injective hinj, resultant_map_map]

/-- The universal tagged section commutes with simultaneous transport of its scalar data. -/
theorem map_universalTagged (α : k ≃+* k) (e w : k) (h : J → k) (slot : J → ℕ) (m n : ℕ) :
    (universalTagged e w h slot m n).map (coefficientEquiv α).toRingHom =
      universalTagged (α e) (α w) (α ∘ h) slot m n :=
  map_universalTagged_hom α.toRingHom e w h slot m n

variable (e w : I → k) (h : I → J → k) (slot : J → ℕ) (m n : ℕ)
variable (α : k ≃+* k) (ℓ : Equiv.Perm I)
  (he : ∀ i, α (e i) = e (ℓ i)) (hw : ∀ i, α (w i) = w (ℓ i))
  (hh : ∀ i j, α (h i j) = h (ℓ i) j)

include he hw hh in
omit [Fintype I] in
theorem map_family (i : I) : (family e w h slot m n i).map (coefficientEquiv α).toRingHom =
    family e w h slot m n (ℓ i) := by
  have hh' : α ∘ h i = h (ℓ i) := funext (hh i)
  rw [family, map_universalTagged, he, hw, hh']

include he hw hh in
/-- Permuting the labels fixes the derivative resultant of the whole product and the degree-three coordinate. -/
theorem coefficientEquiv_parameter : coefficientEquiv α (openParameter e w h slot m n) =
    openParameter e w h slot m n := by
  let P := family e w h slot m n
  let Q := ∏ i, P i
  let φ := (coefficientEquiv α).toRingHom
  have hQ : Q.map φ = Q := by
    change (∏ i, P i).map φ = ∏ i, P i
    rw [Polynomial.map_prod]
    exact (Finset.prod_congr rfl fun i _ => map_family e w h slot m n α ℓ he hw hh i).trans
      (Equiv.prod_comp ℓ P)
  have hD : Q.derivative.map φ = Q.derivative := by rw [← derivative_map, hQ]
  have hres : φ (Q.resultant Q.derivative) = Q.resultant Q.derivative := by
    rw [← resultant_map_map, hQ, hD]
  change coefficientEquiv α (MvPolynomial.X 3 * Q.resultant Q.derivative) =
    MvPolynomial.X 3 * Q.resultant Q.derivative
  rw [map_mul, coefficientEquiv_X]
  exact congrArg (MvPolynomial.X 3 * ·) hres

section Localization

variable {A : Type*} [CommRing A]

/-- A ring automorphism fixing the defining equation of a principal open acts on its localization. -/
def awayEquiv (g : A) (f : A ≃+* A) (hg : f g = g) : Localization.Away g ≃+* Localization.Away g :=
  IsLocalization.ringEquivOfRingEquiv (Localization.Away g) (Localization.Away g) f
    (M := Submonoid.powers g) (T := Submonoid.powers g) (by rw [Submonoid.map_powers]; exact congrArg _ hg)

@[simp] theorem awayEquiv_algebraMap (g : A) (f : A ≃+* A) (hg : f g = g) (x : A) :
    awayEquiv g f hg (algebraMap A (Localization.Away g) x) =
      algebraMap A (Localization.Away g) (f x) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ x

/-- The period of an automorphism is preserved on a principal open that it fixes. -/
theorem awayEquiv_pow_eq_one (g : A) (f : A ≃+* A) (hg : f g = g) (N : ℕ) (hN : f ^ N = 1) :
    awayEquiv g f hg ^ N = 1 := by
  let S := Localization.Away g
  have hpow (d : ℕ) (x : A) : (awayEquiv g f hg ^ d) (algebraMap A S x) =
      algebraMap A S ((f ^ d) x) := by
    induction d with
    | zero => rfl
    | succ d ih => rw [pow_succ', pow_succ', RingAut.mul_apply, RingAut.mul_apply, ih, awayEquiv_algebraMap]
  apply RingEquiv.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers g)
  apply RingHom.ext
  intro x
  change (awayEquiv g f hg ^ N) (algebraMap A S x) = algebraMap A S x
  rw [hpow, hN, RingAut.one_apply]

end Localization

/-- The coefficient automorphism on the actual tagged geometric parameter ring. -/
def baseEquiv : Base e w h slot m n ≃+* Base e w h slot m n :=
  awayEquiv (openParameter e w h slot m n) (coefficientEquiv α)
    (coefficientEquiv_parameter e w h slot m n α ℓ he hw hh)

/-- Localized scalar constants transform according to the original field automorphism. -/
theorem baseEquiv_C (x : k) :
    baseEquiv e w h slot m n α ℓ he hw hh
        (algebraMap (Coeff k) (Base e w h slot m n) (MvPolynomial.C x)) =
      algebraMap (Coeff k) (Base e w h slot m n) (MvPolynomial.C (α x)) := by
  rw [baseEquiv, awayEquiv_algebraMap]
  simp [coefficientEquiv]

/-- All four parameters are fixed on the localized ring. -/
theorem baseEquiv_X (v : Fin 4) :
    baseEquiv e w h slot m n α ℓ he hw hh
        (algebraMap (Coeff k) (Base e w h slot m n) (MvPolynomial.X v)) =
      algebraMap (Coeff k) (Base e w h slot m n) (MvPolynomial.X v) := by
  rw [baseEquiv, awayEquiv_algebraMap, coefficientEquiv_X]

/-- The localized factors transform through the same permutation of labels. -/
theorem map_localized (i : I) :
    (localized e w h slot m n i).map (baseEquiv e w h slot m n α ℓ he hw hh).toRingHom =
      localized e w h slot m n (ℓ i) := by
  let S := Base e w h slot m n
  let β := baseEquiv e w h slot m n α ℓ he hw hh
  have hcomp : β.toRingHom.comp (algebraMap (Coeff k) S) =
      (algebraMap (Coeff k) S).comp (coefficientEquiv α).toRingHom :=
    RingHom.ext fun x => awayEquiv_algebraMap _ _ (coefficientEquiv_parameter e w h slot m n α ℓ he hw hh) x
  change ((family e w h slot m n i).map _).map β.toRingHom = _
  rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, map_family e w h slot m n α ℓ he hw hh i]

/-- The localized action has period dividing the period on the constant field. -/
theorem baseEquiv_pow_eq_one (N : ℕ) (hN : α ^ N = 1) :
    baseEquiv e w h slot m n α ℓ he hw hh ^ N = 1 := by
  apply awayEquiv_pow_eq_one
  let ψ : (k ≃+* k) →* (Coeff k ≃+* Coeff k) :=
    { toFun := coefficientEquiv
      map_one' := MvPolynomial.mapEquiv_refl (Fin 4)
      map_mul' := fun u v => (MvPolynomial.mapEquiv_trans (Fin 4) v u).symm }
  exact (map_pow ψ α N).symm.trans ((congrArg ψ hN).trans (map_one ψ))

/-- Over a fixed constant subfield the localized coefficient action is linear. -/
def baseAlgEquiv {K : Type*} [Field K] [Algebra K k] (σ : k ≃ₐ[K] k)
    (he' : ∀ i, σ (e i) = e (ℓ i)) (hw' : ∀ i, σ (w i) = w (ℓ i))
    (hh' : ∀ i j, σ (h i j) = h (ℓ i) j) :
    letI := ((algebraMap (Coeff k) (Base e w h slot m n)).comp
      (MvPolynomial.C.comp (algebraMap K k))).toAlgebra
    Base e w h slot m n ≃ₐ[K] Base e w h slot m n := by
  let S := Base e w h slot m n
  let : Algebra K S := ((algebraMap (Coeff k) S).comp (MvPolynomial.C.comp (algebraMap K k))).toAlgebra
  apply AlgEquiv.ofRingEquiv (f := baseEquiv e w h slot m n σ.toRingEquiv ℓ he' hw' hh')
  intro c
  change baseEquiv e w h slot m n σ.toRingEquiv ℓ he' hw' hh'
      (algebraMap (Coeff k) S (MvPolynomial.C (algebraMap K k c))) =
    algebraMap (Coeff k) S (MvPolynomial.C (algebraMap K k c))
  rw [baseEquiv_C]
  exact congrArg (fun x => algebraMap (Coeff k) S (MvPolynomial.C x)) (σ.commutes c)

end HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricChart

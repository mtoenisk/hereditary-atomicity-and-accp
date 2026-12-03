import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSmoothOpen
import Mathlib.RingTheory.Localization.Algebra

/-! # Smooth coefficient charts of a monogenic ordinary hypersurface

Localizing the coefficient ring at a and retaining the same monogenic
coordinate localizes the original hypersurface at a. The nonvanishing of
a derivative computed in this polynomial chart therefore tests the
actual height-one local ring of the original hypersurface.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointNormal

open Polynomial
open scoped Polynomial
variable {A : Type*} [CommRing A]

/-- The coefficient-change map on the monogenic equation. -/
def coefficientOpenMap (G : A[X]) (a : A) : AdjoinRoot G →+* AdjoinRoot (G.map (algebraMap A (Localization.Away a))) :=
  AdjoinRoot.map _ _ _ (dvd_refl _)

/-- The selected algebra structure comes from the canonical coefficient-change map. -/
@[instance_reducible] def coefficientOpenAlgebra (G : A[X]) (a : A) : Algebra (AdjoinRoot G) (AdjoinRoot (G.map (algebraMap A (Localization.Away a)))) :=
  (coefficientOpenMap G a).toAlgebra

attribute [local instance] coefficientOpenAlgebra

attribute [local instance] Polynomial.algebra in
/-- Base localization commutes with adjoining a root of any polynomial. -/
theorem coefficientOpen_isLocalization (G : A[X]) (a : A) :
    IsLocalization.Away (AdjoinRoot.of G a) (AdjoinRoot (G.map (algebraMap A (Localization.Away a)))) := by
  let V := Localization.Away a
  let g := algebraMap A V
  let F := G.map g
  let j := AdjoinRoot.mk G
  let q := AdjoinRoot.mk F
  let : IsLocalization ((Submonoid.powers a).map (C : A →+* A[X])) V[X] := Polynomial.isLocalization _ _
  have h₁ : q.comp (algebraMap A[X] V[X]) = (algebraMap (AdjoinRoot G) (AdjoinRoot F)).comp j := by
    apply Polynomial.ringHom_ext
    · intro z
      change AdjoinRoot.mk F ((C z).map g) = AdjoinRoot.map g G F (dvd_refl _) (AdjoinRoot.of G z)
      simp
    · change AdjoinRoot.mk F (X.map g) = AdjoinRoot.map g G F (dvd_refl _) (AdjoinRoot.root G)
      simp
  have h₂ : RingHom.ker q ≤ (RingHom.ker j).map (algebraMap A[X] V[X]) := by
    change RingHom.ker (Ideal.Quotient.mk (Ideal.span {F})) ≤ (RingHom.ker (Ideal.Quotient.mk (Ideal.span {G}))).map _
    rw [Ideal.mk_ker,Ideal.mk_ker,Ideal.map_span,Set.image_singleton]
    exact le_rfl
  have h := IsLocalization.of_surjective ((Submonoid.powers a).map (C : A →+* A[X])) V[X]
    j (AdjoinRoot.mk_surjective (g := G)) q (AdjoinRoot.mk_surjective (g := F)) h₁ h₂
  simpa only [Submonoid.map_powers,j,AdjoinRoot.mk_C] using h

/-- A normal localization on a coefficient chart computes the original
local ring at the contracted prime. -/
theorem normal_of_coefficient_chart_prime (G : A[X]) (a : A) (P : Ideal (AdjoinRoot G)) [P.IsPrime]
    (Q : Ideal (AdjoinRoot (G.map (algebraMap A (Localization.Away a))))) [Q.IsPrime]
    (h : Q.comap (coefficientOpenMap G a) = P)
    [IsIntegrallyClosed (Localization.AtPrime Q)] : IsIntegrallyClosed (Localization.AtPrime P) := by
  let R := AdjoinRoot G
  let C := AdjoinRoot (G.map (algebraMap A (Localization.Away a)))
  let T := Localization.AtPrime Q
  let : IsLocalization.Away (AdjoinRoot.of G a) C := coefficientOpen_isLocalization G a
  have hloc := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (.powers (AdjoinRoot.of G a)) T Q
  let : IsLocalization.AtPrime T P := h ▸ hloc
  exact IsIntegrallyClosed.of_equiv (R := T)
    (IsLocalization.algEquiv P.primeCompl T (Localization.AtPrime P)).toRingEquiv

set_option backward.isDefEq.respectTransparency false in
/-- A derivative tested at the actual residue map of the old prime
certifies normality of its original hypersurface localization. -/
theorem localized_derivative_properties {k : Type*} [Field k] [Algebra k A]
    (G : A[X]) [IsDomain (AdjoinRoot G)] (P : Ideal (AdjoinRoot G)) [P.IsPrime] (a : A)
    [Algebra.Smooth k (Localization.Away a)]
    (ha : IsUnit (((algebraMap (AdjoinRoot G) P.ResidueField).comp (AdjoinRoot.of G)) a))
    (D : Derivation k (Localization.Away a)[X] (Localization.Away a)[X])
    (hD : (D (G.map (algebraMap A (Localization.Away a)))).eval₂
      (IsLocalization.Away.lift (S := Localization.Away a) a ha)
      (algebraMap (AdjoinRoot G) P.ResidueField (AdjoinRoot.root G)) ≠ 0) :
    IsIntegrallyClosed (Localization.AtPrime P) ∧ Algebra.IsSmoothAt k P := by
  let V := Localization.Away a
  let F := G.map (algebraMap A V)
  let R := AdjoinRoot G
  let C := AdjoinRoot F
  let π := algebraMap R P.ResidueField
  let α := π.comp (AdjoinRoot.of G)
  let β := IsLocalization.Away.lift (S := V) a ha
  let y := π (AdjoinRoot.root G)
  have hβα : β.comp (algebraMap A V) = α := RingHom.ext fun z => IsLocalization.Away.lift_eq (S := V) a ha z
  have he : F.eval₂ β y = 0 := by
    rw [show F = G.map (algebraMap A V) from rfl,eval₂_map,hβα]
    change G.eval₂ (π.comp (AdjoinRoot.of G)) (π (AdjoinRoot.root G)) = 0
    rw [← hom_eval₂]
    change π (aeval (AdjoinRoot.root G) G) = 0
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,map_zero]
  let ψ : C →+* P.ResidueField := AdjoinRoot.lift β y he
  let Q := RingHom.ker ψ
  have hψ : ψ.comp (coefficientOpenMap G a) = π := by
    apply AdjoinRoot.ringHom_ext
    · ext z
      change ψ (AdjoinRoot.map (algebraMap A V) G F (dvd_refl _) (AdjoinRoot.of G z)) = π (AdjoinRoot.of G z)
      rw [AdjoinRoot.map_of]
      exact (AdjoinRoot.lift_of _).trans (DFunLike.congr_fun hβα z)
    · change ψ (AdjoinRoot.map (algebraMap A V) G F (dvd_refl _) (AdjoinRoot.root G)) = y
      rw [AdjoinRoot.map_root]
      exact AdjoinRoot.lift_root _
  have hunder : Q.comap (coefficientOpenMap G a) = P := by
    change RingHom.ker (ψ.comp (coefficientOpenMap G a)) = P
    rw [hψ,Ideal.ker_algebraMap_residueField]
  let : IsLocalization.Away (AdjoinRoot.of G a) C := coefficientOpen_isLocalization G a
  have ha' : AdjoinRoot.of G a ≠ 0 := fun hz => ha.ne_zero (by change π (AdjoinRoot.of G a) = 0; rw [hz,map_zero])
  let : IsDomain C := IsLocalization.Away.isDomain C ha'
  let : IsDomain (V[X] ⧸ Ideal.span {F}) := ‹IsDomain C›
  let : Algebra.Smooth k V[X] := ⟨Algebra.FormallySmooth.comp k V V[X], inferInstance⟩
  have hprime : Q.IsPrime := RingHom.ker_isPrime ψ
  have hd : AdjoinRoot.mk F (D F) ∉ Q := by
    change ψ (AdjoinRoot.mk F (D F)) ≠ 0
    exact hD
  let : IsIntegrallyClosed (Localization.AtPrime Q) :=
    @HypersurfaceJacobian.isIntegrallyClosed_atPrime_of_derivative V[X] _ k _ _ _ F _ D Q hprime hd
  refine ⟨normal_of_coefficient_chart_prime G a P Q hunder,?_⟩
  let : Algebra.FinitePresentation k (V[X] ⧸ Ideal.span {F}) := Algebra.FinitePresentation.quotient
    (Submodule.fg_span (Set.finite_singleton F))
  have hs := (Algebra.basicOpen_subset_smoothLocus_iff (R := k)
    (f := Ideal.Quotient.mk (Ideal.span {F}) (D F))).mpr
    (HypersurfaceJacobian.smooth_away_derivative F D).formallySmooth
  have hsQ : (⟨Q,hprime⟩ : PrimeSpectrum C) ∈ Algebra.smoothLocus k C := hs
    (show (⟨Q,hprime⟩ : PrimeSpectrum (V[X] ⧸ Ideal.span {F})) ∈ PrimeSpectrum.basicOpen _ from hd)
  let : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq fun z => by
    change AdjoinRoot.of F (algebraMap k V z) =
      AdjoinRoot.map (algebraMap A V) G F (dvd_refl _) (AdjoinRoot.of G (algebraMap k A z))
    rw [AdjoinRoot.map_of]
    exact congrArg (AdjoinRoot.of F) (IsScalarTower.algebraMap_apply k A V z)
  rw [← Algebra.smoothLocus_comap_of_isLocalization (R := k) (Af := C) (AdjoinRoot.of G a)] at hsQ
  have he : PrimeSpectrum.comap (algebraMap R C) ⟨Q,hprime⟩ = ⟨P,inferInstance⟩ := PrimeSpectrum.ext hunder
  change PrimeSpectrum.comap (algebraMap R C) ⟨Q,hprime⟩ ∈ Algebra.smoothLocus k R at hsQ
  rwa [he] at hsQ

theorem normal_of_coefficient_derivative {k : Type*} [Field k] [Algebra k A]
    (G : A[X]) [IsDomain (AdjoinRoot G)] (P : Ideal (AdjoinRoot G)) [P.IsPrime] (a : A)
    [Algebra.Smooth k (Localization.Away a)]
    (ha : IsUnit (((algebraMap (AdjoinRoot G) P.ResidueField).comp (AdjoinRoot.of G)) a))
    (D : Derivation k (Localization.Away a)[X] (Localization.Away a)[X])
    (hD : (D (G.map (algebraMap A (Localization.Away a)))).eval₂
      (IsLocalization.Away.lift (S := Localization.Away a) a ha)
      (algebraMap (AdjoinRoot G) P.ResidueField (AdjoinRoot.root G)) ≠ 0) :
    IsIntegrallyClosed (Localization.AtPrime P) :=
  (localized_derivative_properties G P a ha D hD).1

theorem smooth_of_coefficient_derivative {k : Type*} [Field k] [Algebra k A]
    (G : A[X]) [IsDomain (AdjoinRoot G)] (P : Ideal (AdjoinRoot G)) [P.IsPrime] (a : A)
    [Algebra.Smooth k (Localization.Away a)]
    (ha : IsUnit (((algebraMap (AdjoinRoot G) P.ResidueField).comp (AdjoinRoot.of G)) a))
    (D : Derivation k (Localization.Away a)[X] (Localization.Away a)[X])
    (hD : (D (G.map (algebraMap A (Localization.Away a)))).eval₂
      (IsLocalization.Away.lift (S := Localization.Away a) a ha)
      (algebraMap (AdjoinRoot G) P.ResidueField (AdjoinRoot.root G)) ≠ 0) :
    Algebra.IsSmoothAt k P :=
  (localized_derivative_properties G P a ha D hD).2

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointNormal

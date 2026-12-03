import HereditaryAtomicity.PrimeCounterexample.IdealEndpointProtectedChart
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricEtale
import Mathlib.RingTheory.Smooth.Fiber

/-!
# Étaleness on the protected ordinary fibre

The two separability tests for a protected divisor remain valid after extending
its residue field to an algebraic closure. The finite geometric fibre is thus
reduced. Étale descent over the field and flatness of the ordinary chart give
smoothness over the ground field at every prime above that divisor.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open Polynomial
open scoped TensorProduct

section Chart

variable {A B E : Type*} [CommRing A] [CommRing B] [Field E]
variable [Algebra A B] [Algebra A E] [Algebra B E] [IsScalarTower A B E]
variable (k : Type*) [Field k] [Algebra B k]

/-- The protected fibre of a trivializing chart remains reduced over the
algebraic closure of the residue field. -/
theorem chart_geometric_fibre_isReduced [IsDomain B] (J : Ideal A) {y : E} {σ : B}
    (hJ : J.map (algebraMap A B) = Ideal.span {σ}) (H W : A) (Q : A[X]) {m n q ℓ : ℕ}
    (hy : y ≠ 0) (hm : 0 < m) (hmeq : m = ℓ*q) (hH : J^ℓ = Ideal.span {H})
    (hQ : Q.natDegree < n) (hgen : (eliminant H W Q m n q).aeval y = 0)
    (hzero : algebraMap B k σ = 0 →
      let f := (algebraMap B k).comp (algebraMap A B)
      f W - (Q.map f).coeff 0 ≠ 0 ∧ (m : k) ≠ 0 ∧
        (OrdinaryPresentation.endpointZeroPolynomial (f W) (Q.map f) n).Separable)
    (hnz : algebraMap B k σ ≠ 0 →
      ((eliminant H W Q m n q).map ((algebraMap B k).comp (algebraMap A B))).Separable) :
    IsReduced (AlgebraicClosure k ⊗[k] (k ⊗[B] Chart B J y)) := by
  let L := AlgebraicClosure k
  let i := algebraMap k L
  let u := (algebraMap B k).comp (algebraMap A B)
  have hmap : algebraMap B L = i.comp (algebraMap B k) := IsScalarTower.algebraMap_eq B k L
  have hred : IsReduced (L ⊗[B] Chart B J y) := by
    apply chart_fibre_isReduced L J hJ H W Q hy hm hmeq hH hQ hgen
    · intro hz
      dsimp only
      rw [hmap] at hz ⊢
      change i (algebraMap B k σ) = 0 at hz
      obtain ⟨hw,hm',hs⟩ := hzero ((map_eq_zero_iff i i.injective).mp hz)
      change i (u W) - (Q.map (i.comp u)).coeff 0 ≠ 0 ∧ (m : L) ≠ 0 ∧
        (OrdinaryPresentation.endpointZeroPolynomial (i (u W)) (Q.map (i.comp u)) n).Separable
      refine ⟨?_, ?_, ?_⟩
      · simpa only [u, Polynomial.coeff_map, RingHom.comp_apply, ← map_sub] using (map_ne_zero_iff i i.injective).mpr hw
      · simpa only [map_natCast] using (map_ne_zero_iff i i.injective).mpr hm'
      · simpa only [OrdinaryPresentation.endpointZeroPolynomial, Polynomial.map_add,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_C,
          Polynomial.map_map] using (hs.map (f := i))
    · intro hz
      rw [hmap] at hz ⊢
      change i (algebraMap B k σ) ≠ 0 at hz
      have hs := hnz (fun h => hz (h ▸ map_zero i))
      change ((eliminant H W Q m n q).map (i.comp u)).Separable
      simpa only [Polynomial.map_map] using hs.map (f := i)
  let e := Algebra.TensorProduct.cancelBaseChange B k L L (Chart B J y)
  exact isReduced_of_injective e e.injective

end Chart

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]

/-- The fibre of the global finite extension over the old protected prime
is étale, including when its residue field is imperfect. -/
theorem etale_fibre_at_protected_prime [IsDomain A] (P : Ideal A) [P.IsPrime]
    (J : Ideal A) {y : E} [Module.Finite A (extension J y)]
    (hinj : Function.Injective (algebraMap A E)) (H W : A) (Q : A[X]) {m n q ℓ : ℕ}
    (hy : y ≠ 0) (hm : 0 < m) (hℓ : 0 < ℓ) (hmeq : m = ℓ*q)
    (hH : J^ℓ = Ideal.span {H}) (hH0 : H ≠ 0) (hQ : Q.natDegree < n)
    (hgen : (eliminant H W Q m n q).aeval y = 0)
    (hzero : J ≤ P →
      let f := algebraMap A P.ResidueField
      f W - (Q.map f).coeff 0 ≠ 0 ∧ (m : P.ResidueField) ≠ 0 ∧
        (OrdinaryPresentation.endpointZeroPolynomial (f W) (Q.map f) n).Separable)
    (hnz : ¬ J ≤ P → ((eliminant H W Q m n q).map (algebraMap A P.ResidueField)).Separable) :
    Algebra.Etale P.ResidueField (P.Fiber (extension J y)) := by
  let B' := Localization.AtPrime P
  let d := algebraMap A E
  have hden (r : P.primeCompl) : IsUnit (d r) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff d hinj).mpr (fun hz => r.property (hz ▸ P.zero_mem)))
  let f : B' →+* E := IsLocalization.lift hden
  let : Algebra B' E := f.toAlgebra
  let : IsScalarTower A B' E := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq hden a).symm
  have hH' : algebraMap A B' H ≠ 0 := by
    intro hz
    apply (map_ne_zero_iff d hinj).mpr hH0
    rw [show d H = algebraMap B' E (algebraMap A B' H) from IsScalarTower.algebraMap_apply ..,
      hz, map_zero]
  obtain ⟨σ, hJ⟩ := exists_generator_of_principal_power (B := B') J hℓ hH hH'
  let k' := P.ResidueField
  have hcomp : (algebraMap B' k').comp (algebraMap A B') = algebraMap A k' :=
    (IsScalarTower.algebraMap_eq A B' k').symm
  have htest : algebraMap B' k' σ = 0 ↔ J ≤ P := by
    change σ ∈ RingHom.ker (algebraMap B' k') ↔ _
    rw [← Ideal.span_singleton_le_iff_mem, ← hJ, Ideal.map_le_iff_le_comap,
      RingHom.comap_ker, hcomp, Ideal.ker_algebraMap_residueField]
  let c := chartFibreEquiv (B := B') k' P.primeCompl J y
  have : Module.Finite k' (k' ⊗[B'] Chart B' J y) :=
    Module.Finite.of_surjective c.symm.toLinearMap c.symm.surjective
  have : IsReduced (AlgebraicClosure k' ⊗[k'] (k' ⊗[B'] Chart B' J y)) := by
    apply chart_geometric_fibre_isReduced k' J hJ H W Q hy hm hmeq hH hQ hgen
    · intro hz
      dsimp only
      rw [← IsScalarTower.algebraMap_eq A B' k']
      exact hzero (htest.mp hz)
    · intro hz
      rw [← IsScalarTower.algebraMap_eq A B' k']
      exact hnz (fun h => hz (htest.mpr h))
  have := IdealEndpointFibre.etale_of_reduced_geometric_fibre k' (k' ⊗[B'] Chart B' J y)
  exact Algebra.Etale.of_equiv c

/-- At every prime over a protected fibre, relative smoothness carries the
old smoothness over the ground field to the successor. -/
theorem smoothAt_of_protected_fibre {k B : Type*} [Field k] [CommRing B]
    [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
    [Algebra.FinitePresentation A B] [Module.Flat A B]
    (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver P]
    [Algebra.IsSmoothAt k P] [Algebra.Etale P.ResidueField (P.Fiber B)] :
    Algebra.IsSmoothAt k Q := by
  have : Algebra.IsSmoothAt A Q := Algebra.IsSmoothAt.of_formallySmooth_fiber P Q
  let := Localization.AtPrime.algebraOfLiesOver P Q
  have : Algebra.FormallySmooth (Localization.AtPrime P) (Localization.AtPrime Q) :=
    Algebra.FormallySmooth.localization_base P.primeCompl
  exact Algebra.FormallySmooth.comp k (Localization.AtPrime P) (Localization.AtPrime Q)

/-- At a zero of the new ratio, the old prime contains the marked ideal.
The degree-`n` separability test and the tame nonzero constant suffice to
carry the old smooth chart through this prime. -/
theorem smoothAt_of_ratio_mem {k : Type*} [Field k] [Algebra k A]
    [IsDomain A] [IsNoetherianRing A] (J : Ideal A) {y : E}
    [Algebra k (extension J y)] [IsScalarTower k A (extension J y)]
    [Module.Flat A (extension J y)] [Module.Finite A (extension J y)]
    (Q : Ideal (extension J y)) [Q.IsPrime] [Algebra.IsSmoothAt k (Q.under A)]
    (hyQ : ratio J y ∈ Q) (hinj : Function.Injective (algebraMap A E))
    (H W : A) (F : A[X]) {m n q ℓ : ℕ} (hy : y ≠ 0) (hm : 0 < m) (hℓ : 0 < ℓ)
    (hmeq : m = ℓ*q) (hH : J^ℓ = Ideal.span {H}) (hH0 : H ≠ 0) (hF : F.natDegree < n)
    (hgen : (eliminant H W F m n q).aeval y = 0)
    (hzero : let f := algebraMap A (Q.under A).ResidueField
      f W - (F.map f).coeff 0 ≠ 0 ∧ (m : (Q.under A).ResidueField) ≠ 0 ∧
        (OrdinaryPresentation.endpointZeroPolynomial (f W) (F.map f) n).Separable) :
    Algebra.IsSmoothAt k Q := by
  have hJ : J ≤ Q.under A := Ideal.map_le_iff_le_comap.mp (by
    rw [← ratio_mul_nextIdeal J y hy]
    exact (Ideal.mul_le_inf.trans inf_le_left).trans (Q.span_singleton_le_iff_mem.mpr hyQ))
  have := etale_fibre_at_protected_prime (Q.under A) J hinj H W F hy hm hℓ hmeq hH hH0
    hF hgen (fun _ => hzero) (fun h => (h hJ).elim)
  have : Algebra.FinitePresentation A (extension J y) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact smoothAt_of_protected_fibre (Q.under A) Q

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

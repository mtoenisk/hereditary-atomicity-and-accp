import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricRealization
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSuccessorGeometry
import HereditaryAtomicity.PrimeCounterexample.MixedSelectedSuccessor

/-! # Arithmetic invariants of a realized ordinary component

The geometric codimension-one calculation gives an arithmetic normal domain.
Normality and the two reduced ideals persist under later algebraic constant
extensions, while the geometric model supplies codimension-one smoothness for
the next choice of coefficients.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open Polynomial
open scoped TensorProduct nonZeroDivisors

universe u

/-- The properties of an ordinary component and of its two marks needed
when extending the constants in a later round. -/
structure ArithmeticGeometry {k A B : Type*} {Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing A] [CommRing B] [Algebra A B] [Algebra k B] (I J : Ideal B) (M : ℕ) : Prop where
  finite : Module.Finite A B
  projective : Module.Projective A B
  rank_eq : Module.finrank A B = M
  normal : IsIntegrallyClosed B
  fixed_radical : I.IsRadical
  next_radical : J.IsRadical
  geometric_smooth : ∀ P : PrimeSpectrum (Ω ⊗[k] B), P.asIdeal.height ≤ 1 →
    Algebra.IsSmoothAt Ω P.asIdeal
  after_constants : ∀ (T : Type u) [Field T] [Algebra k T] [Algebra.IsAlgebraic k T],
    IsDomain (T ⊗[k] B) ∧ IsIntegrallyClosed (T ⊗[k] B) ∧
      (I.map (Algebra.TensorProduct.includeRight : B →ₐ[k] T ⊗[k] B).toRingHom).IsRadical ∧
      (J.map (Algebra.TensorProduct.includeRight : B →ₐ[k] T ⊗[k] B).toRingHom).IsRadical

variable {k Ω R A G E L : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    [CommRing R] [CommRing A] [IsDomain A] [CommRing G] [IsDomain G] [Field E] [Field L]
    [Algebra R A] [Algebra R G] [Algebra k A] [Algebra k G] [Algebra Ω G] [Algebra A G]
    [IsScalarTower R A G] [IsScalarTower k A G] [IsScalarTower k Ω G] [Algebra.IsPushout k Ω A G]
    [Algebra A E] [Algebra G L] [Algebra A L] [IsScalarTower A G L]

theorem arithmeticGeometry (g : E →ₐ[A] L) (I : Ideal R) (J : Ideal A) {y : E}
    [Algebra k (extension J y)] [IsScalarTower k A (extension J y)]
    [Algebra Ω (extension (J.map (algebraMap A G)) (g y))]
    [IsScalarTower Ω G (extension (J.map (algebraMap A G)) (g y))]
    {H W : A} {F : A[X]} {m n q ℓ : ℕ}
    (hm : 0 < m) (heq : m = ℓ*q) (hy : y ≠ 0) (hp : J^ℓ = Ideal.span {H})
    (hH : H ≠ 0) (hF : F.natDegree < n) (he : (eliminant H W F m n q).aeval y = 0)
    (hi : LinearIndependent A (fun i : Fin (m+n) => y^i.val))
    (hi' : LinearIndependent G (fun i : Fin (m+n) => (g y)^i.val))
    {v h : G}
    (geom : RealizedGeometry (k := Ω) I (J.map (algebraMap A G)) (g y) v h ℓ (m+n)) :
    ArithmeticGeometry (k := k) (Ω := Ω) (A := A)
      (I.map ((algebraMap A (extension J y)).comp (algebraMap R A))) (nextIdeal J y) (m+n) := by
  let B := extension J y
  let C := extension (J.map (algebraMap A G)) (g y)
  let e := geometricChartEquiv (k := k) (Ω := Ω) g J hm heq hy hp hH hF he hi hi'
  let hmap := geometricChartEquiv_comp_includeRight (k := k) (Ω := Ω) g J hm heq hy hp hH hF he hi hi'
  let I' := I.map ((algebraMap A B).comp (algebraMap R A))
  have hI : (I'.map (e.toRingHom.comp
      (Algebra.TensorProduct.includeRight : B →ₐ[k] Ω ⊗[k] B).toRingHom)).IsRadical := by
    rw [hmap]
    dsimp only [I']
    rw [Ideal.map_map, extensionCoeffMap_comp_ground, ← IsScalarTower.algebraMap_eq R A G]
    exact geom.fixed_radical
  have hJ : ((nextIdeal J y).map (e.toRingHom.comp
      (Algebra.TensorProduct.includeRight : B →ₐ[k] Ω ⊗[k] B).toRingHom)).IsRadical := by
    rw [hmap, nextIdeal_map_coeff g J hy]
    exact geom.next_radical
  let : IsIntegrallyClosed C := geom.normal
  have hd : IsDomain (Ω ⊗[k] B) := e.injective.isDomain _
  have hn : IsIntegrallyClosed (Ω ⊗[k] B) := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  have hℓ : ℓ ≠ 0 := fun hz => hm.ne' (by simp [heq,hz])
  have hunit : IsUnit (J : FractionalIdeal A⁰ (FractionRing A)) := by
    simpa using IdealEndpointUnion.invertible_map_of_principal_pow (RingHom.id A) J hℓ hH hp
  let : Module.Finite A B := finite_extension J y
    (J.fg_of_isUnit (IsFractionRing.injective A _) hunit) H W F hm heq hF hy hp he
  refine ⟨inferInstance, projective_extension J hunit hm heq hF hy hp he hi,
    extension_finrank J hm heq hF hy hp he hi, (normalDomain_of_geometric_equiv e).2,
    radical_of_geometric_equiv e I' hI, radical_of_geometric_equiv e _ hJ,
    MixedOrdinarySuccessor.Data.smooth_height_one_of_equiv e.symm geom.smooth, ?_⟩
  intro T _ _ _
  exact ⟨(MixedOrdinarySuccessor.Data.normalDomain_after_algebraic_constants hd hn T).1,
    (MixedOrdinarySuccessor.Data.normalDomain_after_algebraic_constants hd hn T).2,
    radical_after_algebraic_constants_of_equiv e I' hI T,
    radical_after_algebraic_constants_of_equiv e _ hJ T⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

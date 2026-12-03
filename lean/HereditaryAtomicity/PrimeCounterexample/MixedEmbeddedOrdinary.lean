import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedStage
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibres

/-! # A tagged ordinary successor inside the fixed common field

The twisted coefficients of the new cubic lie in the coefficient tensor, whereas the old
endpoint is an element of the preceding stage. The embedding fixes the preselected images
of both fields and realizes the two defining equations with their actual tagged polynomial.
-/

noncomputable section

open scoped TensorProduct Polynomial

namespace HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedStage

open OrdinaryPresentation Polynomial

/-- A finite transition gives a finite inclusion of its literal stage images. This
also applies to nonfaithful realizations because taking the image is a quotient. -/
theorem finite_inclusion_range {R S V : Type*} [CommRing R] [CommRing S] [CommRing V]
    (j : R →+* S) (hj : j.Finite) (f : R →+* V) (g : S →+* V) (hc : g.comp j = f)
    (hs : f.range ≤ g.range) : (Subring.inclusion hs).Finite := by
  have eq : (Subring.inclusion hs).comp f.rangeRestrict = g.rangeRestrict.comp j := by
    ext x
    exact (RingHom.congr_fun hc x).symm
  apply RingHom.Finite.of_comp_finite (f := f.rangeRestrict)
  rw [eq]
  exact (RingHom.Finite.of_surjective _ g.rangeRestrict_surjective).comp hj

variable {k l A U : Type*} [Field k] [Field l] [CommRing A] [Nontrivial A] [Field U]
  [Algebra k A] [Algebra k l] [Algebra.IsIntegral k l] [IsDomain (A ⊗[k] l)]
  [Algebra k U] [Algebra l U] [IsScalarTower k l U] [IsAlgClosed U]

omit [Algebra.IsIntegral k l] [IsDomain (A ⊗[k] l)] [IsAlgClosed U] [Nontrivial A] in
/-- Finite stages over successively larger finite constant fields stay finite as inclusions
of subrings in the common field. This is the input to the closed-point scheduler. -/
theorem finite_inclusion_after_constantChange [Module.Finite k l] {B : Type*} [CommRing B]
    (f : A →ₐ[k] U) (j : A ⊗[k] l →+* B) (hj : j.Finite) (g : B →+* U)
    (hc : g.comp j = (constantMap (l := l) f).toRingHom)
    (hs : f.toRingHom.range ≤ g.range) : (Subring.inclusion hs).Finite := by
  let i := algebraMap A (A ⊗[k] l)
  have hi : i.Finite := RingHom.finite_algebraMap.mpr inferInstance
  apply finite_inclusion_range (j.comp i) (hj.comp hi) f.toRingHom g _ hs
  rw [← RingHom.comp_assoc, hc]
  ext a
  change f a * algebraMap l U 1 = f a
  simp

/-- Full realization of the ordinary successor. Its endpoint-ratio product is the selected
old endpoint; its other equation uses both old stages' labels and the prescribed new constants. -/
theorem embed_ordinary (f : A →ₐ[k] U) (hf : Function.Injective f) (e : A) (he : e ≠ 0)
    (w : A ⊗[k] l) (F : (A ⊗[k] l)[X]) {m n : ℕ} (hm : 0 < m) (hF : F.natDegree < n)
    [IsDomain (Ring (e ⊗ₜ[k] (1 : l)) w F m n)] :
    let T := A ⊗[k] l
    let e' := e ⊗ₜ[k] (1 : l)
    let B := Ring e' w F m n
    let ψ := (constantMap (l := l) f).toRingHom
    ∃ g : B →+* U, Function.Injective g ∧ g.comp (algebraMap T B) = ψ ∧
      f.toRingHom.range ≤ g.range ∧ (algebraMap l U).range ≤ g.range ∧
      (let x := g (endpoint e' w F m n)
       let y := g (ratio e' w F m n)
       x*y = f e ∧ x^m + y^n + F.eval₂ ψ y = ψ w) := by
  let T := A ⊗[k] l
  let e' : T := e ⊗ₜ[k] (1 : l)
  let B := Ring e' w F m n
  let ψ := (constantMap (l := l) f).toRingHom
  have hψ : Function.Injective ψ := constantMap_injective (l := l) f hf
  have he' : e' ≠ 0 := fun h => he (hf (by
    have h0 := congrArg ψ h
    simpa [ψ, e'] using h0))
  let : Module.Free T B := Module.Free.of_basis (signedBasis e' w F he' hm hF)
  let : Module.Finite T B := finite e' w F hm hF
  obtain ⟨g, hg, hcomp, hsub⟩ := extend_embedding (algebraMap T B)
    (FaithfulSMul.algebraMap_injective T B) (algebraMap_isIntegral_iff.mpr inferInstance) ψ hψ
  refine ⟨g, hg, hcomp, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hsub ⟨a ⊗ₜ[k] (1 : l), (constantMap_tmul f a (1 : l)).trans (by simp)⟩
  · rintro _ ⟨c,rfl⟩
    exact hsub ⟨(1 : A) ⊗ₜ[k] c, (constantMap_tmul f 1 c).trans (by simp)⟩
  · rw [← map_mul, mul_coordinates, ← RingHom.comp_apply, hcomp]
    simp [ψ]
  · have h := congrArg g (coordinate_equation e' w F m n)
    simp only [map_add, map_pow, aeval_def, hom_eval₂] at h
    change _ + _ + F.eval₂ (g.comp (algebraMap T B)) _ = (g.comp (algebraMap T B)) w at h
    rw [hcomp] at h
    exact h

end HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedStage

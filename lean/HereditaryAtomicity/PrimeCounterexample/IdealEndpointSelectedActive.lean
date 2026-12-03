import HereditaryAtomicity.PrimeCounterexample.IdealEndpointActive
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointComponentImage
import HereditaryAtomicity.PrimeCounterexample.MixedMovingProjection
import HereditaryAtomicity.CharTwoCounterexample.EndpointFibres

/-!
# Active points on the selected arithmetic component

An arithmetic point first extends across the integral change of constants.
The two lifts on the ordinary chart then give maps on the very same selected
subring. One annihilates its residual ideal while its ratio survives, and the
other annihilates the ratio.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open Polynomial MixedCommonImage
open scoped Polynomial

variable {U : Type*} [Field U] (k l : Type*) [Field k] [Field l] [Algebra k l]
    [Algebra l U] [Algebra k U] [IsScalarTower k l U] [Algebra.IsIntegral k l]
    (A B : Subring U) [Algebra k A] [IsScalarTower k A U]

include k in
/-- The ordinary split over an old arithmetic point, on the literal selected component. -/
theorem selected_active_maps {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (J : Ideal A) (y : B) (hy : (y : U) ≠ 0)
    (hB : B = componentRing A (algebraMap l U) J (y : U)) (i : A ≤ B) (K : Ideal B)
    (hK : J.map (Subring.inclusion i) = Ideal.span {y} * K)
    (φ : A →+* Ω) (hJ : J ≤ RingHom.ker φ)
    {H : A} {W : Stage l A} {F : (Stage l A)[X]} {m n q ℓ : ℕ}
    (hm : 0 < m) (heq : m = ℓ*q) (hp : J^ℓ = Ideal.span {H}) (hH : H ≠ 0)
    (hF : F.natDegree < n)
    (hdiff : ∀ ψ : Stage l A →+* Ω, ψ.comp (oldMap l A) = φ → F.map ψ ≠ C (ψ W))
    (hgen : (eliminant (oldMap l A H) W F m n q).aeval (y : U) = 0)
    (hli : LinearIndependent (Stage l A) (fun j : Fin (m+n) => (y : U)^j.val)) :
    (∃ f : B →+* Ω, f.comp (Subring.inclusion i) = φ ∧ K ≤ RingHom.ker f ∧ f y ≠ 0) ∧
      ∃ g : B →+* Ω, g.comp (Subring.inclusion i) = φ ∧ g y = 0 := by
  let o := oldMap l A
  have ho : Function.Injective o := fun _ _ h => Subtype.ext (congrArg (fun z : Stage l A => (z : U)) h)
  obtain ⟨ψ, hψ⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral
    o ho (MixedMovingProjection.oldMap_isIntegral (k := k) (l := l) A) φ
  let J' := J.map o
  have hJ' : J' ≤ RingHom.ker ψ := by
    change J.map o ≤ RingHom.ker ψ
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hψ]
    exact hJ
  have hp' : J'^ℓ = Ideal.span {o H} := by
    rw [show J' = J.map o from rfl, ← Ideal.map_pow, hp, Ideal.map_span, Set.image_singleton]
  obtain ⟨⟨f, hf, _, hfy⟩, g, hg, hgy⟩ := active_global_maps ψ J' hJ'
    (show Function.Injective (algebraMap (Stage l A) U) from Subtype.val_injective)
    hy hm heq hp' ((map_ne_zero_iff o ho).mpr hH)
    hF (hdiff ψ hψ) hgen hli
  let D := extension J' (y : U)
  have hBD : B ≤ D.toSubring := by
    apply hB.le.trans
    rw [componentRing, Subring.closure_le]
    rintro z ((hz | ⟨c, rfl⟩) | hz)
    · exact D.algebraMap_mem (o ⟨z, hz⟩)
    · exact D.algebraMap_mem (algebraMap l (Stage l A) c)
    · rcases hz with he | ⟨a, ha, he⟩
      · rw [he]
        exact (ratio J' (y : U)).property
      · rw [← he]
        exact (dividedGenerator J' (y : U) ⟨o a, Ideal.mem_map_of_mem o ha⟩).property
  let j := Subring.inclusion hBD
  have hi : j.comp (Subring.inclusion i) =
      (algebraMap (Stage l A) (extension J' (y : U))).comp o := rfl
  have restrict (u : extension J' (y : U) →+* Ω)
      (hu : u.comp (algebraMap (Stage l A) (extension J' (y : U))) = ψ) :
      (u.comp j).comp (Subring.inclusion i) = φ := by
    rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc, hu, hψ]
  let f' := f.comp j
  have hfy' : f' y ≠ 0 := hfy
  refine ⟨⟨f', restrict f hf, ?_, hfy'⟩, g.comp j, restrict g hg, hgy⟩
  have hJK : J.map (Subring.inclusion i) ≤ RingHom.ker f' := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact (RingHom.congr_fun (restrict f hf) a).trans (hJ ha)
  intro a ha
  have h : y*a ∈ J.map (Subring.inclusion i) := by
    rw [hK]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self y) ha
  have hz : f' (y*a) = 0 := hJK h
  rw [map_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hfy'

include k in
/-- The fixed degree-five slot supplies the specialization condition simultaneously for
all old arithmetic points and all their extensions to the finite constant field. -/
theorem selected_tagged_active_maps {Ω ι : Type*} [Field Ω] [IsAlgClosed Ω] [Fintype ι]
    (J : Ideal A) (y : B) (hy : (y : U) ≠ 0)
    (hB : B = componentRing A (algebraMap l U) J (y : U)) (i : A ≤ B) (K : Ideal B)
    (hK : J.map (Subring.inclusion i) = Ideal.span {y} * K)
    (φ : A →+* Ω) (hJ : J ≤ RingHom.ker φ)
    {H : A} {W : Stage l A} {m n q ℓ : ℕ}
    (tags : ι → Stage l A) (slot : ι → ℕ) (hslot : ∀ j, slot j ≠ 5)
    (c₀ c₁ c₂ c₃ : l) (hm : 0 < m) (heq : m = ℓ*q)
    (hp : J^ℓ = Ideal.span {H}) (hH : H ≠ 0)
    (hF : (MixedOrdinary.taggedTail tags slot c₀ c₁ c₂ c₃).natDegree < n)
    (hgen : (eliminant (oldMap l A H) W (MixedOrdinary.taggedTail tags slot c₀ c₁ c₂ c₃)
      m n q).aeval (y : U) = 0)
    (hli : LinearIndependent (Stage l A) (fun j : Fin (m+n) => (y : U)^j.val)) :
    (∃ f : B →+* Ω, f.comp (Subring.inclusion i) = φ ∧ K ≤ RingHom.ker f ∧ f y ≠ 0) ∧
      ∃ g : B →+* Ω, g.comp (Subring.inclusion i) = φ ∧ g y = 0 :=
  selected_active_maps k l A B J y hy hB i K hK φ hJ hm heq hp hH hF
    (fun ψ _ => tagged_specialization_ne_constant ψ tags slot hslot c₀ c₁ c₂ c₃ W) hgen hli

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

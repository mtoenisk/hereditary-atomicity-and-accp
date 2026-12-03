import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreRank
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointIndependentImage

/-! # Base change of the ordinary extension along an invertible ideal

Extending scalars and realizing the algebra in a new ambient field produces
all the divided generators of the mapped ideal. The degree of the ratio
decides whether this realization also preserves the signed coefficient module.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open Polynomial
open scoped TensorProduct nonZeroDivisors

variable {A S E L : Type*} [CommRing A] [CommRing S] [Field E] [Field L]
  [Algebra A E] [Algebra A S] [Algebra S L] [Algebra A L] [IsScalarTower A S L]

/-- Scalar extension followed by evaluation in the new ambient field. -/
def extensionRealization (g : E →ₐ[A] L) (J : Ideal A) (y : E) :
    S ⊗[A] extension J y →ₐ[S] L :=
  AlgHom.liftEquiv A S (extension J y) L (g.comp (extension J y).val)

@[simp] theorem extensionRealization_tmul (g : E →ₐ[A] L) (J : Ideal A) (y : E)
    (a : S) (b : extension J y) :
    extensionRealization g J y (a ⊗ₜ[A] b) = a • g (b : E) := rfl

/-- Extending the ideal allows arbitrary new coefficients in the numerators
of its divided generators. The tensor realization has exactly this image. -/
theorem extensionRealization_range (g : E →ₐ[A] L) (J : Ideal A) (y : E) :
    (extensionRealization (S := S) g J y).range =
      extension (J.map (algebraMap A S)) (g y) := by
  let T := extension (J.map (algebraMap A S)) (g y)
  let t := extensionRealization (S := S) g J y
  have hold : extension J y ≤ (T.restrictScalars A).comap g := by
    apply Algebra.adjoin_le
    intro z hz
    change g z ∈ T
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨a, ha, rfl⟩
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · rw [map_div₀, g.commutes, IsScalarTower.algebraMap_apply A S L]
      exact (dividedGenerator (J.map (algebraMap A S)) (g y)
        ⟨algebraMap A S a, Ideal.mem_map_of_mem _ ha⟩).property
  have himg (x : extension J y) : g (x : E) ∈ t.range :=
    ⟨1 ⊗ₜ[A] x, by simp [t]⟩
  apply le_antisymm
  · rintro z ⟨w, rfl⟩
    change t w ∈ T
    induction w using TensorProduct.inductionOn with
    | add x z hx hz => simpa only [map_add] using T.add_mem hx hz
    | tmul a b =>
      change a • g (b : E) ∈ T
      exact T.smul_mem (hold b.property) a
  · apply Algebra.adjoin_le
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨a, ha, rfl⟩
    · exact himg (ratio J y)
    · clear hz
      change algebraMap S L a / g y ∈ t.range
      change a ∈ Ideal.span ((algebraMap A S) '' (J : Set A)) at ha
      induction ha using Submodule.span_induction with
      | mem s hs =>
        obtain ⟨b,hb,rfl⟩ := hs
        have h := himg (dividedGenerator J y ⟨b,hb⟩)
        change g (algebraMap A E b / y) ∈ t.range at h
        simpa only [map_div₀, g.commutes, ← IsScalarTower.algebraMap_apply] using h
      | zero => simpa only [map_zero, zero_div] using t.range.zero_mem
      | add a b _ _ ha hb =>
        rw [map_add, add_div]
        exact t.range.add_mem ha hb
      | smul c a _ ha =>
        rw [smul_eq_mul, map_mul, mul_div_assoc]
        exact t.range.mul_mem (t.range.algebraMap_mem c) ha

/-- The canonical coefficient-change map on the old stage. -/
def extensionCoeffMap (g : E →ₐ[A] L) (J : Ideal A) (y : E) :
    extension J y →+* extension (J.map (algebraMap A S)) (g y) :=
  let t := extensionRealization (S := S) g J y
  let h := extensionRealization_range (S := S) g J y
  ((t.codRestrict _ (fun x => h ▸ t.mem_range_self x)).toRingHom).comp
    (Algebra.TensorProduct.includeRight : extension J y →ₐ[A] S ⊗[A] extension J y).toRingHom

@[simp] theorem extensionCoeffMap_apply (g : E →ₐ[A] L) (J : Ideal A) (y : E)
    (b : extension J y) : (extensionCoeffMap (S := S) g J y b : L) = g (b : E) := by
  change (1 : S) • g (b : E) = _
  exact one_smul _ _

/-- The evolving ideal commutes with the actual coefficient-change map,
including before one knows that the tensor realization is injective. -/
theorem nextIdeal_map_coeff (g : E →ₐ[A] L) (J : Ideal A) {y : E} (hy : y ≠ 0) :
    (nextIdeal J y).map (extensionCoeffMap (S := S) g J y) =
      nextIdeal (J.map (algebraMap A S)) (g y) := by
  let J' := J.map (algebraMap A S)
  let f := extensionCoeffMap (S := S) g J y
  have hyg : g y ≠ 0 := (map_ne_zero_iff g g.injective).mpr hy
  have hratio : f (ratio J y) = ratio J' (g y) :=
    Subtype.ext (extensionCoeffMap_apply g J y (ratio J y))
  have hcomp : f.comp (algebraMap A (extension J y)) =
      (algebraMap S (extension J' (g y))).comp (algebraMap A S) := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    exact (extensionCoeffMap_apply g J y _).trans
      ((g.commutes a).trans (IsScalarTower.algebraMap_apply A S L a))
  apply (Ideal.span_singleton_mul_right_inj (show ratio J' (g y) ≠ 0 from
    fun hz => hyg (congrArg Subtype.val hz))).mp
  have h := congrArg (Ideal.map f) (ratio_mul_nextIdeal J y hy)
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, hratio, Ideal.map_map, hcomp, ← Ideal.map_map] at h
  exact h.trans (ratio_mul_nextIdeal J' _ hyg).symm

/-- Finite flat modules over a domain keep the same generic rank after
base change to any other domain, including non-flat coefficient changes. -/
theorem finrank_domain_baseChange_of_flat [IsDomain A] (S : Type*) [CommRing S] [IsDomain S]
    [Algebra A S] (M : Type*) [AddCommGroup M] [Module A M] [Module.Flat A M]
    [Module.Finite A M] : Module.finrank S (S ⊗[A] M) = Module.finrank A M := by
  let p : PrimeSpectrum S := ⟨⊥, Ideal.isPrime_bot⟩
  let P := p.comap (algebraMap A S)
  calc
    Module.finrank S (S ⊗[A] M) = Module.rankAtStalk (S ⊗[A] M) p :=
      (p.asIdeal.finrank_fiber_eq_finrank (M := S ⊗[A] M)).symm.trans
        (p.asIdeal.finrank_fiber_eq_rankAtStalk (M := S ⊗[A] M))
    _ = Module.rankAtStalk M P := Module.rankAtStalk_baseChange p
    _ = Module.finrank A M := (P.asIdeal.finrank_fiber_eq_rankAtStalk (M := M)).symm.trans
      (P.asIdeal.finrank_fiber_eq_finrank (M := M))

/-- If the generic ratio has the full degree over both coefficient rings,
the canonical tensor realization identifies the two actual ordinary charts. -/
def extensionBaseChangeEquiv [IsDomain A] [IsDomain S] (g : E →ₐ[A] L)
    (J : Ideal A) {y : E} {H W : A} {F : A[X]} {m n q ℓ : ℕ}
    (hm : 0 < m) (heq : m = ℓ*q) (hy : y ≠ 0) (hp : J^ℓ = Ideal.span {H})
    (hH : H ≠ 0) (hF : F.natDegree < n) (he : (eliminant H W F m n q).aeval y = 0)
    (hi : LinearIndependent A (fun i : Fin (m+n) => y^i.val))
    (hi' : LinearIndependent S (fun i : Fin (m+n) => (g y)^i.val)) :
    S ⊗[A] extension J y ≃ₐ[S] extension (J.map (algebraMap A S)) (g y) := by
  have hl : ℓ ≠ 0 := fun h => hm.ne' (by simp [heq, h])
  have hu : IsUnit (J : FractionalIdeal A⁰ (FractionRing A)) := by
    simpa using IdealEndpointUnion.invertible_map_of_principal_pow (RingHom.id A) J hl hH hp
  let := finite_extension J y (J.fg_of_isUnit (IsFractionRing.injective A _) hu)
    H W F hm heq hF hy hp he
  let := projective_extension J hu hm heq hF hy hp he hi
  let t := extensionRealization (S := S) g J y
  let c (i : Fin (m+n)) : S ⊗[A] extension J y := 1 ⊗ₜ[A] ((ratio J y)^i.val)
  have hc : t.toLinearMap ∘ c = fun i => (g y)^i.val := by
    funext i
    change extensionRealization (S := S) g J y ((1 : S) ⊗ₜ[A] ((ratio J y)^i.val)) = _
    rw [extensionRealization_tmul g J y (1 : S) ((ratio J y)^i.val), one_smul]
    exact (congrArg g ((extension J y).val.map_pow (ratio J y) i.val)).trans (map_pow g y i.val)
  have hdim : Module.finrank S (S ⊗[A] extension J y) = m+n :=
    (finrank_domain_baseChange_of_flat S (extension J y)).trans (extension_finrank J hm heq hF hy hp he hi)
  have hinj := injective_of_independent_image_of_finrank_le t.toLinearMap c (hc ▸ hi') hdim.le
  exact (AlgEquiv.ofInjective t hinj).trans (Subalgebra.equivOfEq _ _ (extensionRealization_range g J y))

@[simp] theorem extensionBaseChangeEquiv_tmul [IsDomain A] [IsDomain S] (g : E →ₐ[A] L)
    (J : Ideal A) {y : E} {H W : A} {F : A[X]} {m n q ℓ : ℕ}
    (hm : 0 < m) (heq : m = ℓ*q) (hy : y ≠ 0) (hp : J^ℓ = Ideal.span {H})
    (hH : H ≠ 0) (hF : F.natDegree < n) (he : (eliminant H W F m n q).aeval y = 0)
    (hi : LinearIndependent A (fun i : Fin (m+n) => y^i.val))
    (hi' : LinearIndependent S (fun i : Fin (m+n) => (g y)^i.val))
    (a : S) (b : extension J y) :
    (extensionBaseChangeEquiv g J hm heq hy hp hH hF he hi hi' (a ⊗ₜ[A] b) : L) =
      a • g (b : E) := rfl

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

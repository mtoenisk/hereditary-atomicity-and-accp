import HereditaryAtomicity.PrimeCounterexample.IdealEndpointMonogenic
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Smoothness of the marked algebra on the nonzero-ratio open -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointNormal

open IdealEndpointGluing Polynomial
open scoped Polynomial

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]

set_option maxHeartbeats 800000 in
/-- Every generator of the marked algebra becomes monogenic after inversion
of the ratio. The resulting canonical map preserves the coefficient algebra. -/
def ratio_localAlgEquiv (J : Ideal A) {y : E} (hy : y ≠ 0)
    (Q : Ideal (extension J y)) [Q.IsPrime] (hn : ratio J y ∉ Q) :
    let S := Algebra.adjoin A {ratio J y}
    Localization.AtPrime (Q.under S) ≃ₐ[A] Localization.AtPrime Q := by
  let B := extension J y
  let S := Algebra.adjoin A {ratio J y}
  let M := Q.primeCompl ⊓ S.toSubmonoid
  let D := S.saturation M inf_le_right
  have hr : ratio J y ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hsat : D = ⊤ := by
    have hel : B ≤ D.map B.val := by
      apply Algebra.adjoin_le
      intro x hx
      change x ∈ insert y ((fun a : A => algebraMap A E a / y) '' (J : Set A)) at hx
      rcases Set.mem_insert_iff.mp hx with h | ⟨a,ha,h⟩
      · subst x
        exact ⟨ratio J y,Subalgebra.le_saturation hr,rfl⟩
      · subst x
        let z : B := ⟨algebraMap A E a / y,Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨a,ha,rfl⟩)⟩
        refine ⟨z,?_,rfl⟩
        have he : ratio J y*z = algebraMap A B a := by
          apply Subtype.ext
          change y * (algebraMap A E a / y) = algebraMap A E a
          field_simp
        refine Subalgebra.mem_saturation_iff.mpr ⟨ratio J y,⟨hn,hr⟩,?_⟩
        change ratio J y*z ∈ S
        rw [he]
        exact S.algebraMap_mem a
    apply top_unique
    intro z _
    obtain ⟨v,hv,he⟩ := hel z.property
    exact (show v=z from Subtype.ext he) ▸ hv
  apply AlgEquiv.ofBijective (Localization.localAlgHom (Q.under S) Q S.val rfl)
  exact Localization.localRingHom_bijective_of_saturated_inf_eq_top B hsat (Q.under S)

variable {k : Type*} [Field k] [Algebra k A] [Algebra k E] [IsScalarTower k A E]

/-- Transfer smoothness of a prime on the monogenic eliminant to the
corresponding prime on the actual marked extension. -/
theorem smoothAt_ratio_open (J : Ideal A) {y : E} (hy : y ≠ 0)
    (Q : Ideal (extension J y)) [Q.IsPrime] (hn : ratio J y ∉ Q) {G : A[X]}
    (e : AdjoinRoot G ≃ₐ[A] Algebra.adjoin A {ratio J y})
    (hs : Algebra.IsSmoothAt k ((Q.under (Algebra.adjoin A {ratio J y})).comap e.toRingHom)) :
    Algebra.IsSmoothAt k Q := by
  let S := Algebra.adjoin A {ratio J y}
  let T := Q.under S
  let P := T.comap e.toRingHom
  let first := Localization.localAlgEquiv P T e rfl
  let second := ratio_localAlgEquiv J hy Q hn
  exact Algebra.FormallySmooth.of_equiv ((first.trans second).restrictScalars k)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointNormal

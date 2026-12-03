import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNormalFibre

/-! # The invertible-ratio open of the ordinary marked chart

After localization away from the ratio every generator a/y belongs to
the old monogenic ratio chart. Thus the codimension-one normality test
on this open only sees the usual one-equation presentation.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointNormal

open AffinePerfection IdealEndpointGluing Polynomial
open scoped Polynomial

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]

set_option maxHeartbeats 800000 in
/-- The marked chart localized at a prime where y is nonzero and its
monogenic subalgebra localized at the contracted prime have the same local ring. -/
theorem ratio_localRingEquiv (J : Ideal A) {y : E} (hy : y ≠ 0)
    (Q : Ideal (extension J y)) [Q.IsPrime] (hn : ratio J y ∉ Q) :
    let S := Algebra.adjoin A {ratio J y}
    Nonempty (Localization.AtPrime (Q.under S) ≃+* Localization.AtPrime Q) := by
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
  exact ⟨RingEquiv.ofBijective _ (Localization.localRingHom_bijective_of_saturated_inf_eq_top B
    hsat (Q.under S))⟩

/-- Normality of each monogenic localization on the nonzero-ratio locus
together with the reduced protected fibres gives global normality of
the true marked stage. -/
theorem normal_of_monogenic_open {S : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    [UniqueFactorizationMonoid S] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (J : Ideal A) {y : E} (hy : y ≠ 0)
    [Module.Finite A (extension J y)] [FaithfulSMul A (extension J y)]
    [Algebra S (extension J y)] [Algebra.IsIntegral S (extension J y)] [Module.Flat S (extension J y)]
    {H W : A} {F : A[X]} {m n q : ℕ} (hm : 0<m) (he : aeval y (eliminant H W F m n q) = 0)
    (hred : ∀ P : HeightOnePoint A, H ∈ P.val.asIdeal →
      (P.val.asIdeal.map (algebraMap A (extension J y))).IsRadical)
    (hopen : ∀ Q : PrimeSpectrum (extension J y), Q.asIdeal.height = 1 → ratio J y ∉ Q.asIdeal →
      IsIntegrallyClosed (Localization.AtPrime (Q.asIdeal.under (Algebra.adjoin A {ratio J y})))) :
    IsIntegrallyClosed (extension J y) := by
  apply normal_of_protected_and_nonzero_ratio (S := S) J hm he hred
  intro Q hQ hn
  obtain ⟨e⟩ := ratio_localRingEquiv J hy Q.asIdeal hn
  let := hopen Q hQ hn
  exact IsIntegrallyClosed.of_equiv (R := Localization.AtPrime (Q.asIdeal.under (Algebra.adjoin A {ratio J y}))) e

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointNormal

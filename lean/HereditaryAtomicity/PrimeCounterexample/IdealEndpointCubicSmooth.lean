import HereditaryAtomicity.PrimeCounterexample.IdealEndpointCubicNormal
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRatioSmooth

/-! # Smoothness of the actual marked ordinary extension on its ratio open -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointCubicOpen

open Polynomial MixedIncidence MixedOrdinary IdealEndpointNormal IdealEndpointGluing
open scoped Polynomial

/-- The cubic principal open preserves the inductive smoothness condition
in codimension one on the complement of the zero-ratio locus. -/
theorem exists_smooth_extension_open {A k E ι : Type*} [CommRing A] [IsDomain A] [Field k]
    [Field E] [Algebra k A] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
    [Algebra.FinitePresentation k A] [Fintype ι] (hinf : ¬ Module.Finite k A)
    (hold : ∀ p : PrimeSpectrum A, p.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k p.asIdeal)
    (J : Ideal A) (H W : A) (m n q : ℕ) (hm : 0 < m)
    (h : ι → A) (hgen : Algebra.adjoin k (Set.range h) = ⊤)
    (slot : ι → ℕ) (hs : Function.Injective slot) (hpos : ∀ j, 0 < slot j) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      let F := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
      ∀ (y : E), y ≠ 0 → F.natDegree < n → aeval y (eliminant H W F m n q) = 0 →
        LinearIndependent A (fun i : Fin (m+n) => y^i.val) →
        ∀ Q : PrimeSpectrum (extension J y), Q.asIdeal.height ≤ 1 → ratio J y ∉ Q.asIdeal →
          Algebra.IsSmoothAt k Q.asIdeal := by
  obtain ⟨a,ha,ho⟩ := exists_cubic_open hinf hold (H^q) W m n hm h hgen slot hs hpos
  refine ⟨a,ha,?_⟩
  intro c hc
  let F := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
  let G := eliminant H W F m n q
  dsimp only
  intro y hy hF he hi Q hQ hn
  let C := Algebra.adjoin A {ratio J y}
  obtain ⟨e,heroot⟩ := eliminant_monogenic_equiv J hF he hi
  let T := Q.asIdeal.under C
  let P := T.comap e.toRingHom
  obtain ⟨hheight,hn',_⟩ := monogenic_local_data J hy Q hn e heroot
  let : IsDomain (AdjoinRoot G) := e.toRingEquiv.isDomain_iff.mpr inferInstance
  have hmono : G.Monic := monic_eliminant H W F hF
  apply smoothAt_ratio_open (k := k) J hy Q.asIdeal hn e
  exact (properties_atPrime_of_open G hmono (ho c hc) ⟨P,inferInstance⟩
    (hheight.le.trans hQ) hn').1

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointCubicOpen

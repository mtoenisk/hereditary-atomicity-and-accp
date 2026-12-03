import HereditaryAtomicity.PrimeCounterexample.MixedCommonLineSwaps
import HereditaryAtomicity.PrimeCounterexample.MixedCommonLineMap

/-! # Isolated transpositions for all tagged components on one vertical line

The same algebraically independent slope coefficients are used for every
component. Only the place at which the inertia permutation is found depends
on the label.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical

open Polynomial MixedSpecialization MixedTangentLineMap OrdinaryPresentation
open scoped Polynomial Classical

variable {k L I J : Type*} [Field k] [Field L] [Algebra k L]

variable [Fintype J]

/-- Exponent of the graph denominator. -/
def denominatorDegree (e : k) (m : ℕ) : ℕ := if e = 0 then 0 else m

private theorem tagged_linear (e w : k) (h : J → k) (slot : J → ℕ) (m n : ℕ) :
    let G := taggedGraph e w h slot m n
    G = C (X^(denominatorDegree e m))*X + C (G.eval 0) := by
  by_cases he : e = 0 <;> simp [taggedGraph,graph,denominatorDegree,he]

theorem universalTagged_verticalMap (e w : k) (h : J → k) (slot : J → ℕ)
    (m n : ℕ) (b : Fin 3 → L) :
    (universalTagged e w h slot m n).map (verticalMap b) =
      pencil ((taggedGraph e w h slot m n).eval 0) (denominatorDegree e m) b := by
  let G := taggedGraph e w h slot m n
  let U := G.eval 0
  let r := denominatorDegree e m
  let ψ : k →+* L[X] := C.comp (algebraMap k L)
  have hlin : G = C ((X:k[X])^r)*X + C U := tagged_linear ..
  have h₁ := verticalMap_succ (k := k) b (0:Fin 3)
  have h₂ := verticalMap_succ (k := k) b (1:Fin 3)
  have h₃ := verticalMap_succ (k := k) b (2:Fin 3)
  change verticalMap (k := k) b (MvPolynomial.X 1) = _ at h₁
  change verticalMap (k := k) b (MvPolynomial.X 2) = _ at h₂
  change verticalMap (k := k) b (MvPolynomial.X 3) = _ at h₃
  rw [universalTagged_map,verticalMap_comp_C,verticalMap_zero,h₁,h₂,h₃]
  change (G.map (mapRingHom ψ)).eval _ = pencil U r b
  rw [hlin]
  simp [pencil,commonFibre,MixedOrdinary.cubic,ψ,Polynomial.map_map]
  ring

private theorem primitive_tagged (e w : k) (h : J → k) (slot : J → ℕ) {m n : ℕ} (hm : 0 < m)
    (hr : 0 < denominatorDegree e m) : ((taggedGraph e w h slot m n).eval 0).eval 0 ≠ 0 := by
  have he : e ≠ 0 := fun he => by simp [denominatorDegree,he] at hr
  simp [taggedGraph,graph,he,ratioEliminant,hm.ne']

private theorem tagged_distinct {e w : I → k} (h : I → J → k) (hinj : Function.Injective h)
    (slot : J → ℕ) (hslot : Function.Injective slot) {m n : ℕ} (hm : 0 < m) (hn : 6 < n)
    (hs : ∀ j, 6 < slot j ∧ slot j < n) :
    let U i := (taggedGraph (e i) (w i) (h i) slot m n).eval 0
    let r i := denominatorDegree (e i) m
    Pairwise fun i j => U i * X^(r j) - U j * X^(r i) ≠ 0 := by
  intro U r i j hij hzero
  have he := sub_eq_zero.mp hzero
  by_cases hr : r i = r j
  · rw [hr] at he
    have hU := mul_right_cancel₀ (pow_ne_zero (r j) X_ne_zero) he
    apply not_associated_taggedGraphs (e i) (w i) (e j) (w j) (h i) (h j) (hinj.ne hij) slot hslot hm hn hs
    have hpol : taggedGraph (e i) (w i) (h i) slot m n = taggedGraph (e j) (w j) (h j) slot m n := calc
      taggedGraph (e i) (w i) (h i) slot m n = C (X ^ (r i)) * X + C (U i) := tagged_linear ..
      _ = C (X ^ (r j)) * X + C (U j) := by rw [hr,hU]
      _ = taggedGraph (e j) (w j) (h j) slot m n := (tagged_linear ..).symm
    rw [hpol]
  · have hx := congrArg (eval 0) he
    have hi := primitive_tagged (e i) (w i) (h i) slot (n := n) hm
    have hj := primitive_tagged (e j) (w j) (h j) slot (n := n) hm
    change 0 < r i → (U i).eval 0 ≠ 0 at hi
    change 0 < r j → (U j).eval 0 ≠ 0 at hj
    by_cases ei : e i = 0 <;> by_cases ej : e j = 0
    · exact hr (by simp [r,denominatorDegree,ei,ej])
    · exact hj (by simpa [r,denominatorDegree,ej] using hm)
        (by simpa [r,denominatorDegree,ei,ej,hm.ne'] using hx.symm)
    · exact hi (by simpa [r,denominatorDegree,ei] using hm)
        (by simpa [r,denominatorDegree,ei,ej,hm.ne'] using hx)
    · exact hr (by simp [r,denominatorDegree,ei,ej])

/-- On one fixed vertical line every tag has an isolated transposition in
the actual joint Galois action. The three independent slopes can lie in
any algebraically closed extension of the geometric coefficient field. -/
theorem tagged_common_line_swaps [Infinite k] [IsAlgClosed k] [IsAlgClosed L] [Fintype I]
    {F M : Type*} [Field F] [Algebra L[X] F] [IsFractionRing L[X] F] [Field M]
    [Algebra F M] [Algebra L[X] M] [IsScalarTower L[X] F M]
    (b : Fin 3 → L) (hb : AlgebraicIndependent k b) (e w : I → k) (h : I → J → k)
    (htags : Function.Injective h) (slot : J → ℕ) (hslot : Function.Injective slot)
    {m n : ℕ} (hm : 0 < m) (hn : 6 < n) (hs : ∀ j, 6 < slot j ∧ slot j < n) :
    let ψ := (algebraMap L[X] F).comp (verticalMap (k := k) b)
    let P i := (universalTagged (e i) (w i) (h i) slot m n).map ψ
    (∏ i, P i).Separable ∧ ∀ [IsSplittingField F M (∏ i, P i)] (i₀ : I),
      ∃ σ : M ≃ₐ[F] M, (MulAction.toPermHom (M ≃ₐ[F] M) ((P i₀).rootSet M) σ).IsSwap ∧
        ∀ j ≠ i₀, MulAction.toPermHom (M ≃ₐ[F] M) ((P j).rootSet M) σ = 1 := by
  intro ψ P
  let U i := (taggedGraph (e i) (w i) (h i) slot m n).eval 0
  let r i := denominatorDegree (e i) m
  have hi : Function.Injective ψ := (IsFractionRing.injective L[X] F).comp (verticalMap_injective hb)
  have hsep := universalJoint_separable ψ hi e w h htags slot hslot hm hn hs
  refine ⟨hsep, ?_⟩
  intro hsplit i₀
  have hpencil (i : I) : (universalTagged (e i) (w i) (h i) slot m n).map (verticalMap b) =
      pencil (U i) (r i) b := universalTagged_verticalMap _ _ _ _ _ _ _
  have hform (i : I) : P i = (pencil (U i) (r i) b).map (algebraMap L[X] F) :=
    (Polynomial.map_map _ _ _).symm.trans (congrArg (Polynomial.map (algebraMap L[X] F)) (hpencil i))
  let : IsSplittingField F M (∏ i, (pencil (U i) (r i) b).map (algebraMap L[X] F)) := by
    simpa only [←hform] using hsplit
  have hmon (i : I) : (pencil (U i) (r i) b).Monic := by
    rw [← hpencil i]
    exact (universalTagged_monicOfDegree _ _ _ slot hn (fun j => (hs j).2)).monic.map _
  let Q i := (pencil (U i) (r i) b).map (algebraMap L[X] F)
  have heq : P = Q := funext hform
  rw [heq]
  exact isolated_swaps (F := F) (M := M) b hb U r
    (fun i => primitive_tagged _ _ _ _ hm) (tagged_distinct h htags slot hslot hm hn hs)
    hmon (by simpa only [←hform] using hsep) i₀

end HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical

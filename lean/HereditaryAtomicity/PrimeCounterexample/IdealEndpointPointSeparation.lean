import HereditaryAtomicity.PrimeCounterexample.MixedFullPoints
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees

/-! # Geometric point comparison for a marked ideal

The ordinary equation supplies the marked constant term H^q in the ratio
polynomial. The power in the endpoint recurrence affects neither the support
of a vanishing block nor the number of collisions.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointPoints

open Polynomial TwoEndpointProjection MixedSeparation MixedPoints Filter
open scoped Polynomial Classical

variable {D Ω : Type*} [CommRing D] [Field Ω]

/-- A nonzero ratio specializes to the appropriate old or endpoint branch.
The same identity holds at every embedding of the field of constants. -/
theorem aeval_marked_sheet {L : Type*} [Field L] [Algebra L Ω] (H W : L) (F : L[X])
    (h y : Ω) {ℓ q m n : ℕ} (hq : 0 < q) (hm : m = ℓ*q) (hy : y ≠ 0)
    (hH : h*y^ℓ = algebraMap L Ω H)
    (he : h^q + y^n + aeval y F = algebraMap L Ω W) :
    aeval y (IdealEndpointFibreDegrees.protectedPolynomial H H W F m n q) = 0 := by
  by_cases hz : H=0
  · have hh : h=0 :=
      (mul_eq_zero.mp (hH.trans (hz ▸ map_zero _))).resolve_right (pow_ne_zero _ hy)
    simp only [hh,zero_pow hq.ne',zero_add] at he
    simp only [IdealEndpointFibreDegrees.protectedPolynomial,ite_eq_left hz,
      OrdinaryPresentation.endpointZeroPolynomial,map_add,map_sub,map_pow,aeval_X,aeval_C]
    linear_combination he
  · simp only [IdealEndpointFibreDegrees.protectedPolynomial,ite_eq_right hz,IdealEndpointGluing.eliminant,
      map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C]
    change y^(m+n)+y^m*(aeval y F-algebraMap L Ω W)+(algebraMap L Ω H)^q=0
    rw [← hH,mul_pow,← pow_mul,← hm,pow_add]
    linear_combination y^m * he

private theorem marked_point_equation {k : Type*} [Field k] [Algebra k D] {A : Subring D}
    (f : D →+* Ω) (K : Subfield Ω) (φ : A →ₐ[ℤ] K) (hev : ∀ a : A, (φ a : Ω) = f a)
    (hf : ∀ c : k, f (algebraMap k D c) ∈ K)
    (slots : Finset ℕ) (a : ℕ → A) (G : k[X]) (H w : A) (H' y : D) (ℓ q m n : ℕ)
    (hm : m = ℓ*q) (hH : H'*y^ℓ = H) (hr : H'^q+y^n+
      (oldTagged slots (fun j => (a j : D)) (G.map (algebraMap k D))).eval y = w) :
    f y ^ (m+n) + aeval (f y) (ratioTail m slots (φ ∘ a)
      (G.map (constantsMap f K hf) - C (φ w)) (φ H ^ q)) = 0 := by
  let B := G.map (constantsMap f K hf)
  have hemap : (algebraMap K Ω).comp (constantsMap f K hf) = f.comp (algebraMap k D) := rfl
  have hcoef (j : ℕ) : algebraMap K Ω (φ (a j)) = f (a j) := hev _
  have hmap : (oldTagged slots (φ ∘ a) B).map (algebraMap K Ω) =
      (oldTagged slots (fun j => (a j : D)) (G.map (algebraMap k D))).map f := by
    simp [oldTagged, B, Polynomial.map_sum, Polynomial.map_map, hemap, hcoef]
  have h₁ : f H' * f y ^ ℓ = algebraMap K Ω (φ H) := by
    rw [← map_pow,← map_mul,hH]
    exact (hev H).symm
  have h₂ : f H' ^ q + f y ^ n + (oldTagged slots (φ ∘ a) B).aeval (f y) = algebraMap K Ω (φ w) := by
    rw [aeval_def, eval₂_eq_eval_map, hmap, eval_map_apply, ← map_pow, ← map_pow, ← map_add, ← map_add, hr]
    exact (hev w).symm
  have htag : oldTagged slots (φ ∘ a) B - C (φ w) = taggedPart slots (φ ∘ a) (B - C (φ w)) := by
    unfold oldTagged taggedPart
    abel
  change f y ^ (m+n) + aeval (f y) (X^m*taggedPart slots (φ ∘ a) (B-C (φ w)) + C (φ H ^ q)) = 0
  rw [← htag]
  simp only [map_add,map_mul,map_pow,map_sub,aeval_C,aeval_X]
  rw [← h₁,mul_pow,← pow_mul,← hm,pow_add]
  linear_combination (f y)^m * h₂

/-- The two tagged comparison polynomials come directly from the same
selected marked cubic, even for different embeddings of its coefficients. -/
def protectedPair {k : Type*} [Field k] [Algebra k D] (A : Subring D) (f g : D →+* Ω)
    (K : Subfield Ω) (φ ψ : A →ₐ[ℤ] K) (hf : ∀ a : A, (φ a : Ω) = f a)
    (hg : ∀ a : A, (ψ a : Ω) = g a) (cf : ∀ c : k, f (algebraMap k D c) ∈ K)
    (cg : ∀ c : k, g (algebraMap k D c) ∈ K) (i ℓ q m n h : ℕ) (slots : Finset ℕ)
    (a : ℕ → A) (hgen : Algebra.adjoin ℤ (a '' (slots : Set ℕ)) = ⊤)
    (hh : 6 ≤ h) (hslots : ∀ j ∈ slots, 6 < j ∧ j ≤ h)
    (G : k[X]) (hd : G.natDegree ≤ 3) (H w : A) (H' y : D)
    (hm : m = ℓ*q) (hH : H'*y^ℓ = H) (hr : H'^q+y^n+
      (oldTagged slots (fun j => (a j : D)) (G.map (algebraMap k D))).eval y = w)
    (hdeg : f y ≠ 0 → i*(m+h) < (minpoly K (f y)).natDegree) : ProtectedPair (k := k) A f g i y where
  K := K
  φ := φ
  ψ := ψ
  eval₁ := hf
  eval₂ := hg
  constants₁ := cf
  constants₂ := cg
  slots := slots
  generators := a
  generate := hgen
  m := m
  M := m+n
  H := h
  markerBound := hh
  slotBound := hslots
  low₁ := G.map (constantsMap f K cf) - C (φ w)
  low₂ := G.map (constantsMap g K cg) - C (ψ w)
  lowDegree₁ := by rw [natDegree_sub_C]; exact natDegree_map_le.trans hd
  lowDegree₂ := by rw [natDegree_sub_C]; exact natDegree_map_le.trans hd
  c₁ := φ H ^ q
  c₂ := ψ H ^ q
  degree := hdeg
  equation₁ := marked_point_equation f K φ hf cf slots a G H w H' y ℓ q m n hm hH hr
  equation₂ := marked_point_equation g K ψ hg cg slots a G H w H' y ℓ q m n hm hH hr

/-- Every sufficiently late nonzero block identifies two geometric points
on the old marked stage. The powered recurrence supplies the nonzero block
from the same collision bound as for the ordinary transverse equation. -/
theorem separating_marked_blocks {k : Type*} [Field k] [Algebra k D]
    (A : ℕ → Subring D) (hmono : Monotone A) (hcover : ∀ x : D, ∃ i, x ∈ A i)
    (H y : ℕ → D) {ℓ : ℕ} (hℓ : 0 < ℓ) (hH : ∀ i, H i = H (i+1) * y i ^ ℓ)
    (hprior : ∀ j i, j < i → y j ∈ A i) {s bound : ℕ} (b : ℕ → BoundedRatioBlock k bound)
    (hdis : Pairwise fun i j => Disjoint (b i).support (b j).support) (f g : D →+* Ω)
    (hcoll : ∀ I : Finset ℕ, (I.filter (fun i => f (y i) = 0 ∧ f (H (i+1)) = 0)).card ≤ s)
    (hprotect : ∀ᶠ i in atTop, Nonempty (ProtectedPair (k := k) (A i) f g i (y i)))
    (hagree : ∀ j, f ((b j).value y) = g ((b j).value y)) : f = g := by
  classical
  let Y (i : ℕ) := y i ^ ℓ
  let T := one_endpoint_recurrence H Y hH
  by_contra hfg
  have hlate := ((eventually_ne_restrictions A hmono hcover hfg).and hprotect).and (eventually_ge_atTop bound)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlate
  let last (j : ℕ) := (b j).support.max' (b j).nonempty
  have hlast (j : ℕ) : last j ∈ (b j).support := Finset.max'_mem ..
  have hinj : Function.Injective last := by
    intro a b h
    by_contra hne
    exact Finset.disjoint_left.mp (hdis hne) (hlast a) (h ▸ hlast b)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hinj.nat_tendsto_atTop.eventually (eventually_ge_atTop N))
  let sel (j : Fin (s+2)) := J+j.val
  have hs : Function.Injective sel := fun a b h => Fin.ext (Nat.add_left_cancel h)
  obtain ⟨j,hj⟩ := T.exists_nonzero_block f (fun j => b (sel j)) (fun _ _ h => hdis (hs.ne h)) (by
    intro I
    simpa [Y, hℓ.ne'] using hcoll I)
  have hnon : f ((b (sel j)).value y) ≠ 0 := by
    let c := b (sel j)
    change f (c.value Y) ≠ 0 at hj
    change f (c.value y) ≠ 0
    simp only [BoundedRatioBlock.value, CharTwoCounterexample.ratioBlock,map_mul,map_prod,map_pow,
      mul_ne_zero_iff,Finset.prod_ne_zero_iff,Y] at hj ⊢
    refine ⟨hj.1,fun a ha h => hj.2 a ha ?_⟩
    rw [pow_right_comm,h,zero_pow hℓ.ne']
  have hJN := hJ (sel j) (Nat.le_add_right ..)
  obtain ⟨⟨hne,⟨P⟩⟩,hbound⟩ := hN (last (sel j)) hJN
  exact hne (P.agree_of_block y (b (sel j)) (fun i hi => hprior i _ hi) hbound hnon (hagree _))

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointPoints

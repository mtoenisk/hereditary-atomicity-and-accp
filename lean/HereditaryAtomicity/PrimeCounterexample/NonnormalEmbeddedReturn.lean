import HereditaryAtomicity.PrimeCounterexample.InterleavedCurveReturn

/-! # Residue comparison on the literal image of each physical affine model -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn

open Filter Polynomial CharTwoCounterexample StageUnion
open scoped Polynomial WithZero

variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "κ" => AlgebraicClosure (ZMod p)

/-- Restrict the values of a protected comparison from the common algebraic
closure to the actual tower union containing the ordinary coordinates. -/
def Round.codRestrict {A Ω : Type*} [CommRing A] [IsDomain A] [Algebra k A] [CommRing Ω]
    {ι : Type*} [Fintype ι] {points : ι ↪ Ideal A} {K : Subfield κ} [Fintype K] {i : ℕ}
    {seed e : A} {x y : Ω} {map : A →+* Ω} (q : Round p map seed e x y points K i)
    (D : Subring Ω) (mem : ∀ a : A,map a ∈ D) (hx : x∈D) (hy : y∈D) :
    Round p (map.codRestrict D mem) seed e (⟨x,hx⟩:D) (⟨y,hy⟩:D) points K i := {
  q with
  relation := by
    apply Subtype.ext
    change x^q.choice.m+y^q.choice.n+D.subtype (q.lower.eval₂ (map.codRestrict D mem) (⟨y,hy⟩ : D))=0
    rw [hom_eval₂]
    exact q.relation
  product := Subtype.ext q.product }

variable {D : Type*} [CommRing D] [Algebra (ZMod p) D]
    {B : ℕ → Type*} [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)] [∀ i, Algebra (ZMod p) (B i)]
    {ι : ℕ → Type*} [∀ i, Fintype (ι i)] {points : (i : ℕ) → ι i ↪ Ideal (B i)}
    {K : ℕ → Subfield (AlgebraicClosure (ZMod p))} [∀ i, Fintype (K i)] (j : ∀ i, B i →+* D)
    (z old : ∀ i, B i) (e y : ℕ → D)
    (data : ∀ i, Round p (j i) (z i) (old i) (e (i+1)) (y i) (points i) (K i) i)

include data in
/-- The domain of the two point maps may be the original finite field
model, while its image in the union is taken with the canonical embedding. -/
theorem separate_on_embedded_rounds (seed : D) (hz : ∀ i,j i (z i)=seed)
    (exhaust : ∀ x : D,∀ᶠ i in atTop,x ∈ (j i).range)
    (prior : ∀ a b : ℕ, a < b → y a ∈ (j b).range) (before : ∀ i,j i (old i)=e i)
    {R : ℕ} (b : ℕ → BoundedRatioBlock k R) (ordered : BoundedRatioBlock.Ordered b)
    (f g : D →+* κ) (agree : ∀ n, f ((b n).value y)=g ((b n).value y)) : f=g := by
  have protect (f : D →+* κ) : ∀ᶠ i in atTop,∃ a, RingHom.ker (f.comp (j i))=points i a := by
    filter_upwards [eventually_ge_atTop ((minpoly k (f seed)).natDegree)] with i hi
    let u := f.comp (j i)
    let J := RingHom.ker u
    let := u.toAlgebra
    let : IsScalarTower k (B i) κ := .of_algebraMap_eq' (Subsingleton.elim _ _)
    let := Algebra.IsIntegral.tower_top (S := B i) (T := κ) k
    have hm : J.IsMaximal := Algebra.ker_algebraMap_isMaximal_of_isIntegral (B i) κ
    apply (data i).covers J hm
    let v : ((B i) ⧸ J) →ₐ[k] κ :=
      ⟨pointResidueHom u rfl,fun r => DFunLike.congr_fun (Subsingleton.elim ((pointResidueHom u rfl).comp (algebraMap k _)) (algebraMap k κ)) r⟩
    rw [← minpoly.algHom_eq v (pointResidueHom_injective u rfl)]
    change (minpoly k (f (j i (z i)))).natDegree ≤ i
    rwa [hz]
  apply disjoint_blocks_separate_of_late_comparison p y K _ _ b (fun _ _ h => ordered.disjoint h) f g agree
  · intro f g diff
    obtain ⟨x,hx⟩ : ∃ x, f x≠g x := by
      by_contra! h
      exact diff (RingHom.ext h)
    filter_upwards [exhaust x,protect f,protect g] with i hx' hf hg
    obtain ⟨a,ha⟩ := hf
    obtain ⟨c,hc⟩ := hg
    obtain ⟨t,ht⟩ := hx'
    refine ⟨?_,(data i).compare f g ha hc (fun h => hx (ht ▸ DFunLike.congr_fun h t))⟩
    intro l hl
    obtain ⟨s,hs⟩ := prior l i hl
    exact ⟨hs ▸ (data i).coordinates a _ ha s,hs ▸ (data i).coordinates c _ hc s⟩
  · exact fun h => (subsingleton_ratio_zeros e y h
      (fun i => ((data i).product.trans (before i)).symm) (fun i => (data i).endpoint_ne_zero h)).finite

end HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn

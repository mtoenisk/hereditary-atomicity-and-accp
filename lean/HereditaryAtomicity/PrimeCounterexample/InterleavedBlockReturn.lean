import HereditaryAtomicity.PrimeCounterexample.CurvePointSeparation
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryChoice
import HereditaryAtomicity.PrimeCounterexample.CurveAffineProjection

/-! # Frobenius return on interleaved ordinary and singular curve stages -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn

open Filter Polynomial CharTwoCounterexample
open scoped Polynomial WithZero

variable {p : ℕ} [Fact p.Prime]

/-- Finite residue tests on the raw order immediately before an ordinary
move. The actual lower polynomial may differ from the Hsu choice away
from its protected fibres. -/
structure Round (p : ℕ) [Fact p.Prime] {B D : Type*} [CommRing B] [IsDomain B] [Algebra (ZMod p) B] [CommRing D]
    {ι : Type*} [Fintype ι] (j : B →+* D) (seed old : B) (x y : D)
    (points : ι ↪ Ideal B) (k : Subfield (AlgebraicClosure (ZMod p))) [Fintype k] (i : ℕ) where
  v : Valuation (FractionRing B) ℤᵐ⁰
  round : ℕ
  width : ℕ
  width_ge : i ≤ width
  choice : CurveSchedule.CurveEquation p old v points (boundedPowerTwists k (AlgebraicClosure (ZMod p)) width) round
  lower : B[X]
  constant : lower.coeff 0 = 1
  residue : ∀ a, lower.map (Ideal.Quotient.mk (points a)) =
    choice.lower.map (Ideal.Quotient.mk (points a))
  relation : x^choice.m + y^choice.n + lower.eval₂ j y = 0
  product : x*y = j old
  covers : ∀ J : Ideal B, J.IsMaximal →
    (minpoly (ZMod p) (Ideal.Quotient.mk J seed)).natDegree ≤ i → ∃ a, J = points a
  coordinates : ∀ a (f : B →+* (AlgebraicClosure (ZMod p))), RingHom.ker f = points a → ∀ b, f b ∈ k

namespace Round
variable {B D : Type*} [CommRing B] [IsDomain B] [Algebra (ZMod p) B] [CommRing D]
    {ι : Type*} [Fintype ι] {j : B →+* D} {seed old : B} {x y : D}
    {points : ι ↪ Ideal B} {k : Subfield (AlgebraicClosure (ZMod p))} [Fintype k] {i : ℕ}
    (T : Round p j seed old x y points k i)

include T in
private theorem mapped_relation (f : D →+* (AlgebraicClosure (ZMod p))) :
    f x ^ T.choice.m + f y ^ T.choice.n + (T.lower.map (f.comp j)).eval (f y) = 0 := by
  simpa only [map_add,map_pow,map_zero,hom_eval₂,eval_map] using congrArg f T.relation

include T in
theorem endpoint_ne_zero (f : D →+* (AlgebraicClosure (ZMod p))) (hy : f y = 0) : f x ≠ 0 := by
  apply ordinary_endpoint_ne_zero_at_ratio_zero T.choice.m_pos
    (lt_of_le_of_lt (Nat.zero_le _) T.choice.degree_lt) (T.lower.map (f.comp j)) _ (T.mapped_relation f) hy
  rw [coeff_map,T.constant,map_one]
  exact one_ne_zero

include T in
theorem compare (f g : D →+* (AlgebraicClosure (ZMod p))) {a b : ι}
    (hf : RingHom.ker (f.comp j) = points a) (hg : RingHom.ker (g.comp j) = points b)
    (diff : f.comp j ≠ g.comp j) (fy : f y ≠ 0) (gy : g y ≠ 0) :
    g y / f y ∉ Units.val '' (boundedPowerTwists k (AlgebraicClosure (ZMod p)) i : Set (AlgebraicClosure (ZMod p))ˣ) := by
  have root (h : D →+* (AlgebraicClosure (ZMod p))) (c : ι) (hc : RingHom.ker (h.comp j) = points c) (hy : h y ≠ 0) :=
    ordinary_nonzero_ratio_isRoot old T.lower T.choice.m_pos (h.comp j) (h x) (h y)
      ((h.map_mul x y).symm.trans (congrArg h T.product)) (T.mapped_relation h) hy (points c) hc
  have left := root f a hf fy
  have right := root g b hg gy
  rw [T.residue a] at left
  rw [T.residue b] at right
  intro h
  apply T.choice.separates a b _ _ hf hg diff _ _ left right
  obtain ⟨z,hz,hval⟩ := h
  obtain ⟨d,hd,hdi,c,hc⟩ := mem_boundedPowerTwists.mp hz
  exact ⟨z,mem_boundedPowerTwists.mpr ⟨d,hd,hdi.trans T.width_ge,c,hc⟩,hval⟩

include T in
/-- Compose an actual finite successor with its inclusion into the
directed union while retaining the same protected fibre tests. -/
def map {E : Type*} [CommRing E] (f : D →+* E) :
    Round p (f.comp j) seed old (f x) (f y) points k i where
  v := T.v
  round := T.round
  width := T.width
  width_ge := T.width_ge
  choice := T.choice
  lower := T.lower
  constant := T.constant
  residue := T.residue
  relation := by
    simpa only [map_add,map_pow,map_zero,hom_eval₂] using congrArg f T.relation
  product := (f.map_mul x y).symm.trans (congrArg f T.product)
  covers := T.covers
  coordinates := T.coordinates

end Round

end HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn

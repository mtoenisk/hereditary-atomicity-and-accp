import HereditaryAtomicity.PrimeCounterexample.DivisorFloor
import HereditaryAtomicity.PrimeCounterexample.SplitReturn
import Factorization.Hereditary
import Factorization.Hierarchy

/-!
# Hereditary atomicity from a single balanced split

The splitting data and the sizes of its children are properties of the ambient
domain. Only the return of the two children depends on the non-ACCP subring.
The Frobenius power in a split is allowed to differ from both return powers.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Factorization

variable {D : Type*} [CommRing D]

/-- A presentation of one ambient element as a Frobenius power of a
balanced product. -/
structure PoweredSplit (p : ℕ) (u : D) where
  left : D
  right : D
  power : ℕ
  m : ℕ
  n : ℕ
  left_exponent : ¬ p ∣ m
  sum_exponents : p ∣ m + n
  relation : left ^ m + right ^ n = 1
  product_eq : (left * right) ^ (p ^ power) = u

variable {p : ℕ} [Fact p.Prime] [CharP D p] [IsDomain D] [Algebra (ZMod p) D]
variable {L : NonnegativeAdditiveLength D} {u : D}

/-- If the two powered children have a divisor floor, separate returns of
the children give a factorization of the original element inside the subring. -/
theorem PoweredSplit.hasAtomicFactorization (split : PoweredSplit p u)
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (hleft : HasDivisorFloor L (split.left ^ (p ^ split.power)))
    (hright : HasDivisorFloor L (split.right ^ (p ^ split.power)))
    (hu : u ≠ 0) (S : Subring D) (huS : u ∈ S)
    (hretL : ∃ i : ℕ, split.left ^ (p ^ i) ∈ S)
    (hretR : ∃ j : ℕ, split.right ^ (p ^ j) ∈ S) :
    HasAtomicFactorization (⟨u, huS⟩ : S) := by
  have hprod : split.left ^ (p ^ split.power) * split.right ^ (p ^ split.power) = u :=
    (mul_pow _ _ _).symm.trans split.product_eq
  have hne := mul_ne_zero_iff.mp (hprod.trans_ne hu)
  obtain ⟨hl, hr⟩ := powered_children_mem S split.left_exponent split.sum_exponents
    split.relation split.power (split.product_eq.symm ▸ huS) hretL hretR
  have hfacL := (hleft.hasBoundedFactorizations hne.1 hconst S hl).hasAtomicFactorization
  have hfacR := (hright.hasBoundedFactorizations hne.2 hconst S hr).hasAtomicFactorization
  exact (Subtype.ext hprod :
    (⟨_, hl⟩ : S) * ⟨_, hr⟩ = ⟨u, huS⟩) ▸ hfacL.mul hfacR

/-- The one-split criterion. For a fixed ambient element one can choose
the split before choosing the subring, and only its two children need to
return there. A floor for the original element bypasses the split. -/
theorem isHereditarilyAtomic_of_oneSplit
    (L : NonnegativeAdditiveLength D)
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (hcases : ∀ u : D, ¬ IsIntegral (ZMod p) u →
      HasDivisorFloor L u ∨ ∃ split : PoweredSplit p u,
        HasDivisorFloor L (split.left ^ (p ^ split.power)) ∧
        HasDivisorFloor L (split.right ^ (p ^ split.power)) ∧
        ∀ S : Subring D, u ∈ S → ¬ WfDvdMonoid S →
          (∃ i : ℕ, split.left ^ (p ^ i) ∈ S) ∧
            ∃ j : ℕ, split.right ^ (p ^ j) ∈ S) :
    IsHereditarilyAtomic D := by
  intro S
  by_cases haccp : WfDvdMonoid S
  · exact isAtomicDomain_of_wfDvdMonoid haccp
  intro x hx
  have hxD : (x : D) ≠ 0 := fun he => hx (Subtype.ext he)
  by_cases halg : IsIntegral (ZMod p) (x : D)
  · exact hasAtomicFactorization_of_isUnit (subring_isUnit_of_integral S x hx halg)
  rcases hcases x halg with hfloor | ⟨split, hl, hr, hreturn⟩
  · exact (hfloor.hasBoundedFactorizations hxD hconst S x.property).hasAtomicFactorization
  · obtain ⟨hretL, hretR⟩ := hreturn S x.property haccp
    exact split.hasAtomicFactorization hconst hl hr hxD S x.property hretL hretR

/-- The geometric versions provide elementwise return on a strict-chain
subring. The exponent can depend on the element. -/
theorem isHereditarilyAtomic_of_elementwise_return
    (L : NonnegativeAdditiveLength D)
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (hcases : ∀ u : D, ¬ IsIntegral (ZMod p) u →
      HasDivisorFloor L u ∨ ∃ split : PoweredSplit p u,
        HasDivisorFloor L (split.left ^ (p ^ split.power)) ∧
          HasDivisorFloor L (split.right ^ (p ^ split.power)))
    (hreturn : ∀ S : Subring D, ¬ WfDvdMonoid S → ∀ v : D, ∃ h : ℕ, v ^ (p ^ h) ∈ S) :
    IsHereditarilyAtomic D := by
  apply isHereditarilyAtomic_of_oneSplit L hconst
  intro u hu
  rcases hcases u hu with h | ⟨split, hl, hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨split, hl, hr, fun S _ hS =>
      ⟨hreturn S hS split.left, hreturn S hS split.right⟩⟩

end HereditaryAtomicity.PrimeCounterexample

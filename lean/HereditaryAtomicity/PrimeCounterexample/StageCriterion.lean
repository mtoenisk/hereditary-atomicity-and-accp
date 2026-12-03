import HereditaryAtomicity.PrimeCounterexample.Criterion
import HereditaryAtomicity.PrimeCounterexample.RootDepth

/-!
# Primitive stage inputs suffice for the one-split criterion

The pole order and normality of the particular stage containing an element
produce its primitive root there. There is no need to assign roots beforehand
or to bound the depth of roots uniformly in the union.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open scoped WithZero

variable {D : Type*} [CommRing D] [IsDomain D]
variable {p : ℕ} [Fact p.Prime] [CharP D p] [Algebra (ZMod p) D]

/-- Assemble hereditary atomicity from stages, survival of powers, one
balanced split of each primitive input failing survival, and elementwise
Frobenius return in the ambient ring. -/
theorem isHereditarilyAtomic_of_stage_splits {ι : Type*}
    (L : NonnegativeAdditiveLength D)
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (A : ι → Subring D) [∀ i, IsIntegrallyClosed (A i)]
    (pole : (i : ι) → Valuation (FractionRing (A i)) ℤᵐ⁰)
    (hstage : ∀ u : D, ¬ IsIntegral (ZMod p) u → ∃ i, ∃ x : A i,
      (x : D) = u ∧ 0 < WithZero.log (pole i (algebraMap (A i) _ x)))
    (survives : D → Prop)
    (hfloor : ∀ w : D, survives w → ∀ a : ℕ, HasDivisorFloor L (w ^ (p ^ a)))
    (hsplit : ∀ i (w : A i),
      (∀ z : FractionRing (A i), z ^ p ≠ algebraMap (A i) _ w) → ¬ survives w →
      ∃ (b c : D) (m n : ℕ), b * c = w ∧ ¬ p ∣ m ∧ p ∣ m + n ∧
        b ^ m + c ^ n = 1 ∧ survives b ∧ survives c)
    (hreturn : ∀ S : Subring D, ¬ WfDvdMonoid S → ∀ v : D, ∃ h : ℕ, v ^ (p ^ h) ∈ S) :
    Factorization.IsHereditarilyAtomic D := by
  apply isHereditarilyAtomic_of_elementwise_return L hconst _ hreturn
  intro u hu
  obtain ⟨i, x, hx, hpole⟩ := hstage u hu
  obtain ⟨a, w, hw, hprimitive, _⟩ :=
    exists_affine_maximal_power_root p (Fact.out : p.Prime).one_lt (A i) _ (pole i) x hpole
  have hroot : (w : D) ^ (p ^ a) = u := (congrArg Subtype.val hw).trans hx
  by_cases hsurv : survives w
  · exact Or.inl (hroot ▸ hfloor w hsurv a)
  · obtain ⟨b, c, m, n, hbc, hm, hmn, hrel, hb, hc⟩ := hsplit i w hprimitive hsurv
    let split : PoweredSplit p u :=
      ⟨b, c, a, m, n, hm, hmn, hrel, hbc ▸ hroot⟩
    exact Or.inr ⟨split, hfloor b hb a, hfloor c hc a⟩

end HereditaryAtomicity.PrimeCounterexample

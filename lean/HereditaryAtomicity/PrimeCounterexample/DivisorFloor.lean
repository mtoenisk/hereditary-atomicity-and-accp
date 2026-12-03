import HereditaryAtomicity.AdditiveLengthCriteria
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Divisor floors in prime characteristic

A lower bound on the sizes of the small positive divisors of one element
bounds every decomposition into nonunits in every subring containing it.
The floor is allowed to depend on the dividend.
-/

namespace HereditaryAtomicity.PrimeCounterexample

variable {D : Type*} [CommRing D] [IsDomain D]

/-- All ambient divisors with size strictly between zero and one have size
at least a common positive real number. This holds vacuously when there
are no such divisors. -/
def HasDivisorFloor (L : NonnegativeAdditiveLength D) (w : D) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ d : D, d ∣ w → 0 < L.degree d → L.degree d < 1 → δ ≤ L.degree d

variable {p : ℕ} [Fact p.Prime] [CharP D p] [Algebra (ZMod p) D]

/-- A nonzero element of an actual unital subring which is algebraic over
the prime field in the ambient domain is a unit in the subring. -/
theorem subring_isUnit_of_integral (S : Subring D) (x : S) (hx : x ≠ 0)
    (hc : IsIntegral (ZMod p) (x : D)) : IsUnit x := by
  let : CharP S p := S.subtype.charP Subtype.val_injective p
  let := ZMod.algebra S p
  let inclusion : S →ₐ[ZMod p] D :=
    { S.subtype with
      commutes' := fun a => RingHom.congr_fun
        (Subsingleton.elim (S.subtype.comp (algebraMap (ZMod p) S)) (algebraMap (ZMod p) D)) a }
  exact ((isIntegral_algHom_iff inclusion Subtype.val_injective).mp hc).isUnit hx

/-- A positive lower bound on the positive pole sizes of ambient divisors
of one element yields a *single* length bound across all its containing
subrings. Zero-size nonzero elements are algebraic constants. -/
theorem uniform_subring_length_bound (L : NonnegativeAdditiveLength D)
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    {f : D} (hf : f ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hfloor : ∀ x : D, x ∣ f → 0 < L.degree x → δ ≤ L.degree x) :
    ∃ N : ℕ, ∀ (S : Subring D) (hmem : f ∈ S) (s : Multiset S),
      (∀ a ∈ s, ¬ IsUnit a) → Associated s.prod (⟨f, hmem⟩ : S) → s.card ≤ N := by
  obtain ⟨N, hN⟩ := exists_nat_ge (L.degree f / δ)
  refine ⟨N, ?_⟩
  intro S hmem s hn hassoc
  have hne : (⟨f, hmem⟩ : S) ≠ 0 := fun h => hf (congrArg Subtype.val h)
  have hbound := Factorization.factorization_card_mul_le_realDegree
    (fun x : S => L.degree (x : D)) (fun x hx => L.map_unit _ (hx.map S.subtype))
    (fun x y hx hy => L.map_mul _ _ (Subtype.coe_ne_coe.mpr hx) (Subtype.coe_ne_coe.mpr hy))
    hne δ (fun x hx _ => L.nonneg _ (Subtype.coe_ne_coe.mpr hx)) (by
      intro x hx hdvd hnu
      apply hfloor x (map_dvd S.subtype hdvd)
      apply lt_of_le_of_ne (L.nonneg _ (Subtype.coe_ne_coe.mpr hx))
      intro hz
      exact hnu (subring_isUnit_of_integral S x hx (hconst _ (Subtype.coe_ne_coe.mpr hx) hz.symm)))
    s hn hassoc
  have := ((le_div_iff₀ hδ).mpr hbound).trans hN
  exact_mod_cast this

/-- The ambient floor gives bounded factorizations in the specified subring.
Only the dividend is required to belong to it. -/
theorem HasDivisorFloor.hasBoundedFactorizations {L : NonnegativeAdditiveLength D}
    {w : D} (hw : HasDivisorFloor L w) (hw0 : w ≠ 0)
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (S : Subring D) (hmem : w ∈ S) :
    Factorization.HasBoundedFactorizations (⟨w, hmem⟩ : S) := by
  obtain ⟨δ, hδ, hsmall⟩ := hw
  obtain ⟨N, hN⟩ := uniform_subring_length_bound L hconst hw0
    (lt_min hδ zero_lt_one) (fun x hdiv hpos => by
      by_cases h : L.degree x < 1
      · exact (min_le_left δ 1).trans (hsmall x hdiv hpos h)
      · exact (min_le_right δ 1).trans (le_of_not_gt h))
  exact ⟨N, hN S hmem⟩

end HereditaryAtomicity.PrimeCounterexample

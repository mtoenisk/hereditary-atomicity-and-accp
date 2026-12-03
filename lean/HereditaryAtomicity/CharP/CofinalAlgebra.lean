import HereditaryAtomicity.CharP.FrobeniusBasis
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Inductions

/-!
# The source algebra in COFINAL

This is the algebraic stage construction for cofinal component escape.  The coefficient ring is
literally the intersection of the source domain with the Frobenius image in its
fraction field.  No countability condition is imposed on the directed family.
-/

namespace HereditaryAtomicity.CharP.Cofinal

noncomputable section

variable (R : Type*) [CommRing R] [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]

local instance : CharP (FractionRing R) p := IsFractionRing.charP_of_isFractionRing R p

/-- The actual source coefficients whose fraction-field images are `p`th powers. -/
def coefficientRing : Subring R :=
  (pthPowers (FractionRing R) p).toSubring.comap (algebraMap R (FractionRing R))

@[simp] theorem mem_coefficientRing (x : R) :
    x ∈ coefficientRing R p ↔ algebraMap R (FractionRing R) x ∈
      pthPowers (FractionRing R) p := Iff.rfl

 theorem pow_mem_coefficientRing (x : R) : x ^ p ∈ coefficientRing R p := by
  change algebraMap R (FractionRing R) (x ^ p) ∈ pthPowers (FractionRing R) p
  rw [map_pow]
  exact pow_mem_pthPowers _ _ _

/-- Division closure is relative to the source: the proposed quotient is in `R`. -/
theorem coefficient_of_mul_mem {d x : R} (hd : d ≠ 0)
    (hdC : d ∈ coefficientRing R p) (hprod : d * x ∈ coefficientRing R p) :
    x ∈ coefficientRing R p := by
  change algebraMap R (FractionRing R) x ∈ pthPowers (FractionRing R) p
  have hdK : algebraMap R (FractionRing R) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hd
  have h := (pthPowers (FractionRing R) p).div_mem hprod hdC
  simpa only [map_mul, mul_div_cancel_left₀ _ hdK] using h

/-- One polynomial stage, regarded as a subalgebra of the original source. -/
def stage (t : R) : Subalgebra (coefficientRing R p) R :=
  Algebra.adjoin (coefficientRing R p) {t}

 theorem coefficient_mem_stage (t : R) {c : R} (hc : c ∈ coefficientRing R p) :
    c ∈ stage R p t :=
  (stage R p t).algebraMap_mem ⟨c, hc⟩

 theorem generator_mem_stage (t : R) : t ∈ stage R p t :=
  Algebra.subset_adjoin (Set.mem_singleton t)

 theorem stage_le_of_generator_mem {t u : R} (ht : t ∈ stage R p u) :
    stage R p t ≤ stage R p u := by
  apply Algebra.adjoin_le
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact ht

 theorem stage_polynomial {t a : R} (ha : a ∈ stage R p t) :
    ∃ f : Polynomial (coefficientRing R p), Polynomial.aeval t f = a := by
  exact Algebra.adjoin_mem_exists_aeval (coefficientRing R p) t ha

/-- A source stage element is its constant coefficient plus `t` times another
stage element.  No degree bound or basis assumption is needed. -/
theorem stage_constant_split {t a : R} (ha : a ∈ stage R p t) :
    ∃ c : coefficientRing R p, ∃ r : R, r ∈ stage R p t ∧ a = (c : R) + t * r := by
  obtain ⟨f, rfl⟩ := stage_polynomial R p ha
  refine ⟨f.coeff 0, Polynomial.aeval t f.divX,
    Polynomial.aeval_mem_adjoin_singleton _ _, ?_⟩
  have h := congrArg (Polynomial.aeval t) (Polynomial.X_mul_divX_add f)
  change Polynomial.aeval t f = algebraMap (coefficientRing R p) R (f.coeff 0) +
    t * Polynomial.aeval t f.divX
  simpa only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_comm] using h.symm

/-- The literal stage generator for the cofinal construction. -/
def generator (π y₀ y : R) : R := π * y₀ ^ p * y ^ p

 theorem stage_le_of_dvd (π y₀ : R) {u v : R} (hvu : v ∣ u) :
    stage R p (generator R p π y₀ u) ≤ stage R p (generator R p π y₀ v) := by
  obtain ⟨r, rfl⟩ := hvu
  apply stage_le_of_generator_mem
  have h := (stage R p (generator R p π y₀ v)).mul_mem
    (coefficient_mem_stage R p _ (pow_mem_coefficientRing R p r))
    (generator_mem_stage R p _)
  convert h using 1
  simp only [generator, mul_pow]
  ring

/-- Division by a source `p`th power returns to a refined polynomial stage.
The equation on generators is exactly the geometric refinement relation. -/
theorem stage_division {t u F e a w : R} (hF : F ≠ 0)
    (ht : t = F ^ p * (e ^ p * u)) (ha : a ∈ stage R p t)
    (haw : a = F ^ p * w) : w ∈ stage R p u := by
  have he : e ^ p ∈ stage R p u :=
    coefficient_mem_stage R p u (pow_mem_coefficientRing R p e)
  have hFmem : F ^ p ∈ stage R p u :=
    coefficient_mem_stage R p u (pow_mem_coefficientRing R p F)
  have htu : stage R p t ≤ stage R p u := stage_le_of_generator_mem R p (by
    rw [ht]
    exact (stage R p u).mul_mem hFmem ((stage R p u).mul_mem he (generator_mem_stage R p u)))
  obtain ⟨c, r, hr, hsplit⟩ := stage_constant_split R p ha
  have hv : e ^ p * u * r ∈ stage R p u :=
    (stage R p u).mul_mem ((stage R p u).mul_mem he (generator_mem_stage R p u)) (htu hr)
  have hconst : F ^ p * (w - e ^ p * u * r) = (c : R) := by
    rw [ht, haw] at hsplit
    linear_combination hsplit
  have hc : w - e ^ p * u * r ∈ coefficientRing R p :=
    coefficient_of_mul_mem R p (pow_ne_zero _ hF) (pow_mem_coefficientRing R p F)
      (hconst ▸ c.property)
  have h := (stage R p u).add_mem (coefficient_mem_stage R p u hc) hv
  simpa only [sub_add_cancel] using h

end
end HereditaryAtomicity.CharP.Cofinal

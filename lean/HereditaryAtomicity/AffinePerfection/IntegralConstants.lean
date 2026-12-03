import HereditaryAtomicity.ValuationAlgebra.IntegralClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Constants detected by integrality over complementary rings

The finite Noether normalization used for an affine localization puts its
units in a finite extension of a rational function field. An element integral
both over the polynomial ring and over the degree valuation ring has a minimal
polynomial with constant coefficients.
-/

namespace HereditaryAtomicity.AffinePerfection

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private theorem minpoly_coeff_mem_model (R : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Algebra R K] [IsFractionRing R K] [Algebra R E]
    [IsScalarTower R K E] {x : E} (hR : IsIntegral R x) (n : ℕ) :
    (minpoly K x).coeff n ∈ (algebraMap R K).range := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hR, Polynomial.coeff_map]
  exact RingHom.mem_range_self _ _

/-- An integral element over two integrally closed models of the same field
is integral over any coefficient ring containing the intersection of the models. -/
theorem isIntegral_of_integral_models
    (C R S : Type*) [CommRing C] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [Algebra C K] [Algebra R K] [Algebra S K] [IsFractionRing R K] [IsFractionRing S K]
    [Algebra C E] [Algebra R E] [Algebra S E]
    [IsScalarTower C K E] [IsScalarTower R K E] [IsScalarTower S K E]
    (hC : (algebraMap R K).range ⊓ (algebraMap S K).range ≤ (algebraMap C K).range)
    (hCK : Function.Injective (algebraMap C K)) {x : E}
    (hR : IsIntegral R x) (hS : IsIntegral S x) : IsIntegral C x := by
  have hcoeff (n : ℕ) : (minpoly K x).coeff n ∈ (algebraMap C K).range :=
    hC ⟨minpoly_coeff_mem_model R hR n, minpoly_coeff_mem_model S hS n⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).mp
    ((Polynomial.lifts_iff_coeff_lifts (minpoly K x)).mpr hcoeff)
  refine ⟨q, Polynomial.monic_of_injective hCK (hq.symm ▸ minpoly.monic hR.tower_top), ?_⟩
  change Polynomial.aeval x q = 0
  rw [← Polynomial.aeval_map_algebraMap K x q, hq, minpoly.aeval]

/-- If the ordinary polynomial model and a valuation ring meet only in
constants, their integrality tests detect algebraic elements in any finite
field extension, including inseparable extensions. -/
theorem isAlgebraic_of_integral_of_mem_prolongations
    (k R : Type*) [Field k] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra k K] [Algebra R K] [IsFractionRing R K] [Algebra k E] [Algebra R E]
    [IsScalarTower k K E] [IsScalarTower R K E] [FiniteDimensional K E]
    (V : ValuationSubring K)
    (hconst : (algebraMap R K).range ⊓ V.toSubring ≤ (algebraMap k K).range)
    {x : E} (hR : IsIntegral R x)
    (hW : ∀ W : ValuationSubring E, W.comap (algebraMap K E) = V → x ∈ W) :
    IsAlgebraic k x := by
  let : Algebra V E := ((algebraMap K E).comp V.subtype).toAlgebra
  let : IsScalarTower V K E := IsScalarTower.of_algebraMap_eq' rfl
  have hV := (ValuationAlgebra.isIntegral_iff_mem_all_extensions V x).mpr hW
  apply IsIntegral.isAlgebraic
  apply isIntegral_of_integral_models k R V _ (algebraMap k K).injective hR hV
  intro y hy
  exact hconst ⟨hy.1, by obtain ⟨v, rfl⟩ := hy.2; exact v.property⟩

end HereditaryAtomicity.AffinePerfection

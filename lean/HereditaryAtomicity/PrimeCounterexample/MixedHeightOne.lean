import HereditaryAtomicity.AffinePerfection.AffineOrderDetection
import HereditaryAtomicity.PrimeCounterexample.OrdinaryNormExcess
import Mathlib.RingTheory.DedekindDomain.Instances

/-!
# Localizing finite normal stages at affine prime divisors

A divisor on the base determines a DVR and a finite Dedekind algebra
obtained by localizing the whole stage at the same denominators. Its primes
over the closed point contract to genuine height-one primes in the original
stage. Integral norms commute with these two localizations.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedHeightOne

open AffinePerfection IsDedekindDomain
open CharTwoCounterexample.SmallDivisorDescent
open scoped nonZeroDivisors WithZero

noncomputable section

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
variable (q : HeightOnePoint A)

abbrev Base := Localization.AtPrime q.1.asIdeal

instance : IsDiscreteValuationRing (Base q) := heightOneLocalization_isDiscreteValuationRing q

/-- The finite point of the base DVR. -/
def closedPoint : HeightOneSpectrum (Base q) :=
  ⟨IsLocalRing.maximalIdeal _, inferInstance,
    IsLocalRing.isField_iff_maximalIdeal_eq.not.mp (IsDiscreteValuationRing.not_isField _)⟩

variable (B : Type*) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]

abbrev Stage := Localization (Algebra.algebraMapSubmonoid B q.1.asIdeal.primeCompl)

omit [IsNoetherianRing A] [IsIntegrallyClosed A] [IsIntegrallyClosed B] [Module.Finite A B] in
private theorem denominators_regular :
    Algebra.algebraMapSubmonoid B q.1.asIdeal.primeCompl ≤ B⁰ :=
  map_le_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective A B)
    q.1.asIdeal.primeCompl_le_nonZeroDivisors

instance : IsDomain (Stage q B) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (denominators_regular q B)

instance : FaithfulSMul (Base q) (Stage q B) :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr
    (localizationAlgebra_injective (M := q.1.asIdeal.primeCompl) (S := B) (Base q) (Stage q B)
      (FaithfulSMul.algebraMap_injective A B))

instance : Module.Finite (Base q) (Stage q B) :=
  .of_isLocalization A B q.1.asIdeal.primeCompl

instance : IsDedekindDomain (Stage q B) :=
  { isIntegrallyClosed_of_isLocalization (Stage q B) _ (denominators_regular q B),
    Ring.DimensionLEOne.of_isIntegral (Base q) (Stage q B),
    (IsNoetherianRing.of_finite (Base q) (Stage q B)) with : IsDedekindDomain (Stage q B) }

abbrev Fibre := (closedPoint q).asIdeal.primesOver (Stage q B)

/-- A prime in the semilocal fibre is a height-one prime even before localization. -/
theorem height_under_fibre (Q : Fibre q B) : (Q.val.under B).height = 1 := by
  have := Q.property.1
  have hQ := (above (closedPoint q) Q).ne_bot
  rw [IsLocalization.height_under (Algebra.algebraMapSubmonoid B q.1.asIdeal.primeCompl)]
  apply le_antisymm
  · have h := Q.val.height_le_ringKrullDim_of_isPrime.trans
      ((Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 (Stage q B))))
    exact_mod_cast h
  · exact Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hQ)

attribute [local instance] FractionRing.liftAlgebra

/-- The divisor of the global norm at a finite hypersurface is the
arithmetic residue-degree-weighted divisor of the localized element. -/
theorem globalNorm_order_eq_fibreOrder
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    (z : B) (hz : z ≠ 0) :
    ord (closedPoint q) (algebraMap A (Base q) (Algebra.intNorm A B z)) =
      fibreOrder (closedPoint q) (algebraMap B (Stage q B) z) := by
  have : FiniteDimensional (FractionRing A) (FractionRing B) := .of_isLocalization A B A⁰
  rw [Algebra.intNorm_eq_of_isLocalization (M := q.1.asIdeal.primeCompl) (Bₘ := Stage q B)]
  exact OrdinaryNormExcess.ord_intNorm_eq_fibreOrder _ _
    ((map_ne_zero_iff _ (IsLocalization.injective _ (denominators_regular q B))).mpr hz)

end
end HereditaryAtomicity.PrimeCounterexample.MixedHeightOne

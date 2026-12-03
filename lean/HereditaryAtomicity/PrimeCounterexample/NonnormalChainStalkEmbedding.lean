import HereditaryAtomicity.PrimeCounterexample.NonnormalChainStalkGeometry
import HereditaryAtomicity.PrimeCounterexample.CommonDivisorPartialNormalization

/-! # Marked raw stalks after embedding the physical normalization -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial

/-- Normality of the physical raw stalk in its own fraction field makes
every integral function of that field regular at the corresponding point
of the embedded order. Its denominator is transported by the field map. -/
theorem mem_marked_mapped_stalk {R K Ω : Type*} [CommRing R] [Field K] [Field Ω]
    [Algebra R K] [Algebra R Ω] (j : K →ₐ[R] Ω) (O : Subalgebra R K) [IsFractionRing O K]
    (z : R) (good : ∀ M : MaximalSpectrum O, algebraMap R O z ∈ M.asIdeal →
      IsIntegrallyClosed (LocalSubring.ofPrime O.toSubring M.asIdeal).toSubring)
    (M : MaximalSpectrum (O.map j)) (hz : algebraMap R (O.map j) z ∈ M.asIdeal)
    (x : K) (hint : IsIntegral R (j x)) : j x ∈ (LocalSubring.ofPrime (O.map j).toSubring M.asIdeal).toSubring := by
  let e := O.equivMapOfInjective j j.injective
  let q := M.asIdeal.comap e.toRingHom
  let P : MaximalSpectrum O := ⟨q,(Ideal.isMaximal_comap_iff_of_bijective e.toRingHom e.bijective).mpr M.isMaximal⟩
  have hP : algebraMap R O z ∈ P.asIdeal := by
    change e (algebraMap R O z) ∈ M.asIdeal
    rwa [e.commutes]
  let T := (LocalSubring.ofPrime O.toSubring P.asIdeal).toSubring
  let : IsFractionRing O.toSubring K := (inferInstance : IsFractionRing O K)
  let : IsFractionRing T K := isFractionRing_of_subring_le O.toSubring T (LocalSubring.le_ofPrime ..)
  let : Algebra R T := ((algebraMap O.toSubring T).comp (algebraMap R O)).toAlgebra
  let : IsScalarTower R T K := .of_algebraMap_eq fun _ => rfl
  have ht : IsIntegral T x := ((isIntegral_algHom_iff j j.injective).mp hint).tower_top
  obtain ⟨y,he⟩ := (isIntegrallyClosed_iff K).mp (good P hP) ht
  obtain ⟨s,hs,hsx⟩ := (mem_stalk_iff O.toSubring P.asIdeal).mp (show x∈T from he ▸ y.property)
  exact (mem_stalk_iff (O.map j).toSubring M.asIdeal).mpr ⟨e s,hs,⟨(s:K)*x,hsx,map_mul j _ _⟩⟩

/-- The geometric input `ChainStalkRound.raw_regular` follows from marked
integral closedness for the original order in any identified stage field. -/
theorem normalized_le_marked_mapped_stalk {k K Ω : Type*} [Field k] [Field K] [Field Ω]
    [Algebra k[X] K] [Algebra k[X] Ω] [Algebra k Ω] [IsScalarTower k k[X] Ω]
    (F : IntermediateField k Ω) (j : K →ₐ[k[X]] Ω) (field : ∀ x ∈ F, ∃ a : K, j a=x)
    (O : Subalgebra k[X] K) [IsFractionRing O K]
    (good : ∀ M : MaximalSpectrum O, algebraMap k[X] O X ∈ M.asIdeal →
      IsIntegrallyClosed (LocalSubring.ofPrime O.toSubring M.asIdeal).toSubring)
    (M : MaximalSpectrum (O.map j)) (hz : algebraMap k[X] (O.map j) X ∈ M.asIdeal) :
    (normalizedInField F).toSubring ≤ (LocalSubring.ofPrime (O.map j).toSubring M.asIdeal).toSubring := by
  intro x hx
  obtain ⟨a,ha⟩ := field x hx.1
  subst x
  exact mem_marked_mapped_stalk j O X good M hz a hx.2

local instance polynomialFieldTower {k Ω : Type*} [Field k] [Field Ω] [Algebra k[X] Ω]
    [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω]
    (K : IntermediateField (RatFunc k) Ω) : IsScalarTower k[X] K Ω :=
  IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) K,
      ← IsScalarTower.algebraMap_apply (RatFunc k) K Ω,
      ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) Ω]

/-- Specialization to the actual intermediate field of a finite physical
stage. Its old-order fraction and marked-normality certificates suffice. -/
theorem normalized_le_marked_order {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [Algebra k[X] Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k k[X] Ω]
    [IsScalarTower k (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω]
    (K : IntermediateField (RatFunc k) Ω) (O : Subalgebra k[X] K) [IsFractionRing O K]
    (good : ∀ M : MaximalSpectrum O, algebraMap k[X] O X ∈ M.asIdeal →
      IsIntegrallyClosed (LocalSubring.ofPrime O.toSubring M.asIdeal).toSubring) :
    let A := O.map (IsScalarTower.toAlgHom k[X] K Ω)
    ∀ M : MaximalSpectrum A, algebraMap k[X] A X ∈ M.asIdeal →
      (normalizedInField (K.restrictScalars k)).toSubring ≤ (LocalSubring.ofPrime A.toSubring M.asIdeal).toSubring := by
  exact normalized_le_marked_mapped_stalk (K.restrictScalars k) (IsScalarTower.toAlgHom k[X] K Ω)
    (fun x hx => ⟨(⟨x,hx⟩ : K),rfl⟩) O good

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

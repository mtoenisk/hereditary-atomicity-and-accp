import HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootBaseChange
import HereditaryAtomicity.PrimeCounterexample.MixedJointSymmetric
import Mathlib.RingTheory.Localization.AsSubring

/-! # Integrality of a simultaneous frame chart on a principal open -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootAlgebra

open Polynomial
open scoped Polynomial

set_option maxHeartbeats 45000 in
set_option synthInstance.maxHeartbeats 3000 in
/-- A full joint action on the original fraction field controls the frame chart after localizing
the coefficients. The polynomial family need only be separable on the chosen open. -/
theorem chart_isDomain_away_of_joint_action {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι]
    (P : ι → R[X]) (g : R) (hg : g ≠ 0) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (hm : ∀ i, (P i).Monic)
    (hs : ∀ i, ((P i).map (algebraMap R (Localization.Away g))).Separable)
    (hfull : Function.Surjective (MixedJointSymmetric.jointAction fun i => (P i).map (algebraMap R K))) :
    IsDomain (Chart fun i => (P i).map (algebraMap R (Localization.Away g))) := by
  let S := Localization.Away g
  let φ := Localization.mapToFractionRing K (Submonoid.powers g) S
    (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  let : Algebra S K := φ.toRingHom.toAlgebra
  have : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq (R := R) (S := S) (A := K) fun a => (φ.commutes a).symm
  have : IsFractionRing S K := IsFractionRing.isFractionRing_of_isLocalization
    (Submonoid.powers g) S K (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  let Q (i : ι) := (P i).map (algebraMap R S)
  have hQ : mappedFamily K Q = fun i => (P i).map (algebraMap R K) := by
    funext i
    change ((P i).map (algebraMap R S)).map (algebraMap S K) = (P i).map (algebraMap R K)
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  let acts (F : ι → K[X]) := Function.Surjective (MixedJointSymmetric.jointAction F)
  exact chart_isDomain_of_full_generic_action Q K (fun i => (hm i).map _) hs
    ((congrArg acts hQ).mpr hfull)

end HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootAlgebra

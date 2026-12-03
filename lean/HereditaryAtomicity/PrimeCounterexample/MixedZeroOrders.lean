import HereditaryAtomicity.PrimeCounterexample.MixedAffineFormula
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorPoint
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSheetLocalization

/-! # Codimension-one zeros under mixed finite covers

For a nonzero function on a Noetherian domain its codimension-one zeros form a
finite set, even when its set of closed zeros is infinite. Above a marked prime
the reduced semilocal fibre identifies the two normalized orders exactly.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedZeroOrders

open AffinePerfection MixedHeightOne MixedAffineDivisors MixedAffineFormula
open CharTwoCounterexample.SmallDivisorDescent

noncomputable section

variable {A B : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]

/-- A geometric prime divisor of the zero locus, represented by its generic point. -/
abbrev Zeros {C : Type*} [CommRing C] (f : C) := {P : HeightOnePoint C // f ∈ P.val.asIdeal}

theorem finite_zeros {f : A} (hf : f ≠ 0) : Finite (Zeros f) := by
  let a : nonZeroDivisors A := ⟨f, mem_nonZeroDivisors_of_ne_zero hf⟩
  exact Set.Finite.subset (finite_support_heightOneOrd a) (fun P hP h0 =>
    (heightOneOrd_eq_one_iff P a).mp h0 hP)

variable [IsIntegrallyClosed A]

/-- An effective bound taken from the finite support at the marking stage. -/
theorem exists_order_bound {f : A} (hf : f ≠ 0) :
    ∃ R : ℕ, ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal → affineOrder A P f ≤ (R : ℤ) := by
  classical
  let := finite_zeros hf
  let := Fintype.ofFinite (Zeros f)
  let R := Finset.univ.sup (fun P : Zeros f => (affineOrder A P.val f).toNat)
  refine ⟨R, fun P hP => ?_⟩
  have h := Finset.le_sup (s := Finset.univ) (f := fun q : Zeros f => (affineOrder A q.val f).toNat)
    (Finset.mem_univ (⟨P,hP⟩ : Zeros f))
  change (affineOrder A P f).toNat ≤ R at h
  omega

variable [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]

/-- The zero of a pullback contracts to a zero of the original function. -/
def contract {f : A} {g : B} (hg : g = algebraMap A B f) (Q : Zeros g) : Zeros f :=
  ⟨IdealEndpointDivisorPoint.contraction A Q.val, hg ▸ Q.property⟩

omit [IsNoetherianRing B] in
/-- All codimension-one zeros of an old function lift to the new stage. -/
theorem contract_surjective {f : A} {g : B} (hg : g = algebraMap A B f) :
    Function.Surjective (contract hg) := by
  intro P
  let Q : Fibre P.val B := Classical.choice inferInstance
  have he := originalPoint_under P.val Q
  have hm : g ∈ (originalPoint P.val Q).val.asIdeal := by
    rw [hg]
    change f ∈ (originalPoint P.val Q).val.asIdeal.under A
    exact he ▸ P.property
  refine ⟨⟨originalPoint P.val Q, hm⟩, Subtype.ext (Subtype.ext (PrimeSpectrum.ext he))⟩

/-- The pullback of a function has the same normalized order on each sheet
above a generically reduced divisor. This is independent of its residue degree. -/
theorem order_pullback {f : A} (hf : f ≠ 0) {g : B} (hg : g = algebraMap A B f) (Q : Zeros g)
    (hred : ((closedPoint (contract hg Q).val).asIdeal.map
      (algebraMap (Base (contract hg Q).val) (Stage (contract hg Q).val B))).IsRadical) :
    affineOrder B Q.val g = affineOrder A (contract hg Q).val f := by
  let P := (contract hg Q).val
  let T : P.1.asIdeal.primesOver B := ⟨Q.val.val.asIdeal, Q.val.val.isPrime, ⟨rfl⟩⟩
  let V := (originalFibreEquiv (B := B) P).symm T
  have he : originalPoint P V = Q.val := Subtype.ext (PrimeSpectrum.ext
    (congrArg Subtype.val ((originalFibreEquiv (B := B) P).apply_symm_apply T)))
  have hg0 : g ≠ 0 := hg ▸ (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hf
  have h := order_originalPoint P V g hg0
  rw [he] at h
  change affineOrder B Q.val g = affineOrder A P f
  rw [affineOrder, ← h, hg, ← IsScalarTower.algebraMap_apply A B (Stage P B),
    IsScalarTower.algebraMap_apply A (Base P) (Stage P B),
    OrdinaryFibreRamification.ord_eq_of_radical_map (closedPoint P) V hred]
  rfl

/-- A global reduced pullback at the marked divisor suffices for equality. -/
theorem order_pullback_of_radical {f : A} (hf : f ≠ 0) {g : B} (hg : g = algebraMap A B f)
    (Q : Zeros g) (hred : ((contract hg Q).val.1.asIdeal.map (algebraMap A B)).IsRadical) :
    affineOrder B Q.val g = affineOrder A (contract hg Q).val f :=
  order_pullback hf hg Q (IdealEndpointSheetLocalization.localized_radical _ B hred)

end
end HereditaryAtomicity.PrimeCounterexample.MixedZeroOrders

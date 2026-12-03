import HereditaryAtomicity.PrimeCounterexample.NonnormalWeakACCP
import HereditaryAtomicity.PrimeCounterexample.NonnormalPureTower

/-! # The nonnormal common-divisor tower union

All properties of the domain are obtained on the same embedded union.
The geometric input is cofinal pure root acquisition and the actual
raw common-divisor cover for each chain tuple.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Factorization CharTwoCounterexample StageUnion
open scoped Polynomial nonZeroDivisors

/-- The nonnormal curve and its subrings. The subrings, strict principal ideals, perfect
fraction field and transcendence degree refer to the same directed union. -/
theorem union_conclusion_of_raw_covers {Ω : Type*} [Field Ω] (p : ℕ) [Fact p.Prime]
    [CharP Ω p] [Countable Ω] [Algebra (ZMod p)[X] Ω]
    (hinj : Function.Injective (algebraMap (ZMod p)[X] Ω))
    (A : ℕ →o Subalgebra (ZMod p)[X] Ω)
    (hfinite : ∀ i, Algebra.IsIntegral (ZMod p)[X] (A i))
    (hroot : ∀ i (x : A i), ∃ j, ∃ y ∈ Subfield.closure (A j : Set Ω), y^p=x)
    (x y : ℕ → ring A) (hx : ∀ i, x i≠0) (hy : ∀ i, ¬IsUnit (y i))
    (hstep : ∀ i, x i=x (i+1)*y i)
    (hcover : ∀ S : Subring Ω, S ≤ (ring A).toSubring → ∀ F : Finset S, F.Nonempty →
      (∀ f ∈ F, HasStrictPrincipalIdealChainAt f) → Nonempty (RawTupleCover p S (ring A).toSubring F)) :
    let : CharP (ring A) p := (ring A).val.toRingHom.charP Subtype.val_injective p
    let : Algebra (ZMod p) (ring A) := ZMod.algebra _ _
    IsHereditarilyWeakACCP (ring A) ∧ ¬ WfDvdMonoid (ring A) ∧
      StrictMono (fun i => Ideal.span ({x i} : Set (ring A))) ∧
      PerfectRing (FractionRing (ring A)) p ∧ ¬ IsIntegrallyClosed (ring A) ∧
      ringKrullDim (ring A)=1 ∧ Algebra.trdeg (ZMod p) (FractionRing (ring A))=1 ∧
      Countable (FractionRing (ring A)) := by
  let D := ring A
  let : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
  let : Algebra (ZMod p) D := ZMod.algebra _ _
  let : IsScalarTower (ZMod p) (ZMod p)[X] D := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let : Algebra.IsIntegral (ZMod p)[X] D := integral A hfinite
  have hi : Function.Injective (algebraMap (ZMod p)[X] D) := fun _ _ h => hinj (congrArg Subtype.val h)
  have hweak : IsHereditarilyWeakACCP D := hereditarilyWeakACCP_of_raw_covers p D.toSubring hcover
  have hbad : ¬WfDvdMonoid D := not_wfDvdMonoid_iff_exists_nonunit_chain.mpr ⟨x,y,hx,hy,hstep⟩
  have hnf : ¬ IsField D := by
    intro H
    let : Field D := H.toField
    exact hbad inferInstance
  refine ⟨hweak,hbad,strictMono_nat_of_lt_succ (fun i => ?_),perfectRing_fraction_of_stage_roots A hroot,
    not_isIntegrallyClosed_of_atomic_stage_roots A hroot hweak.isWeakACCP.1 hnf,
    polynomialIntegral_ringKrullDim_eq_one _ _ hi,polynomialIntegral_fractionRing_trdeg _ _ hi,?_⟩
  · exact Ideal.span_singleton_lt_span_singleton.mpr ⟨hx (i+1),y i,hy i,hstep i⟩
  · let : Countable D := (show Function.Injective D.val from Subtype.val_injective).countable
    exact (IsLocalization.mk'_surjective (S := FractionRing D) D⁰).countable

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

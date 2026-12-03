import HereditaryAtomicity.AffinePerfection.UnitLattice
import HereditaryAtomicity.CharP.FrobeniusBasis
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod

/-!
# Rational coordinates on units of a fixed-top localization

The units of the source after inverting the top have orders in ℤ[1/p] from one
ordinary affine model. An element on which all these orders vanish is algebraic
over the finite prime field. It therefore has a p-th root in the fraction field
of the source itself.
-/

noncomputable section

namespace HereditaryAtomicity.AffinePerfection

variable {D : Type*} [CommRing D] [IsDomain D]

/-- The canonical map from a nonzero principal localization to the fraction field. -/
def awayToFractionRing (a : D) (ha : a ≠ 0) : Localization.Away a →+* FractionRing D :=
  IsLocalization.Away.lift a (isUnit_iff_ne_zero.mpr
    (show algebraMap D (FractionRing D) a ≠ 0 from
      (IsFractionRing.to_map_eq_zero_iff (K := FractionRing D)).not.mpr ha))

@[simp] theorem awayToFractionRing_algebraMap (a : D) (ha : a ≠ 0) (d : D) :
    awayToFractionRing a ha (algebraMap D _ d) = algebraMap D (FractionRing D) d :=
  IsLocalization.Away.lift_eq _ _ _

variable (p : ℕ) [Fact p.Prime] [CharP D p]
local instance coordPrimeAlgebra (R : Type*) [CommRing R] [CharP R p] :
    Algebra (ZMod p) R := ZMod.algebra R p
local instance coordFractionChar : CharP (FractionRing D) p :=
  IsFractionRing.charP_of_isFractionRing D p

/-- In any fixed-top localization, the kernel of the finite rational coordinate
map consists of elements whose images in the source fraction field are p-th powers. -/
theorem exists_localization_coordinates (k A Ω : Type*) [Field k] [CharP k p]
    [Algebra.IsAlgebraic (ZMod p) k] [Field Ω] [CharP Ω p] [Algebra k Ω]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [Algebra A Ω] [IsScalarTower k A Ω]
    (j : D →+* Subalgebra.perfectClosure A Ω p) (hj : Function.Injective j) (a : D) (ha : a ≠ 0) :
    ∃ (n : ℕ) (C : Additive (Localization.Away a)ˣ →+ (Fin n → ℚ)),
      ∀ u : (Localization.Away a)ˣ, C (.ofMul u) = 0 →
        awayToFractionRing a ha (u : Localization.Away a) ∈ CharP.pthPowers (FractionRing D) p := by
  let K := FractionRing D
  let i := (Subalgebra.perfectClosure A Ω p).val.toRingHom.comp j
  let J : K →+* Ω := IsFractionRing.lift (g := i) (Subtype.val_injective.comp hj)
  let Jp : K →ₐ[ZMod p] Ω :=
    { J with commutes' := fun c => RingHom.congr_fun (Subsingleton.elim
        (J.comp (algebraMap (ZMod p) K)) (algebraMap (ZMod p) Ω)) c }
  let : IsScalarTower (ZMod p) k Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨B, hB, φ, _, hφ⟩ := exists_localization_embedding_in_perfection (k := k) p A j hj a ha
  let : Algebra.FiniteType k B := B.fg_iff_finiteType.mp hB
  obtain ⟨n, w, hw⟩ := exists_perfected_unit_orders p B
  let ι := Units.map φ.toMonoidHom
  let C (r : Fin n) := (frobeniusScalars p).val.toAddMonoidHom.comp
    ((Pi.evalMonoidHom _ r).comp (w.comp ι)).toAdditiveLeft
  refine ⟨n, AddMonoidHom.pi C, ?_⟩
  intro u hu
  have hzero : w (ι u) = 1 := by
    funext r
    apply Subtype.ext
    exact congrFun hu r
  have halg := (hw (ι u) hzero).restrictScalars (ZMod p)
  have hmaps : J.comp (awayToFractionRing a ha) =
      (Subalgebra.perfectClosure B Ω p).val.toRingHom.comp φ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    ext d
    change J (awayToFractionRing a ha (algebraMap D _ d)) = (φ (algebraMap D _ d) : Ω)
    rw [awayToFractionRing_algebraMap, show J (algebraMap D K d) = i d from
      IsFractionRing.lift_algebraMap _ d]
    exact (hφ d).symm
  have heq := RingHom.congr_fun hmaps (u : Localization.Away a)
  change Jp (awayToFractionRing a ha _) = ((ι u).val : Ω) at heq
  rw [← heq] at halg
  by_contra h
  exact CharP.transcendental_of_not_mem_pthPowers (F := K) (p := p) (ZMod p) h
    ((isAlgebraic_algHom_iff Jp Jp.injective).mp halg)

end HereditaryAtomicity.AffinePerfection

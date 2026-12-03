import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-!
# Algebraic consequences of Frobenius return

If each ambient element has a Frobenius power in a unital subring, the
inclusion is integral and its two fraction fields form a purely inseparable
extension. The exponent may depend on the element throughout.
-/

namespace HereditaryAtomicity.PrimeCounterexample

universe u

variable {D : Type u} [CommRing D] {p : ℕ} [hp : Fact p.Prime] (S : Subring D)

/-- A power in the subring exhibits each ambient element as integral over it. -/
theorem isIntegral_of_elementwise_return
    (h : ∀ v : D, ∃ n : ℕ, v ^ (p ^ n) ∈ S) : Algebra.IsIntegral S D := by
  constructor
  intro v
  obtain ⟨n, hn⟩ := h v
  exact IsIntegral.of_pow (pow_pos hp.out.pos n)
    (isIntegral_algebraMap (A := D) (x := (⟨_, hn⟩ : S)))

/-- The contraction map on prime spectra is a homeomorphism. -/
theorem isHomeomorph_comap_of_elementwise_return
    (h : ∀ v : D, ∃ n : ℕ, v ^ (p ^ n) ∈ S) :
    IsHomeomorph (PrimeSpectrum.comap S.subtype) := by
  apply PrimeSpectrum.isHomeomorph_comap
  · intro v
    obtain ⟨n, hn⟩ := h v
    exact ⟨p ^ n, pow_pos hp.out.pos n, ⟨_, hn⟩, rfl⟩
  · rw [(RingHom.injective_iff_ker_eq_bot S.subtype).mp Subtype.val_injective]
    exact bot_le

/-- Krull dimension is unchanged by passage to a subring with elementwise return. -/
theorem ringKrullDim_eq_of_elementwise_return
    (h : ∀ v : D, ∃ n : ℕ, v ^ (p ^ n) ∈ S) :
    ringKrullDim S = ringKrullDim D := by
  simpa only [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] using
    ((isHomeomorph_comap_of_elementwise_return S h).topologicalKrullDim_eq _).symm

variable [IsDomain D] [CharP D p]

open AlgebraicGeometry CategoryTheory

/-- Two field-valued points agreeing on the subring agree on every ambient
element, since Frobenius is injective in the target field. -/
theorem universallyInjective_of_elementwise_return
    (h : ∀ v : D, ∃ n : ℕ, v ^ (p ^ n) ∈ S) :
    UniversallyInjective (Spec.map (CommRingCat.ofHom S.subtype)) := by
  apply ((tfae_universallyInjective _).out 1 2).mpr
  intro K instK g₁ g₂ heq
  obtain ⟨φ₁, rfl⟩ := Spec.map_surjective g₁
  obtain ⟨φ₂, rfl⟩ := Spec.map_surjective g₂
  dsimp only at heq
  rw [← Spec.map_comp, ← Spec.map_comp] at heq
  have hres := Spec.map_injective heq
  congr 1
  apply CommRingCat.hom_ext
  ext x
  obtain ⟨n, hn⟩ := h x
  let : CharP K p := CharP.of_ringHom_of_ne_zero φ₁.hom p hp.out.ne_zero
  apply iterateFrobenius_inj K p n
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow]
  exact congrArg (fun φ => CommRingCat.Hom.hom φ (⟨_, hn⟩ : S)) hres

/-- The inclusion induces a universal homeomorphism on spectra: for every
scheme over the subring the base-changed map is a homeomorphism on points. -/
theorem isHomeomorph_pullback_of_elementwise_return
    (h : ∀ v : D, ∃ n : ℕ, v ^ (p ^ n) ∈ S)
    {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of S)) :
    IsHomeomorph (Limits.pullback.snd (Spec.map (CommRingCat.ofHom S.subtype)) g) := by
  let f := Spec.map (CommRingCat.ofHom S.subtype)
  let : IsIntegralHom f := IsIntegralHom.SpecMap_iff.mpr (isIntegral_of_elementwise_return S h).1
  let : Surjective f := ⟨(isHomeomorph_comap_of_elementwise_return S h).surjective⟩
  let π := Limits.pullback.snd f g
  have hinj : Function.Injective π :=
    (universallyInjective_of_elementwise_return S h).1 _ _ _ (IsPullback.of_hasPullback f g).flip
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨π.continuous, π.isClosedMap, hinj, π.surjective⟩

attribute [local instance] FractionRing.liftAlgebra

/-- Return for a numerator and a denominator gives return for their quotient,
using the natural embedding of the two fraction rings. -/
theorem isPurelyInseparable_fractionRing_of_elementwise_return
    (h : ∀ v : D, ∃ n : ℕ, v ^ (p ^ n) ∈ S) :
    IsPurelyInseparable (FractionRing S) (FractionRing D) := by
  let : CharP S p := S.subtype.charP Subtype.val_injective p
  let : CharP (FractionRing S) p := IsFractionRing.charP_of_isFractionRing S p
  apply (isPurelyInseparable_iff_pow_mem (FractionRing S) p).2
  intro x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective D x
  obtain ⟨i, hi⟩ := h a
  obtain ⟨j, hj⟩ := h b
  have ha : a ^ (p ^ (i + j)) ∈ S := by
    simpa only [pow_add, pow_mul] using S.pow_mem hi (p ^ j)
  have hb : b ^ (p ^ (i + j)) ∈ S := by
    simpa only [add_comm i j, pow_add, pow_mul] using S.pow_mem hj (p ^ i)
  refine ⟨i + j, algebraMap S (FractionRing S) ⟨_, ha⟩ /
    algebraMap S (FractionRing S) ⟨_, hb⟩, ?_⟩
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, div_pow,
    ← map_pow, ← map_pow]
  rfl

/-- Absolute transcendence degree agrees for the ambient fraction field and
the fraction field of the subring, with their prime-field structures. -/
theorem trdeg_fractionRing_eq_of_elementwise_return
    [Algebra (ZMod p) (FractionRing S)] [Algebra (ZMod p) (FractionRing D)]
    (h : ∀ v : D, ∃ n : ℕ, v ^ (p ^ n) ∈ S) :
    Algebra.trdeg (ZMod p) (FractionRing S) = Algebra.trdeg (ZMod p) (FractionRing D) := by
  let := isPurelyInseparable_fractionRing_of_elementwise_return S h
  let := IsPurelyInseparable.isAlgebraic (FractionRing S) (FractionRing D)
  let : IsScalarTower (ZMod p) (FractionRing S) (FractionRing D) :=
    IsScalarTower.of_algebraMap_eq fun a => RingHom.congr_fun
      (Subsingleton.elim (algebraMap (ZMod p) (FractionRing D))
        ((algebraMap (FractionRing S) (FractionRing D)).comp
          (algebraMap (ZMod p) (FractionRing S)))) a
  calc
    _ = Algebra.trdeg (ZMod p) (FractionRing S) +
        Algebra.trdeg (FractionRing S) (FractionRing D) := by
      rw [show Algebra.trdeg (FractionRing S) (FractionRing D) = 0 from trdeg_eq_zero, add_zero]
    _ = _ := trdeg_add_eq _ _

end HereditaryAtomicity.PrimeCounterexample

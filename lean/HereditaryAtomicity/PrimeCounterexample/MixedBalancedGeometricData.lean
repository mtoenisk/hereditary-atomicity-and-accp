import HereditaryAtomicity.CharTwoCounterexample.FactorCover
import HereditaryAtomicity.PrimeCounterexample.MixedIncidenceLocus
import Mathlib.RingTheory.Etale.Field

/-! # Geometric integrality and height-one smoothness of a balanced image -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedBalanced
open CharTwoCounterexample
open scoped TensorProduct

/-- If the old literal geometric ring is the constants pushout, then
geometric integrality of the new arithmetic presentation follows from
integrality of the balanced presentation over that old geometric ring. -/
theorem domain_after_constants {k Ω A G : Type*} [Field k] [Field Ω]
    [CommRing A] [CommRing G] [Algebra k Ω] [Algebra k A] [Algebra k G]
    [Algebra A G] [Algebra Ω G] [IsScalarTower k A G] [IsScalarTower k Ω G]
    [Algebra.IsPushout k Ω A G] (f : A) (m n : ℕ)
    [IsDomain (FactorCover.Ring (algebraMap A G f) m n)] :
    IsDomain (Ω ⊗[k] FactorCover.Ring f m n) := by
  let φ := (Algebra.IsPushout.cancelBaseChangeAlg k Ω A G (FactorCover.Ring f m n)).symm
  let e := FactorCover.baseChangeEquiv G f m n
  exact (e.injective.comp φ.injective).isDomain (e.toRingHom.comp φ.toRingHom)

/-- Finite étale balanced successors retain smoothness at every geometric
prime of height at most one. -/
theorem smooth_height_one_of_etale {k A C : Type*} [Field k] [CommRing A] [CommRing C]
    [Algebra k A] [Algebra A C] [Algebra k C] [IsScalarTower k A C]
    [Algebra.Etale A C] [Module.Flat A C]
    (hold : ∀ q : PrimeSpectrum A, q.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k q.asIdeal)
    (Q : PrimeSpectrum C) (hQ : Q.asIdeal.height ≤ 1) : Algebra.IsSmoothAt k Q.asIdeal := by
  let q := Q.asIdeal.under A
  have h : Algebra.IsSmoothAt k q := hold ⟨q,inferInstance⟩
    (MixedIncidence.under_height_le_of_goingDown (A := A) 1 Q hQ)
  let := Localization.AtPrime.algebraOfLiesOver q Q.asIdeal
  have : Algebra.FormallySmooth A (Localization.AtPrime Q.asIdeal) :=
    Algebra.FormallySmooth.comp A C (Localization.AtPrime Q.asIdeal)
  have : Algebra.FormallySmooth (Localization.AtPrime q) (Localization.AtPrime Q.asIdeal) :=
    Algebra.FormallySmooth.localization_base q.primeCompl
  exact Algebra.FormallySmooth.comp k (Localization.AtPrime q) (Localization.AtPrime Q.asIdeal)

attribute [local instance] FractionRing.liftAlgebra in
open scoped nonZeroDivisors in
/-- A finite étale inclusion of domains gives a separable extension of
their intrinsic fraction fields. -/
theorem fraction_separable_of_etale (A B : Type*) [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] [Algebra.Etale A B] :
    Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
  let K := FractionRing A
  let L := FractionRing B
  have : FiniteDimensional K L := .of_isLocalization A B A⁰
  have : Algebra.FormallyEtale A L := Algebra.FormallyEtale.comp A B L
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.localization_base A⁰
  exact (Algebra.FormallyEtale.iff_isSeparable K L).mp inferInstance

attribute [local instance] FractionRing.liftAlgebra in
/-- Adjacent separability in the literal arithmetic image. The algebra
structure is exactly the one induced by the embedded inclusion. -/
theorem fraction_separable_of_image {A C U : Type*} [CommRing A] [IsDomain A] [CommRing C]
    [Field U] [Algebra A C] [Module.Finite A C] [Algebra.Etale A C]
    (g : C →+* U) (hg : Function.Injective g) [Algebra A g.range] [FaithfulSMul A g.range]
    (h : g.rangeRestrict.comp (algebraMap A C) = algebraMap A g.range) :
    Algebra.IsSeparable (FractionRing A) (FractionRing g.range) := by
  let e : C ≃ₐ[A] g.range := AlgEquiv.ofBijective
    (⟨g.rangeRestrict, fun a => RingHom.congr_fun h a⟩ : C →ₐ[A] g.range)
    ⟨fun _ _ he => hg (congrArg Subtype.val he),g.rangeRestrict_surjective⟩
  have := Module.Finite.equiv e.toLinearEquiv
  have := Algebra.Etale.of_equiv e
  exact fraction_separable_of_etale A g.range

end HereditaryAtomicity.PrimeCounterexample.MixedBalanced

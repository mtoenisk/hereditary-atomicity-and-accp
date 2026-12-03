import HereditaryAtomicity.AffinePerfection.FieldDifferentialDimension
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Normality of smooth affine curves over perfect fields

The residue fields of closed points are finite separable over the constants. The
local cotangent space has the same dimension as the generic differentials,
giving a DVR at every nonzero prime of a smooth affine curve.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open AffinePerfection TensorProduct
open scoped TensorProduct

/-- For a formally smooth local algebra with separable residue field, the
cotangent space is the closed fibre of the module of differentials. -/
noncomputable def localCotangentEquivDifferentials (F T : Type*) [Field F] [CommRing T]
    [IsLocalRing T] [Algebra F T] [Algebra.FormallySmooth F T]
    [Algebra.IsSeparable F (IsLocalRing.ResidueField T)] :
    IsLocalRing.CotangentSpace T ≃ₗ[IsLocalRing.ResidueField T]
      IsLocalRing.ResidueField T ⊗[T] KaehlerDifferential F T := by
  let κ := IsLocalRing.ResidueField T
  let : Algebra.FormallyEtale F κ := Algebra.FormallyEtale.of_isSeparable F κ
  have hs : Function.Surjective (algebraMap T κ) := IsLocalRing.residue_surjective
  let l := KaehlerDifferential.kerCotangentToTensor F T κ
  have hi : Function.Injective l :=
    (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff hs).mpr inferInstance
  have hsur : Function.Surjective l := fun v =>
    (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange F T κ hs v).mp
      (Subsingleton.elim _ _)
  have he : (RingHom.ker (algebraMap T κ)).Cotangent ≃ₗ[T]
      κ ⊗[T] KaehlerDifferential F T := LinearEquiv.ofBijective l ⟨hi, hsur⟩
  have he' : IsLocalRing.CotangentSpace T ≃ₗ[T] κ ⊗[T] KaehlerDifferential F T := by
    have hker : RingHom.ker (algebraMap T κ) = IsLocalRing.maximalIdeal T :=
      IsLocalRing.ker_residue
    let H (I : Ideal T) := I.Cotangent ≃ₗ[T] κ ⊗[T] KaehlerDifferential F T
    exact (congrArg H hker).mp he
  exact he'.extendScalarsOfSurjective hs

/-- Over a perfect field, the local residue field of a closed affine point
is separable, even when the point is not rational. -/
theorem isSeparable_residueField_atMaximal (F : Type*) {B : Type*} [Field F] [PerfectField F]
    [CommRing B] [Algebra F B] [Algebra.FiniteType F B] (m : Ideal B) [m.IsMaximal] :
    Algebra.IsSeparable F (IsLocalRing.ResidueField (Localization.AtPrime m)) := by
  let := Ideal.Quotient.field m
  let : Module.Finite F (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing F (B ⧸ m)
  let T := Localization.AtPrime m
  let e : (B ⧸ m) ≃ₐ[F] IsLocalRing.ResidueField T :=
    { IsLocalization.AtPrime.equivQuotMaximalIdeal m T with
      commutes' := fun _ => rfl }
  let : Module.Finite F (IsLocalRing.ResidueField T) := Module.Finite.equiv e.toLinearEquiv
  infer_instance

/-- At a closed point over a perfect field, the local cotangent space is
the fibre of the differentials on the original affine algebra. -/
noncomputable def cotangentAtMaximalEquivFiber (F : Type*) {B : Type*} [Field F] [PerfectField F]
    [CommRing B] [Algebra F B] [Algebra.Smooth F B] (m : Ideal B) [m.IsMaximal] :
    IsLocalRing.CotangentSpace (Localization.AtPrime m) ≃ₗ[m.ResidueField]
      m.Fiber (KaehlerDifferential F B) := by
  let T := Localization.AtPrime m
  let κ := m.ResidueField
  let : Algebra.FormallyEtale B T := Algebra.FormallyEtale.of_isLocalization m.primeCompl
  let : Algebra.IsSeparable F κ := isSeparable_residueField_atMaximal F m
  let E := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale F B T).symm
  exact (localCotangentEquivDifferentials F T).trans
    ((E.baseChange T κ _ _).trans (AlgebraTensorModule.cancelBaseChange B T κ κ _))

/-- The embedding dimension at an arbitrary closed point of a smooth affine
domain over a perfect field equals the transcendence degree of its function field. -/
theorem finrank_cotangent_atMaximal_eq_trdeg (F : Type*) {B : Type*} [Field F] [PerfectField F]
    [CommRing B] [IsDomain B] [Algebra F B] [Algebra.Smooth F B] (m : Ideal B) [m.IsMaximal] :
    Module.finrank m.ResidueField (IsLocalRing.CotangentSpace (Localization.AtPrime m)) =
      (Algebra.trdeg F (FractionRing B)).toNat := by
  rw [(cotangentAtMaximalEquivFiber F m).finrank_eq, m.finrank_fiber_eq_finrank,
    ← (TensorProduct.isBaseChange B (KaehlerDifferential F B) (FractionRing B)).finrank_eq]
  exact finrank_generic_differentials_eq_trdeg

/-- Noether normalization bounds the transcendence degree of the function field
of an affine domain of dimension at most one. -/
theorem trdeg_toNat_le_one_of_dimensionLEOne (F B : Type*) [Field F] [CommRing B]
    [IsDomain B] [Algebra F B] [Algebra.FiniteType F B] [Ring.DimensionLEOne B] :
    (Algebra.trdeg F (FractionRing B)).toNat ≤ 1 := by
  obtain ⟨n, g, hg, hfinite⟩ := exists_finite_inj_algHom_of_fg F B
  let P := MvPolynomial (Fin n) F
  let : Algebra P B := g.toRingHom.toAlgebra
  let : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective P B).2 hg
  let : Module.Finite P B := hfinite
  let : IsScalarTower F P B := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  let : Algebra.IsAlgebraic B (FractionRing B) :=
    IsLocalization.isAlgebraic (FractionRing B) (nonZeroDivisors B)
  have hb := ((IsTranscendenceBasis.mvPolynomial (Fin n) F).algebraMap_comp
      (A := B)).algebraMap_comp (A := FractionRing B)
  have hn : n = (Algebra.trdeg F (FractionRing B)).toNat := by
    simpa using congrArg Cardinal.toNat hb.lift_cardinalMk_eq_trdeg
  let x : P →ₐ[F] F := MvPolynomial.aeval (0 : Fin n → F)
  let p := RingHom.ker x.toRingHom
  let : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B) p
    (by intro z hz; exact (map_eq_zero_iff g hg |>.mp hz) ▸ p.zero_mem)
  have hp : Q.height = n := by
    rw [prime_height_eq_under_of_goingDown_integral P, he]
    simpa [p] using polynomial_rationalPoint_height x
  have hd : Ring.KrullDimLE 1 B :=
    Ring.krullDimLE_one_iff_of_noZeroDivisors.mpr fun _ hp h => h.isMaximal hp
  have h := (Ideal.height_le_ringKrullDim_of_ne_top hQ.ne_top).trans
    (Ring.krullDimLE_iff.mp hd)
  rw [hp] at h
  rw [← hn]
  exact_mod_cast h

/-- A smooth affine domain of dimension at most one over a perfect field
is Dedekind. Fields are allowed. -/
theorem isDedekindDomain_of_smooth_curve (F B : Type*) [Field F] [PerfectField F]
    [CommRing B] [IsDomain B] [Algebra F B] [Algebra.Smooth F B] [Ring.DimensionLEOne B] :
    IsDedekindDomain B := by
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing F B
  apply isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr
  refine ⟨inferInstance, fun m hm hmprime => ?_⟩
  let : m.IsMaximal := hmprime.isMaximal hm
  let T := Localization.AtPrime m
  have hnf := IsLocalization.AtPrime.not_isField B hm T
  have hle : Module.finrank (IsLocalRing.ResidueField T) (IsLocalRing.CotangentSpace T) ≤ 1 :=
    (finrank_cotangent_atMaximal_eq_trdeg F m).le.trans (trdeg_toNat_le_one_of_dimensionLEOne F B)
  apply IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp
  simpa [Nat.le_one_iff_eq_zero_or_eq_one, IsLocalRing.finrank_cotangentSpace_eq_zero_iff, hnf]
    using hle

/-- For a smooth affine domain integral over a ring of dimension at most one, the new affine
presentation already realizes the integral closure in its fraction field. -/
theorem isIntegralClosure_of_smooth_integral_curve (F A B K : Type*) [Field F]
    [PerfectField F] [CommRing A] [Nontrivial A] [Ring.DimensionLEOne A] [CommRing B] [IsDomain B]
    [Algebra F B] [Algebra.Smooth F B] [Algebra A B] [Algebra.IsIntegral A B]
    [Field K] [Algebra B K] [IsFractionRing B K] [Algebra A K] [IsScalarTower A B K] :
    IsIntegralClosure B A K := by
  let : Ring.DimensionLEOne B := Ring.DimensionLEOne.of_isIntegral A B
  let : IsDedekindDomain B := isDedekindDomain_of_smooth_curve F B
  exact IsIntegralClosure.of_isIntegrallyClosedIn

/-- The isomorphism of the smooth affine curve with the concrete normalization
is an algebra isomorphism over the original affine coordinate ring. -/
noncomputable def smoothIntegralCurveEquivIntegralClosure (F A B K : Type*) [Field F]
    [PerfectField F] [CommRing A] [Nontrivial A] [Ring.DimensionLEOne A] [CommRing B] [IsDomain B]
    [Algebra F B] [Algebra.Smooth F B] [Algebra A B] [Algebra.IsIntegral A B]
    [Field K] [Algebra B K] [IsFractionRing B K] [Algebra A K] [IsScalarTower A B K] :
    B ≃ₐ[A] integralClosure A K := by
  let := isIntegralClosure_of_smooth_integral_curve F A B K
  exact IsIntegralClosure.equiv A B K (integralClosure A K)


end HereditaryAtomicity.PrimeCounterexample

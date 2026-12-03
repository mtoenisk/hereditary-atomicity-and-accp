import HereditaryAtomicity.PrimeCounterexample.NonnormalMarkedJets
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalModel

/-! # A simultaneous choice of jets from the physical raw affine stage -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]

omit [Algebra (ZMod p) C] [Algebra C[X] Ω] [IsScalarTower C[X] (RatFunc C) Ω] in
/-- On a physical stage following any finite batch, the current
arithmetic pole gives a weighted coordinate that is a unit times a
uniformizer at every marked point. The pole cutoff is arbitrary. -/
theorem PhysicalStage.choose_jets (S : PhysicalStage p C Ω)
    (hz : 0<(S.boundary (Subfield.inclusion S.fields.contains
      (algebraMap (ZMod p)[X] S.fields.arithmetic X))).log) (cut : ℤ) :
    let K := S.fields.arithmetic
    let A := S.raw
    let v := S.boundary.comap (Subfield.inclusion S.fields.contains)
    ∃ w b : A, cut<(v (w:K)).log ∧ ¬(p:ℤ) ∣ (v (w:K)).log ∧ cut<(v (b:K)).log ∧
      algebraMap (ZMod p)[X] A X ∣ b-1 ∧
      ∀ (P : Ideal A) [P.IsMaximal], algebraMap (ZMod p)[X] A X ∈ P →
        IsDiscreteValuationRing (LocalSubring.ofPrime A.toSubring P).toSubring ∧
        Prime (algebraMap A (Localization.AtPrime P) w) ∧ IsUnit (algebraMap A (Localization.AtPrime P) b) := by
  let K := S.fields.arithmetic
  let A := S.raw
  let N := integralClosure (ZMod p)[X] K
  let v := S.boundary.comap (Subfield.inclusion S.fields.contains)
  let : FiniteDimensional (RatFunc (ZMod p)) K := S.finiteArithmetic
  let : Module.Finite (ZMod p)[X] A := S.finiteRaw
  let : IsFractionRing A K := S.fractionRaw
  have hAK : Function.Injective (algebraMap (ZMod p)[X] K) := by
    rw [IsScalarTower.algebraMap_eq (ZMod p)[X] (RatFunc (ZMod p)) K]
    exact (algebraMap (RatFunc (ZMod p)) K).injective.comp (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))
  let : FaithfulSMul (ZMod p)[X] A := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ H => hAK (congrArg Subtype.val H))
  let : Module.Finite (ZMod p)[X] N := AffinePerfection.finite_integralClosure_of_finite_frobenius (K := RatFunc (ZMod p)) p
    (AffinePerfection.finite_over_frobenius_range (ZMod p) (ZMod p)[X] p)
  let : IsFractionRing N K := IsIntegralClosure.isFractionRing_of_finite_extension (ZMod p)[X] (RatFunc (ZMod p)) K N
  let : IsDedekindDomain N := {
    __ := IsNoetherianRing.of_finite (ZMod p)[X] N
    __ := Ring.DimensionLEOne.of_isIntegral (ZMod p)[X] N
    __ := integralClosure.isIntegrallyClosedOfFiniteExtension (RatFunc (ZMod p)) }
  have hAN : A≤N := fun x hx => (Algebra.IsIntegral.isIntegral (⟨x,hx⟩ : A)).map A.val
  have hsat : partialOrder A N=A := le_antisymm (partialOrder_le_of_normal_stalks _ S.markedNormal) (raw_le_partialOrder hAN)
  obtain ⟨w,b,hw,hp,hb,hz',jets⟩ := hsat ▸ exists_pure_jets_after_partial_cover (p := p) A N hAN v S.arithmeticSurjective
    (fun x _ => S.nonnegative _ (x.property.map (IsScalarTower.toAlgHom (ZMod p)[X] K Ω))) hz cut
  refine ⟨w,b,hw,hp,hb,hz',?_⟩
  have hNX : algebraMap (ZMod p)[X] N X≠0 :=
    fun H => X_ne_zero (hAK ((congrArg Subtype.val H).trans (map_zero _).symm))
  have dvr : ∀ (P : Ideal (partialOrder A N)) [P.IsMaximal],algebraMap (ZMod p)[X] (partialOrder A N) X ∈ P →
      IsDiscreteValuationRing (Localization.AtPrime P) := fun P _ => partialOrder_localization_dvr A N hNX P
  rw [hsat] at dvr
  intro P hP hXP
  let : IsDiscreteValuationRing (Localization.AtPrime P) := dvr P hXP
  exact ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (LocalSubring.ofPrimeEquiv A.toSubring P),
    jets P hXP⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

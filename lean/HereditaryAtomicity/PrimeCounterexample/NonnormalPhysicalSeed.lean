import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalModel

/-! # The rational physical stage in the common geometric closure -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

variable (p : ℕ) [Fact p.Prime]
local notation "k" => ZMod p
local notation "C" => AlgebraicClosure k
local notation "F" => RatFunc C
local notation "K" => RatFunc k
local notation "Ω" => AlgebraicClosure F

private local instance physicalSeedDecEqF : DecidableEq F := Classical.decEq _
private local instance physicalSeedDecEqK : DecidableEq K := Classical.decEq _
attribute [local instance] Polynomial.algebra
attribute [local instance 2000] Algebra.toSMul

local instance rationalMap : Algebra K F :=
  (CharTwoCounterexample.OnePole.rationalConstantMap (algebraMap k C)).toAlgebra
local instance rationalAmbient : Algebra K Ω := ((algebraMap F Ω).comp (algebraMap K F)).toAlgebra
local instance rationalTriangle : IsScalarTower K F Ω :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := F) (A := Ω) fun _ => rfl
local instance polynomialAmbient : Algebra k[X] Ω :=
  ((algebraMap K Ω).comp (algebraMap k[X] K)).toAlgebra
local instance polynomialTriangle : IsScalarTower k[X] K Ω :=
  IsScalarTower.of_algebraMap_eq (R := k[X]) (S := K) (A := Ω) fun _ => rfl
local instance geometricPolynomialAmbient : Algebra C[X] Ω :=
  ((algebraMap F Ω).comp (algebraMap C[X] F)).toAlgebra
local instance geometricPolynomialTriangle : IsScalarTower C[X] F Ω :=
  IsScalarTower.of_algebraMap_eq (R := C[X]) (S := F) (A := Ω) fun _ => rfl

private theorem rationalBoundary_surjective (L : Type*) [Field L] [DecidableEq (RatFunc L)] :
    Function.Surjective (RatFunc.inftyValuation L) := by
  intro a
  by_cases hz : a=0
  · exact ⟨0,(map_zero _).trans hz.symm⟩
  exact ⟨RatFunc.X^a.log,(RatFunc.inftyValuation.X_zpow L _).trans (WithZero.exp_log hz)⟩

/-- The common geometric closure contains the rational seed as an
actual physical stage, with pole scale eight and the literal bottom raw
polynomial order. -/
noncomputable def physicalSeedWithPole : {S : PhysicalStage p C Ω //
    S.fields.arithmetic=(⊥ : IntermediateField K Ω) ∧ S.fields.geometric=(⊥ : IntermediateField F Ω) ∧
    S.scale=8 ∧ (S.boundary (Subfield.inclusion S.fields.contains (algebraMap k[X] S.fields.arithmetic X))).log=1 ∧
    ∀ (a : S.fields.arithmetic) (b : K),algebraMap K Ω b=(a:Ω) →
      S.boundary (Subfield.inclusion S.fields.contains a)=RatFunc.inftyValuation k b} := by
  obtain ⟨hsep,hval⟩ := rational_seed_geometric_pair p C
  let : Algebra.IsSeparable K F := hsep
  let fields := EmbeddedFieldPair.seed («k» := K) (c := F) («Ω» := Ω)
  let E := fields.arithmetic
  let G := fields.geometric
  let e : E ≃ₐ[K] K := IntermediateField.botEquiv K Ω
  let g : G ≃ₐ[F] F := IntermediateField.botEquiv F Ω
  let A := (⊥ : Subalgebra k[X] E)
  have hi : Function.Injective (algebraMap k[X] E) := by
    rw [IsScalarTower.algebraMap_eq k[X] K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective k[X] K)
  let eqA := Algebra.botEquivOfInjective hi
  let : Module.Finite k[X] A := Module.Finite.of_surjective eqA.symm.toLinearMap eqA.symm.surjective
  let : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv eqA.symm.toRingEquiv
  have hfrac : IsFractionRing A E := by
    apply IsFractionRing.of_field
    intro x
    obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective k[X] (e x)
    refine ⟨algebraMap k[X] A a,algebraMap k[X] A b,e.injective ?_⟩
    rw [map_div₀,← IsScalarTower.algebraMap_apply k[X] A E,← IsScalarTower.algebraMap_apply k[X] A E,
      IsScalarTower.algebraMap_apply k[X] K E,IsScalarTower.algebraMap_apply k[X] K E,e.commutes,e.commutes]
    simpa only [Algebra.algebraMap_self_apply] using hab.symm
  let v := (RatFunc.inftyValuation C).comap g.toRingHom
  have hval' (a : E) : v (Subfield.inclusion fields.contains a)=RatFunc.inftyValuation k (e a) := by
    obtain ⟨t,ht⟩ := IntermediateField.mem_bot.mp a.property
    rw [← show algebraMap K E t=a from Subtype.ext ht]
    have h : Subfield.inclusion fields.contains (algebraMap K E t)=algebraMap F G (algebraMap K F t) :=
      Subtype.ext (IsScalarTower.algebraMap_apply K F Ω t)
    change RatFunc.inftyValuation C (g (Subfield.inclusion fields.contains (algebraMap K E t)))=_
    rw [h,g.commutes,e.commutes]
    exact hval t
  refine ⟨{
    fields := fields
    finiteArithmetic := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
    finiteGeometric := Module.Finite.of_surjective g.symm.toLinearMap g.symm.surjective
    raw := A
    finiteRaw := inferInstance
    fractionRaw := hfrac
    markedNormal := ?_
    boundary := v
    surjective := (rationalBoundary_surjective C).comp g.surjective
    arithmeticSurjective := ?_
    nonnegative := ?_
    scale := 8
    scale_pos := by decide
  },rfl,rfl,rfl,?_,?_⟩
  · intro M _
    let P : Ideal A.toSubring := M.asIdeal
    let : P.IsPrime := M.isMaximal.isPrime
    let : IsIntegrallyClosed A.toSubring := (inferInstance : IsIntegrallyClosed A)
    let : IsLocalization.AtPrime (LocalSubring.ofPrime A.toSubring P).toSubring P :=
      IsLocalization.isLocalization_of_algEquiv P.primeCompl (LocalSubring.ofPrimeEquiv A.toSubring P)
    exact isIntegrallyClosed_of_isLocalization (R := A.toSubring) _ P.primeCompl P.primeCompl_le_nonZeroDivisors
  · intro a
    obtain ⟨t,ht⟩ := rationalBoundary_surjective k a
    exact ⟨e.symm t,(hval' _).trans (by rw [e.apply_symm_apply,ht])⟩
  · intro b hb
    have hpol (t : k[X]) : algebraMap k[X] Ω t=algebraMap C[X] Ω (t.map (algebraMap k C)) := by
      let φ := mapRingHom (algebraMap k C)
      have hj := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ (map_injective _ (algebraMap k C).injective)
      apply congrArg (algebraMap F Ω)
      change RatFunc.map φ hj (algebraMap k[X] K t)=algebraMap C[X] F (φ t)
      simpa only [map_one,div_one] using RatFunc.map_apply_div φ hj t 1
    let : IsScalarTower k[X] C[X] Ω := .of_algebraMap_eq hpol
    have hgb : algebraMap F Ω (g b)=(b:Ω) := by
      obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp b.property
      rw [← show algebraMap F G a=b from Subtype.ext ha,g.commutes]
      rfl
    have hI := (isIntegral_algHom_iff (IsScalarTower.toAlgHom C[X] F Ω) (algebraMap F Ω).injective).mp
      (hgb.symm ▸ hb.tower_top (A := C[X]))
    obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hI
    change 0≤(RatFunc.inftyValuation C (g b)).log
    rw [← ha]
    by_cases h : a=0
    · simp [h]
    change 0≤(RatFunc.inftyValuationDef C _).log
    rw [RatFunc.inftyValuation.polynomial C h,WithZero.log_exp]
    exact Int.natCast_nonneg _

  · change (v (Subfield.inclusion fields.contains (algebraMap k[X] E X))).log=1
    rw [hval',IsScalarTower.algebraMap_apply k[X] K E,e.commutes,Algebra.algebraMap_self_apply,RatFunc.algebraMap_X,RatFunc.inftyValuation.X,
      WithZero.log_exp]

  · intro a b hab
    change v (Subfield.inclusion fields.contains a)=_
    rw [hval',← show algebraMap K E b=a from Subtype.ext hab,e.commutes]
    rfl

noncomputable def physicalSeed : PhysicalStage p C Ω := (physicalSeedWithPole p).1

theorem physicalSeed_pole :
    (physicalSeed p).scale=8 ∧ ((physicalSeed p).boundary
      (Subfield.inclusion (physicalSeed p).fields.contains (algebraMap k[X] (physicalSeed p).fields.arithmetic X))).log=1 :=
  ⟨(physicalSeedWithPole p).property.2.2.1,(physicalSeedWithPole p).property.2.2.2.1⟩

theorem physicalSeed_rational_boundary (a : (physicalSeed p).fields.arithmetic) (b : K)
    (h : algebraMap K Ω b=(a:Ω)) :
    (physicalSeed p).boundary (Subfield.inclusion (physicalSeed p).fields.contains a)=RatFunc.inftyValuation k b :=
  (physicalSeedWithPole p).property.2.2.2.2 a b h

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

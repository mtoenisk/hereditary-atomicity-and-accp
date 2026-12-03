import HereditaryAtomicity.PrimeCounterexample.IdealEndpointChronologicalFloor
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeUnion
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeLength
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeFractions
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunActive
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunJobs
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunAtomicity
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointArithmeticPole
import HereditaryAtomicity.PrimeCounterexample.CurveStagePoints

/-! # Arithmetic survival on the actual marked tower -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed.FairRun

open MixedAdaptiveTower MixedPoints MixedGeometricSeed MixedCommonImage MixedDivisorDegree
  MixedPrincipalSize IdealEndpointSurvival IdealEndpointGap CharTwoCounterexample CurveSchedule
open scoped MixedPrimeAlgebra TensorProduct WithZero
attribute [local instance] FractionRing.liftAlgebra

variable {p d ℓ b : ℕ} [Fact p.Prime] {hl : 0 < ℓ} {hb : 1 < b} {hℓb : ℓ ≤ b}
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "R₀" => Seed ι₀ Ω₀
local notation "U₀" => MarkedSeed.U p d
local instance nativeSurvivalInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {ρ : Type} [Fintype ρ] {a : ρ → MarkedSeed.ring p d ℓ b hl}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
    {requests : ∀ i (Z : IdealEndpointAdaptiveTower.Stage p (MarkedSeed.ring p d ℓ b hl) ℓ i),
      Finset (Z.base.A →+* (ConstantClosure p))} (W : FairRun hl hb hℓb a ha requests)
local notation "V" => W.run
local notation "L" => nativeLength hl hb W.run W.geometric

private local instance survivalStateAlgebra (i : ℕ) :
    Algebra R₀ (MixedCommonImage.Stage Ω₀ ((V).state i).base.A) := absoluteAlgebra hl ((V).state i)
private local instance survivalStateFaithful (i : ℕ) :
    FaithfulSMul R₀ (MixedCommonImage.Stage Ω₀ ((V).state i).base.A) := absoluteFaithful hl ((V).state i)

theorem ordinary_fibres : (V).OrdinaryFibres := by
  apply (V).ordinary_fibres_of_absolute_degree
  intro i
  obtain ⟨_,_,_,_,_,⟨_,_,_,cert⟩,_⟩ := W.selection i
  exact cert.1

theorem active_lifts (i : ℕ) :
    ∃ P : ((V).round i).selected.A →+* Ω₀, P ((V).round i).selected.H'=0 := by
  apply (V).selected_active_of_initial W.ordinary_fibres _ i
  change ∃ P : ((V).state 0).base.A →+* Ω₀, P ((V).state 0).base.endpoint=0
  rw [W.start]
  obtain ⟨P,hP⟩ := active_point p d ℓ b hl hb
  exact ⟨P,hP (Ideal.subset_span (Set.mem_insert _ _))⟩

theorem internal_radical (i : ℕ) : ((V).markedIdealAt i).IsRadical := by
  let e := (V).stageEquiv i
  have h := ((V).state i).radical_of_absolute _ (W.geometric i).integral (W.geometric i).residual
  let I : Ideal ((V).ring i) := ((V).state i).J
  change (I.map e.toRingHom).IsRadical
  have hr : (I.comap e.symm.toRingHom).IsRadical := h.comap _
  exact (Ideal.map_comap_of_equiv (I := I) e).symm ▸ hr

theorem pole_on_stage (i : ℕ) :
    ∃ val : Valuation (FractionRing ((V).stage i)) ℤᵐ⁰,
      ∀ a : (V).stage i, ¬IsIntegral (ZMod p) (a : (V).unionRing) →
        0 < (val (algebraMap _ _ a)).log := by
  let Z := (V).state i
  let G := MixedCommonImage.Stage Ω₀ Z.base.A
  let v := W.geometric i
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let := absoluteTower hl Z
  let := v.normal
  let := v.finite
  let := v.separable
  let : Algebra (ZMod p) G := .compHom G (algebraMap (ZMod p) Ω₀)
  have := IsScalarTower.of_algebraMap_eq (R := ZMod p) (S := Ω₀) (A := G) fun _ => rfl
  let j : (V).stage i →ₐ[(ZMod p)] G := asPrimeAlgHom (p := p) ((oldMap Ω₀ Z.base.A).comp ((V).stageEquiv i).symm.toRingHom)
  have inj : Function.Injective j := by
    intro x y eq
    exact ((V).stageEquiv i).symm.injective (Subtype.ext (congrArg (fun z : G => (z:U₀)) eq))
  obtain ⟨val,hh⟩ := arithmetic_pole_of_boundary (ι := ι₀) (k := Ω₀) j inj v.boundary.choose v.boundary.choose_spec.1
  let g := asPrimeAlgHom (p := p) ((V).stage i).subtype
  exact ⟨val,fun x hx => hh x (fun h => hx ((isIntegral_algHom_iff g Subtype.val_injective).mpr h))⟩

theorem zero_integral (x : (V).unionRing) (hx : x≠0) (hz : (L).degree x = 0) :
    IsIntegral (ZMod p) x := by
  obtain ⟨i,mem⟩ := (V).stage_cover x
  let a : (V).ring i := ⟨x,mem⟩
  have ea : (V).intoUnion i a=x := rfl
  let Z := (V).state i
  let G := MixedCommonImage.Stage Ω₀ Z.base.A
  let v := W.geometric i
  let := absoluteAlgebra hl Z
  let := absoluteFaithful hl Z
  let := absoluteTower hl Z
  let := v.normal
  let := v.finite
  let := v.separable
  let : Algebra (ZMod p) G := .compHom G (algebraMap (ZMod p) Ω₀)
  have := IsScalarTower.of_algebraMap_eq (R := ZMod p) (S := Ω₀) (A := G) fun _ => rfl
  let j := asPrimeAlgHom (p := p) (oldMap Ω₀ Z.base.A)
  have inj : Function.Injective j := fun _ _ he => Subtype.ext (congrArg (fun z : G => (z:U₀)) he)
  have hn : j a ≠ 0 := fun he => hx (Subtype.ext (congrArg (fun z : G => (z:U₀)) he))
  have eq := nativeLength_on_raw hl hb V W.geometric i a
  rw [ea,hz] at eq
  have hzero : size (ι := ι₀) (k := Ω₀) G (j a)=0 :=
    (mul_eq_zero.mp eq.symm).resolve_left (by positivity)
  have alg := MixedSizeConstants.isAlgebraic_of_size_zero G v.boundary.choose v.boundary.choose_spec.1 _ hn hzero
  let g := asPrimeAlgHom (p := p) ((V).intoUnion i)
  have ginj : Function.Injective g := Subring.inclusion_injective (le_iSup (V).ring i)
  exact (isIntegral_algHom_iff g ginj).mpr
    ((isIntegral_algHom_iff j inj).mp (isIntegral_trans (j a) alg.isIntegral))

theorem hereditary_of_small_blocks
    (positive : ∀ i, 0 < (L).degree ((V).ratio i))
    (small : ∀ x : (V).unionRing, x≠0 → 0<(L).degree x → HasSmallBlockDivisors L (FinalConstants p (V).C) (V).ratio x)
    (floor : ∀ i (a : (V).stage i), a≠0 → a ∈ (V).markedIdealAt i → (5:ℝ)*ℓ/16 ≤ (L).degree (a : (V).unionRing)) :
    Factorization.IsHereditarilyAtomic (V).unionRing := by
  let : Algebra.FiniteType ℤ (MarkedSeed.ring p d ℓ b hl) := finite_type p d ℓ b hl hb
  let (i : ℕ) : Algebra.FiniteType (ZMod p) ((V).stage i) := by
    have : Algebra.FiniteType ℤ ((V).ring i) :=
      MixedRoundPreparation.finiteType_of_inclusion ((V).state i).base.inc ((V).state i).base.finiteA
    have finite : Algebra.FiniteType (ZMod p) ((V).ring i) := by
      apply RingHom.finiteType_algebraMap.mp
      apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
      rw [Subsingleton.elim ((algebraMap (ZMod p) ((V).ring i)).comp (algebraMap ℤ (ZMod p))) (algebraMap ℤ ((V).ring i))]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    exact finite.equiv (asPrimeAlgEquiv ((V).stageEquiv i))
  let (i : ℕ) : IsIntegrallyClosed ((V).stage i) := IsIntegrallyClosed.of_equiv
    (h := ((V).state i).base.normal_of_geometric (W.geometric i).integral (W.geometric i).normal) ((V).stageEquiv i)
  have inside (i : ℕ) (x : U₀) (job : W.job i=some x) : x ∈ (V).unionRing := by
    obtain ⟨_,_,t,ht,_,_⟩ := W.eligible_at i x job
    exact ht ▸ (le_iSup (V).ring i t.property)
  apply (V).hereditary_of_refined_children L positive small W.ordinary_fibres W.active_lifts
    (fun i => (W.pole_on_stage i).choose) (fun i => (W.pole_on_stage i).choose_spec) W.internal_radical
    ((5:ℝ)*ℓ/16) floor (fun i => subringFraction ((V).stage_mono (Nat.le_succ i))) (fun i => subringFraction_old _)
    W.internal_separable ((V).jobInUnion W.job inside)
  · apply (V).fair_in_union L _ W.job (fun i => eligible hl ((V).state i)) inside _ W.fair
    intro i a hs prim
    refine ⟨(W.geometric i).normal,(W.geometric i).finite,a,rfl,?_,prim⟩
    rw [nativeLength_on_raw hl hb V W.geometric i a] at hs
    exact canonical_size_at_repair hl hs
  · intro i x job
    obtain ⟨_,h⟩ := W.served i x (((V).jobInUnion_eq W.job inside i x).mp job)
    exact h.1
  · exact W.zero_integral
  · exact (V).elementwise_return a ha (fun i => (W.selection i).2.1) (W.geometric 0).projection
      (fun i => (W.selection i).2.2.1) L positive W.zero_integral small

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed.FairRun

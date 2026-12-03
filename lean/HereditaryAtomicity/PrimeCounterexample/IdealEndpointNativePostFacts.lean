import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRepairFinal
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeConstruction

/-! # The actual post-ordinary repair on the final constant model -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedPoints MixedCommonImage MixedGeometricSeed MixedDivisorDegree MixedPrincipalSize
  IdealEndpointGap IdealEndpointGluing AffinePerfection MixedAffineFormula CharTwoCounterexample.SmallDivisorDescent
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra

variable {p d ℓ b i j : ℕ} [Fact p.Prime] {hl : 0<ℓ} {hb : 1<b} {hℓb : ℓ≤b}
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => U p d
local instance nativePostFactsInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {ρ : Type} [Fintype ρ] {a : ρ → MarkedSeed.ring p d ℓ b hl} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
    (W : FairRun hl hb hℓb a ha (onlineRequests p d hl hb))
local notation "V" => W.run
local notation "K∞" => FinalConstants p W.run.C
local notation "R₀" => Seed ι₀ K∞
local instance nativePostFactsInstance2 : Algebra K∞ U₀ := ((V).unionRing.subtype.comp (V).scalar).toAlgebra
local notation "act" => final_action hl hb W.run

private def postFacts
    (Z Z' : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i) (w : Geometry hl hb Z')
    (inc : Z.base.A ≤ Z'.base.A) : Prop :=
  let C := MixedCommonImage.Stage K∞ Z.base.A
  let D := MixedCommonImage.Stage K∞ Z'.base.A
  letI := finalChartAlgebra K∞ inc
  (∀ I : Ideal C, I.IsRadical → (I.map (algebraMap C D)).IsRadical) ∧
    ∀ z : D, constantValue w K∞ act z < 1 → (z:U₀) ∈ C

theorem FairRun.post_facts (hℓ : 16≤ℓ) (i : ℕ) :
    postFacts W ((V).round i).selected.next ((V).state (i+1))
      (W.geometric (i+1)) ((V).ordinary_le_next i) := by
  let Y := ((V).round i).selected
  let P := (V).post i
  suffices h : ∀ w : Geometry hl hb ((V).state (i+1)), ∀ h : Y.A ≤ ((V).state (i+1)).base.A,
      postFacts W Y.next ((V).state (i+1)) w h by
    exact h (W.geometric (i+1)) ((V).ordinary_le_next i)
  rw [(V).next_eq i]
  cases job : W.job i with
  | none =>
    rw [W.idle i job,Stage.after_identity]
    intro w inc
    constructor
    · intro I hI
      exact (Ideal.map_id I).symm ▸ hI
    · exact fun z _ => z.property
  | some x =>
    obtain ⟨w₀,s⟩ := W.served i x job
    intro w _
    exact repair_final_facts w₀ w K∞ act (le_iSup (V).C i) hℓ x s

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

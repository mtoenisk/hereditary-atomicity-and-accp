import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativePreparation
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeRepair
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFairIdle
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedRank

/-! # The fair arithmetic tower with one marked invertible ideal -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedRoundPreparation MixedGeometricSeed IdealEndpointSeed MixedCommonImage
open scoped MixedPrimeAlgebra

variable {p d ℓ b : ℕ} [Fact p.Prime] (hl : 0 < ℓ) (hb : 1 < b) (hℓb : ℓ ≤ b)
local notation "Ω₀" => ConstantClosure p
local notation "S₀" => ring p d ℓ b hl
local notation "U₀" => U p d
local notation "ι₀" => Option (Fin d)
local notation "u₀" => retained p d ℓ b hl hb
local notation "I₀" => ideal p d ℓ b hl hb
local instance nativeRunInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {ρ : Type} [Fintype ρ] (a : ρ → ring p d ℓ b hl) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)

/-- A native fair run keeps the witnesses for every actual affine state and
ordinary component. Its repair field, polynomial, and children are all
those selected after the corresponding finite requests. -/
structure FairRun (requests : ∀ i (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i), Finset (Z.base.A →+* (ConstantClosure p))) where
  run : IdealEndpointAdaptiveTower.Run p u₀ hl
  geometric : ∀ i, Geometry hl hb (run.state i)
  job : ℕ → Option U₀
  start : run.state 0 = initial p d ℓ b hl hb hℓb
  selection : ∀ i, OrdinaryGood hl hb (run.state i) (geometric i) a ha
    (requests i (run.state i)) (run.round i)
  idle : ∀ i, job i = none → run.post i = Refinement.identity _
  served : ∀ i x, job i = some x → ∃ w : Geometry hl hb (run.round i).selected.next,
    Served hl hb (run.round i).selected.next (run.post i) w x
  eligible_at : ∀ i x, job i = some x → eligible hl (run.state i) x
  once : ∀ i j x, job i = some x → job j = some x → i=j
  fair : ∀ x, (∃ j, ∀ i ≥ j, eligible hl (run.state i) x) → ∃ i, job i = some x

set_option maxHeartbeats 1200000 in
/-- Existence with an arbitrary online finite list of arithmetic divisor
registrations at every stage. The lists are fixed before any coefficients
or extension field at that stage have been selected. -/
theorem exists_fair_marked_run
    (requests : ∀ i (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i), Finset (Z.base.A →+* (ConstantClosure p)))
    (htame : ¬p ∣ ℓ) (start : Geometry hl hb (initial p d ℓ b hl hb hℓb)) :
    Nonempty (FairRun hl hb hℓb a ha requests) := by
  let : Countable Ω₀ := countable_of_algebraic (ZMod p) Ω₀
  let D := MvPolynomial ι₀ Ω₀
  let : Countable D := CharTwoCounterexample.Schedule.countable_of_finiteType Ω₀ D
  let : Countable (FractionRing D) := (IsLocalization.mk'_surjective (S := FractionRing D) (nonZeroDivisors D)).countable
  let : Countable U₀ := countable_of_algebraic (FractionRing D) U₀
  let accept (i : ℕ) (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i) (v : Geometry hl hb Z) (r : Round Z u₀) :=
    OrdinaryGood hl hb Z v a ha (requests i Z) r
  let served (i : ℕ) (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i) (r : Round Z u₀) (x : U₀)
      (P : Refinement r.selected.next.base) := ∃ w : Geometry hl hb r.selected.next,
        Served hl hb r.selected.next P w x
  obtain ⟨V,v,job,hstart,selection,idle,service,elig,once,fair⟩ := exists_fair_run_with_idle
    (u := u₀) hl (fun _ Z => Geometry hl hb Z) (initial p d ℓ b hl hb hℓb) start
    (fun _ Z => eligible hl Z) accept served
    (fun i Z v => prepare_ordinary hl hb Z v a ha (requests i Z) hℓb htame) (by
      intro i Z v r good x hx
      obtain ⟨_,_,_,_,_,⟨z,_,_,cert⟩,w,_⟩ := good
      let := absoluteAlgebra hl Z
      let := absoluteFaithful hl Z
      have sep := r.selected.separable_of_geometry v.integral cert
      have qualifies := eligible_mono hl hb Z r.selected.next v w r.selected.inc sep x hx
      obtain ⟨P,hh,hnext⟩ := serve_job hl hb r.selected.next w x qualifies
      exact ⟨P,⟨w,hh⟩,hnext⟩)
  exact ⟨⟨V,v,job,hstart,selection,idle,service,elig,once,fair⟩⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

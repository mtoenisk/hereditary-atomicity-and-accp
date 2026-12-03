import HereditaryAtomicity.PrimeCounterexample.InterleavedMovingSeed
import HereditaryAtomicity.PrimeCounterexample.NonnormalPairedFrobenius

/-! # A compatible chart and the power of its coordinate in the original seed -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial WithZero

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {F G : IntermediateField k Ω}

/-- The moving field parameter always has a positive power equal to the
original seed. Its normalized place is the specified physical valuation. -/
def EmbeddedMovingChart (F : IntermediateField k Ω) (v : Valuation F ℤᵐ⁰) (seed : Ω) : Prop :=
  ∃ C : MovingPoleChart (k := k) F, C.valuation=v ∧ ∃ N : ℕ, 0<N ∧ (C.coordinate:Ω)^N=seed

theorem EmbeddedMovingChart.pureStep {seed : Ω} {v : Valuation F ℤᵐ⁰} {w : Valuation G ℤᵐ⁰}
    (C : EmbeddedMovingChart F v seed) (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing Ω p]
    (d : ℕ) (hc : ∀ a : k,a^(p^d)=a) (field : G=F.comap (constantFixingFrobenius p d hc))
    (res : ∀ (a : F) (b : G), (a:Ω)=(b:Ω) → w b=(v a)^(p^d)) :
    EmbeddedMovingChart G w seed := by
  subst G
  obtain ⟨chart,rfl,N,hN,power⟩ := C
  refine ⟨chart.root p F d hc,?_,p^d*N,Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos d) hN,?_⟩
  · ext a
    rw [MovingPoleChart.root_valuation]
    apply (pow_left_inj₀ zero_le zero_le (pow_ne_zero d (Fact.out : p.Prime).ne_zero)).mp
    rw [← res (rootCoordinateFieldEquiv p F d hc a) (a^(p^d)) rfl,map_pow]
  · rw [pow_mul,MovingPoleChart.root_coordinate,power]

theorem EmbeddedMovingChart.separableStep {seed : Ω} {v : Valuation F ℤᵐ⁰} {w : Valuation G ℤᵐ⁰}
    (C : EmbeddedMovingChart F v seed) (inc : F≤G) (sur : Function.Surjective w) :
    letI := (IntermediateField.inclusion inc).toRingHom.toAlgebra
    FiniteDimensional F G → Algebra.IsSeparable F G →
    (∀ a : F,w (IntermediateField.inclusion inc a)=(v a)^Module.finrank F G) →
    EmbeddedMovingChart G w seed := by
  let := (IntermediateField.inclusion inc).toRingHom.toAlgebra
  intro finite sep res
  let : IsScalarTower k F G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨chart,rfl,N,hN,power⟩ := C
  obtain ⟨T,hT,hval⟩ := chart.separable_extension w sur res
  exact ⟨T,hval,N,hN,hT ▸ power⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

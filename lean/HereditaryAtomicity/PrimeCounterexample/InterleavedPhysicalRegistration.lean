import HereditaryAtomicity.PrimeCounterexample.InterleavedPhysicalGeometry
import HereditaryAtomicity.PrimeCounterexample.InterleavedRegisteredFunctions

/-! # A choice of ordinary cutoff on the actual post-pure order -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial RatFunc WithZero

variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω]
local notation "k" => ZMod p

/-- A fixed ambient numbering registers the same dividend in every later raw order. -/
def PhysicalStage.registered (S : PhysicalStage p C Ω) (code : Ω ↪ ℕ) (i : ℕ) : Finset S.raw :=
  registeredFunctions code ⟨fun a => ((a:S.fields.arithmetic):Ω),Subtype.val_injective.comp Subtype.val_injective⟩ i

/-- Each raw order maps into the normalization computed over the original seed. -/
def PhysicalStage.rawToNormalization (S : PhysicalStage p C Ω) :
    S.raw →ₐ[k[X]] integralClosure k[X] S.fields.arithmetic := by
  let : Module.Finite k[X] S.raw := S.finiteRaw
  exact Subalgebra.inclusion (fun a ha => (Algebra.IsIntegral.isIntegral (⟨a,ha⟩ : S.raw)).map S.raw.val)

theorem PhysicalStage.mem_registered (S : PhysicalStage p C Ω) (code : Ω ↪ ℕ) (i : ℕ) (a : S.raw) :
    a ∈ S.registered code i ↔ code ((a:S.fields.arithmetic):Ω) ≤ i :=
  mem_registeredFunctions ..

variable [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]

/-- The complete round can ask for this cutoff before choosing its exponents.
Its affine multiplicities are computed after the pure stage has been selected. -/
def registeredOrdinaryCut (code : Ω ↪ ℕ) (i : ℕ) (S : PhysicalStage p C Ω) : ℕ := by
  letI := (physical_normalization_geometry S).2.2.2
  exact postPureRoundCut S.rawToNormalization.toRingHom (S.registered code i) i
    (S.boundary.comap (Subfield.inclusion S.fields.contains))


end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

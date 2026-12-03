import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricInvariant
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunPair
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointConstantDescent

/-! # The fixed marked ideal on the raw arithmetic union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open MixedAdaptiveTower MixedCommonImage
open scoped TensorProduct

variable {p ℓ i s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {hl : 0 < ℓ}
local notation "Ω₀" => ConstantClosure p

/-- Descent of any ideal along the actual embedding of an arithmetic state
in its model over the absolute constants. -/
theorem Stage.radical_of_absolute (Z : Stage p S ℓ i) (I : Ideal Z.base.A)
    (tensor : Z.base.geometricallyIntegral) (red : (I.map (oldMap Ω₀ Z.base.A)).IsRadical) :
    I.IsRadical := by
  let := Z.base.ambientAlgebra
  let := Z.base.coefficientAlgebra
  let := Z.base.ambientTower
  let := Z.base.coefficientTower
  let : IsDomain (Ω₀ ⊗[Z.base.k] Z.base.A) := tensor
  let : Algebra.IsIntegral Z.base.k Ω₀ := Algebra.IsIntegral.tower_top (ZMod p)
  let e := stageEquiv Ω₀ Z.base.k Z.base.A
  apply IdealEndpointGluing.radical_of_geometric_equiv e
  have incl : e.toRingHom.comp
      (Algebra.TensorProduct.includeRight : Z.base.A →ₐ[Z.base.k] Ω₀ ⊗[Z.base.k] Z.base.A).toRingHom =
      oldMap Ω₀ Z.base.A :=
    RingHom.ext fun x => Subtype.ext (stageEquiv_one_tmul Ω₀ Z.base.k Z.base.A x)
  rwa [incl]

variable (V : IdealEndpointAdaptiveTower.Run p u hl) (I : Ideal S)

theorem Run.radical_stages (initial : (V.state 0).fixedIdeal I = (V.state 0).J)
    (red : ∀ i, ((V.state i).fixedIdeal I).IsRadical) (i : ℕ) :
    ((V.state 0).J.map (Subring.inclusion (V.increasing (Nat.zero_le i)))).IsRadical := by
  rw [←initial]
  let f : S →+* V.ring 0 := Subring.inclusion (V.state 0).base.inc
  let g := Subring.inclusion (V.increasing (Nat.zero_le i))
  change ((I.map f).map g).IsRadical
  rw [Ideal.map_map]
  exact red i

theorem Run.radical_seed_pair (initial : (V.state 0).fixedIdeal I = (V.state 0).J)
    (tensor : ∀ i, (V.state i).base.geometricallyIntegral)
    (red : ∀ i, (((V.state i).fixedIdeal I).map (oldMap Ω₀ (V.ring i))).IsRadical) :
    (V.residual 0).IsRadical :=
  V.radical_zero fun i => ⟨i,le_rfl,V.radical_stages I initial
    (fun j => (V.state j).radical_of_absolute _ (tensor j) (red j)) i⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

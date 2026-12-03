import HereditaryAtomicity.PrimeCounterexample.TwoEndpointChosenTags
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticState
import HereditaryAtomicity.PrimeCounterexample.ChainBlocks
import HereditaryAtomicity.PrimeCounterexample.MixedProportionalConstants

/-! # Descent of block scalars from the geometric closure to the final arithmetic constants -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower

open scoped TensorProduct

namespace Adaptive.History
open MixedAdaptiveTower MixedRoundPreparation MixedPoints CharTwoCounterexample
variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {eligible : (i : ℕ) → Adaptive.State p S i → U → Prop}
    (V : History u eligible)
local notation "Ω" => ConstantClosure p

/-- A geometric scalar quotient in the directed arithmetic union is a
member of some actual finite field of constants of that history. -/
theorem scalar_mem_final (tensor : ∀ i, (V.stage i).toBase.geometricallyIntegral)
    {a b : V.run.domain} (hb : b ≠ 0) (c : Ω)
    (eq : (a : U) = algebraMap Ω U c * (b : U)) : c ∈ FinalConstants p V.C := by
  classical
  obtain ⟨i₁,ha₁⟩ := (StageUnion.mem_ring V.run.rings).mp a.property
  obtain ⟨i₂,hb₂⟩ := (StageUnion.mem_ring V.run.rings).mp b.property
  let i := max i₁ i₂
  have ha := V.run.mono (Nat.le_max_left i₁ i₂) ha₁
  have hbm := V.run.mono (Nat.le_max_right i₁ i₂) hb₂
  let Z := (V.stage i).toBase
  let := Z.ambientAlgebra
  let := Z.coefficientAlgebra
  let := Z.ambientTower
  let := Z.coefficientTower
  let : Algebra.IsIntegral Z.k Ω := Algebra.IsIntegral.tower_top (ZMod p)
  have : IsDomain (Ω ⊗[Z.k] Z.A) := tensor i
  obtain ⟨z,hz⟩ := MixedCommonImage.scalar_of_proportional (k := Z.k) Z.A c ⟨a,ha⟩ ⟨b,hbm⟩
    (by intro h; exact hb (Subtype.ext (congrArg (fun t : Z.A => (t : U)) h))) eq
  apply le_iSup V.C i
  rw [V.C_eq]
  apply V.run.constants (Nat.le_succ i)
  exact hz ▸ z.property

/-- Descend the small-divisor conclusion itself. The geometric union may
contain the whole algebraic closure of the prime field and can therefore
be strictly larger than the arithmetic union. -/
theorem small_blocks_of_geometric (tensor : ∀ i, (V.stage i).toBase.geometricallyIntegral)
    {D : Type*} [CommRing D] [IsDomain D] [Algebra Ω D] (g : V.run.domain →+* D) (j : D →ₐ[Ω] U)
    (hj : ∀ a, j (g a) = (a : U)) (L : NonnegativeAdditiveLength V.run.domain)
    (L' : NonnegativeAdditiveLength D) (degree : ∀ a, L'.degree (g a) = L.degree a)
    (t : ℕ → D) (ht : ∀ i, t i = g (V.run.y i))
    {w : V.run.domain} (small : HasSmallBlockDivisors L' Ω t (g w)) :
    HasSmallBlockDivisors L (FinalConstants p V.C) V.run.y w := by
  obtain ⟨R,ε,hε,hs⟩ := small
  refine ⟨R,ε,hε,?_⟩
  intro y hy hpos hcut
  obtain ⟨I,n,c,hc,he,hn⟩ := hs (g y) (map_dvd g hy) ((degree y).symm ▸ hpos) ((degree y).symm ▸ hcut)
  let b := ∏ i ∈ I, (V.run.y i)^(n i)
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (fun h =>
    (V.choice i).chosen.y_ne ((V.chosen_y i).trans (congrArg Subtype.val h)))
  have eb : g b = ∏ i ∈ I, t i ^ n i := by simp only [b,map_prod,map_pow,ht]
  change g y = algebraMap Ω D c * ∏ i ∈ I, t i ^ n i at he
  rw [← eb] at he
  have eq : (y : U) = algebraMap Ω U c * (b : U) := by
    simpa only [map_mul,AlgHom.commutes,hj] using congrArg j he
  have mem := V.scalar_mem_final tensor hb c eq
  exact ⟨I,n,⟨c,mem⟩,fun h => hc (congrArg Subtype.val h),Subtype.ext eq,hn⟩

end Adaptive.History
end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower

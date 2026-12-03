import HereditaryAtomicity.PrimeCounterexample.TwoEndpointChosenSeparation
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointBlockPrefix
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointTaggedValue
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSeedProjection
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveProjection

/-! # Frobenius return on the selected alternating arithmetic history -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

open MixedAdaptiveTower MixedRoundPreparation MixedProjection MixedPoints TwoEndpointProjection
open scoped MixedPrimeAlgebra

variable {p s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {eligible : (i : ℕ) → Adaptive.State p S i → U → Prop}
    (V : History u eligible)

/-- The integer reserved before choosing the exponents controls the valuation
of each actual generator of the post-preparation ring. -/
def BoundedTags (i : ℕ) : Prop := ∀ (W : ValuationSubring U) (j : ℕ), j ∈ (V.choice i).data.T.slots →
  W.valuation ((V.choice i).data.T.a j : U) ≤ max (W.valuation ((V.beforeOrdinary i).endpoint : U))
    (transverseMaximum W.valuation (fun l => (u l : U))) ^ (V.choice i).data.request.generatorBound

local instance : Algebra (FinalConstants p V.C) U :=
  ((algebraMap (ConstantClosure p) U).comp (FinalConstants p V.C).val.toRingHom).toAlgebra

def ambient : V.run.domain →ₐ[FinalConstants p V.C] U := ⟨V.run.domain.toSubring.subtype,fun _ => rfl⟩

theorem old_endpoint (i : ℕ) : ((V.tagged i).e : V.run.domain) = V.run.ep i (colour i) :=
  Subtype.ext ((V.choice i).before.keep _)

theorem seed_integral : V.seedInDomain.IsIntegral := by
  intro z
  obtain ⟨i,⟨b,hb⟩⟩ := V.prepared_cover z
  rw [← hb]
  exact ((V.seedFinite i).to_isIntegral b).map (V.incPrepared i)

/-- Every non-ACCP subring receives a Frobenius power of every element of
this selected alternating union. The marked-point arithmetic and the
valuation equations used for finite projection both come from its choices. -/
theorem elementwise_return [CharP V.run.domain p] [Algebra (ZMod p) V.run.domain]
    {ρ : Type*} [Fintype ρ] {a : ρ → S} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
    (list : V.IncludesSeedMarks a ha)
    (hdiff : (V.stage 0).marked.endpoint true = (V.stage 0).marked.endpoint false-1)
    (seed : ∀ c, Algebra.IsIntegral (Algebra.adjoin (FinalConstants p V.C)
      (insert (V.run.ep 0 c) (Set.range (V.seedInDomain ∘ u)))) V.run.domain)
    (bound : ∀ i, V.BoundedTags i) (L : NonnegativeAdditiveLength V.run.domain)
    (hc : ∀ z : V.run.domain, z ≠ 0 → L.degree z = 0 → IsIntegral (ZMod p) z)
    (hy : ∀ i, 0 < L.degree (V.run.y i))
    (small : ∀ z : V.run.domain, z ≠ 0 → 0 < L.degree z →
      HasSmallBlockDivisors L (FinalConstants p V.C) V.run.y z)
    (B : Subring V.run.domain) (hB : ¬ WfDvdMonoid B) (z : V.run.domain) : ∃ n, z^(p^n) ∈ B := by
  apply elementwise_return_of_ordered_blocks p L V.run.y hc hy small _ (V.separates list hdiff) B hB z
  intro r b hb
  refine ⟨s+2,TwoEndpointProjection.integral_block_prefix p V.ambient Subtype.val_injective
    (V.seedInDomain ∘ u) V.θ V.theta_injective colour (fun c i => V.run.ep i c) V.run.y V.N
    (fun i => (V.tagged i).m) seed (fun i _ h => V.run.keep i h) ?_ V.slope b hb⟩
  intro W hk i
  let d := (V.choice i).data
  have hd : d.request.generatorBound < d.weights.N := by
    have := d.weights.generator
    have := d.weights.positive
    omega
  have hm : 4*d.request.generatorBound ≤ d.weights.m := by have := d.weights.m_large; omega
  have hH : 2*d.T.height < d.weights.m := by have := d.weights.m_large; omega
  have hN : d.weights.N ≤ d.weights.m := by have := d.weights.shallow; omega
  have h := (V.tagged i).valueStep V.ambient W hk (V.seedInDomain ∘ u) (V.θ i)
    (V.tagged_rhs i) hd hm hH hN d.weights.n_large (bound i W)
  rw [V.old_endpoint] at h
  exact h

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

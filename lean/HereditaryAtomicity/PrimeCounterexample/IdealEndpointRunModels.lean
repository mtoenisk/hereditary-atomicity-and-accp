import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveConstants
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricImage
import HereditaryAtomicity.PrimeCounterexample.MixedUnionSize

/-! # The final coefficient models of the marked run

Adjoining all final constants to every individual arithmetic stage leaves the
directed union equal to the original subring of the common field. Thus the
principal norm sizes, local divisor estimates and affine arithmetic points
refer to one ring.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

open MixedPoints MixedGeometricImage MixedDivisorDegree CharTwoCounterexample.StageUnion

variable {p ℓ s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (MixedAdaptiveTower.ConstantClosure p) U]
  {S : Subring U} {u : Fin s → S} {hℓ : 0 < ℓ} (V : IdealEndpointAdaptiveTower.Run p u hℓ)

local notation "k∞" => FinalConstants p V.C
local instance runModelsInstance1 : Algebra k∞ U := (V.unionRing.subtype.comp V.scalar).toAlgebra

def rawRings : ℕ →o Subring U := ⟨V.ring,V.increasing⟩

/-- Every scalar in the final constants is already on a specific arithmetic stage. -/
theorem final_scalar_at (a : k∞) : ∃ i, algebraMap k∞ U a ∈ V.ring i :=
  V.stage_cover (V.scalar a)

variable {R : Type*} [CommRing R] [Algebra R U]
variable (known : ∀ z : R, algebraMap R U z ∈ Algebra.adjoin (FinalConstants p V.C) (V.ring 0 : Set U))

/-- Finite affine models over any fixed base already present at stage zero. -/
def finalModels (known : ∀ z : R, algebraMap R U z ∈ Algebra.adjoin (FinalConstants p V.C) (V.ring 0 : Set U)) : ℕ →o Subalgebra R U :=
  geometricTower (S := R) (l := k∞) V.rawRings (fun i z => Algebra.adjoin_mono (V.increasing (Nat.zero_le i)) (known z))

theorem finalModels_union : (CharTwoCounterexample.StageUnion.ring (V.finalModels known)).toSubring = V.unionRing := by
  let A := V.finalModels known
  have hunion := iSup_geometricImages (l := k∞) V.rawRings V.final_scalar_at
  ext x
  rw [show x ∈ (CharTwoCounterexample.StageUnion.ring A).toSubring ↔ x ∈ CharTwoCounterexample.StageUnion.ring A from Iff.rfl,mem_ring]
  change (∃ i, x ∈ Algebra.adjoin k∞ (V.ring i : Set U)) ↔ x ∈ V.unionRing
  rw [← show (⨆ n, (Algebra.adjoin k∞ (V.ring n : Set U)).toSubring) = V.unionRing from hunion]
  have inc : Monotone fun j => (Algebra.adjoin k∞ (V.ring j : Set U)).toSubring :=
    fun _ _ h => Algebra.adjoin_mono (V.increasing h)
  exact (Subring.mem_iSup_of_directed (Monotone.directed_le inc)).symm

def finalModelsEquiv : CharTwoCounterexample.StageUnion.ring (V.finalModels known) ≃+* V.unionRing :=
  RingEquiv.subringCongr (V.finalModels_union known)

@[simp] theorem finalModelsEquiv_coe (x : CharTwoCounterexample.StageUnion.ring (V.finalModels known)) :
    (V.finalModelsEquiv known x : U) = x := rfl

section
variable {ι : Type*} [Algebra (Seed ι (FinalConstants p V.C)) U]
  (h₀ : ∀ z : Seed ι (FinalConstants p V.C), algebraMap _ U z ∈ Algebra.adjoin (FinalConstants p V.C) (V.ring 0 : Set U))
  [∀ i, IsIntegrallyClosed (V.finalModels h₀ i)] [∀ i, Module.Finite (Seed ι (FinalConstants p V.C)) (V.finalModels h₀ i)]
  [∀ i, FaithfulSMul (Seed ι (FinalConstants p V.C)) (V.finalModels h₀ i)]

/-- The length of the arithmetic union is the normalized principal norm
degree on its final-constant models, in the marked scale ℓ/16. -/
def markedLength
  (h₀ : ∀ z : Seed ι (FinalConstants p V.C), algebraMap _ U z ∈ Algebra.adjoin (FinalConstants p V.C) (V.ring 0 : Set U))
  [∀ i, IsIntegrallyClosed (V.finalModels h₀ i)] [∀ i, Module.Finite (Seed ι (FinalConstants p V.C)) (V.finalModels h₀ i)]
  [∀ i, FaithfulSMul (Seed ι (FinalConstants p V.C)) (V.finalModels h₀ i)] : NonnegativeAdditiveLength V.unionRing where
  degree x := ((ℓ : ℝ)/16) * (MixedUnionSize.length (V.finalModels h₀)).degree ((V.finalModelsEquiv h₀).symm x)
  nonneg a ha := mul_nonneg (by positivity) ((MixedUnionSize.length _).nonneg _
    ((map_ne_zero_iff _ (V.finalModelsEquiv h₀).symm.injective).mpr ha))
  map_mul a b ha hb := by
    rw [map_mul,(MixedUnionSize.length _).map_mul _ _
      ((map_ne_zero_iff _ (V.finalModelsEquiv h₀).symm.injective).mpr ha)
      ((map_ne_zero_iff _ (V.finalModelsEquiv h₀).symm.injective).mpr hb),mul_add]

theorem markedLength_stage (i : ℕ) (a : V.finalModels h₀ i) :
    (V.markedLength h₀).degree (V.finalModelsEquiv h₀ (inclusion _ i a)) =
      ((ℓ : ℝ)/16)*MixedPrincipalSize.size (ι := ι) (k := k∞) (V.finalModels h₀ i) a := by
  change ((ℓ : ℝ)/16) * _ = _
  rw [RingEquiv.symm_apply_apply,MixedUnionSize.length_inclusion]

end
end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

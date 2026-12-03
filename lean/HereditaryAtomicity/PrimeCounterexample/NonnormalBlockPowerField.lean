import HereditaryAtomicity.PrimeCounterexample.NonnormalPureNormalization
import HereditaryAtomicity.PrimeCounterexample.CurveStagePoints

/-! # The normalized power field of a terminal block

Taking the actual Frobenius image of the postordinary field transfers the
separating root of a block to the block itself. Earlier integral affine
functions with a root on that postordinary field belong to this normalized
power field even when the old raw stages are singular.
-/

namespace HereditaryAtomicity.PrimeCounterexample
open Polynomial OrdinaryPresentation
open scoped Polynomial IntermediateField

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [Algebra k[X] Ω]
    [IsScalarTower k k[X] Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]

/-- Frobenius on normalized affine rings of the postordinary field and
its actual power image. This direction needs no perfection of the ambient
field. -/
noncomputable def normalizationPowerImageEquiv (F : IntermediateField k Ω) (d : ℕ)
    (hc : ∀ c : k,c^(p^d)=c) :
    normalizedInField F ≃ₐ[k] normalizedInField (F.map (constantFixingFrobenius p d hc)) := by
  let φ := constantFixingFrobenius (Ω := Ω) p d hc
  let N := normalizedInField F
  let T := normalizedInField (F.map φ)
  let f := (φ.comp N.val).codRestrict T (fun x =>
    ⟨⟨x,x.property.1,rfl⟩,x.property.2.pow _⟩)
  apply AlgEquiv.ofBijective f
  refine ⟨fun a b h => Subtype.ext (φ.injective (congrArg Subtype.val h)),?_⟩
  intro y
  obtain ⟨x,hx,he⟩ := y.property.1
  have hi : IsIntegral k[X] x := (he ▸ y.property.2).of_pow (pow_pos (Fact.out : p.Prime).pos d)
  exact ⟨⟨x,hx,hi⟩,Subtype.ext he⟩

/-- A root with a nonzero jet gives the unscaled block a nonzero jet on
the normalized rth-power field. -/
theorem block_noncritical_on_power_field (F : IntermediateField k Ω) (d : ℕ)
    (hc : ∀ c : k,c^(p^d)=c) [Algebra.FormallySmooth k (normalizedInField F)]
    (α : normalizedInField F →ₐ[k] AlgebraicClosure k) (g : normalizedInField F)
    (hg : ¬ CriticalAt α g) (h : normalizedInField (F.map (constantFixingFrobenius p d hc)))
    (he : (g : Ω)^(p^d)=(h : Ω)) :
    ¬ CriticalAt (α.comp (normalizationPowerImageEquiv p F d hc).symm.toAlgHom) h := by
  let e := normalizationPowerImageEquiv p F d hc
  have he' : e g=h := Subtype.ext he
  exact he' ▸ CurveSchedule.noncritical_transfer e α g hg

/-- Old affine functions need only possess a field-theoretic root at
the chosen stage: integrality of the original function puts it directly
in the normalized power-image field used for marked stalk recovery. -/
theorem mem_normalized_power_image (F : IntermediateField k Ω) (d : ℕ)
    (hc : ∀ c : k,c^(p^d)=c) {a : Ω} (ha : IsIntegral k[X] a)
    (hroot : ∃ x ∈ F,x^(p^d)=a) :
    a ∈ normalizedInField (F.map (constantFixingFrobenius p d hc)) :=
  ⟨hroot,ha⟩

end HereditaryAtomicity.PrimeCounterexample

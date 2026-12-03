import HereditaryAtomicity.PrimeCounterexample.NonnormalPureTower
import Mathlib.RingTheory.Smooth.Basic

/-! # The normalized curve of a pure stage

A pure depth can be taken divisible by the degree of the current finite
field of constants. Frobenius then identifies the actual affine normalization
of the root field with the old normalization over that field of constants.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial
open scoped Polynomial IntermediateField

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [Algebra k[X] Ω]
    [IsScalarTower k k[X] Ω]

/-- The old field inside the ambient field, intersected with the
integral closure of the seed polynomial ring. -/
noncomputable def normalizedInField (F : IntermediateField k Ω) : Subalgebra k Ω :=
  F.toSubalgebra ⊓ (integralClosure k[X] Ω).restrictScalars k

variable (p : ℕ) [Fact p.Prime] [CharP Ω p]

/-- Frobenius at a constant-fixing depth as an actual algebra map over
the current coefficient field. -/
def constantFixingFrobenius (d : ℕ) (hc : ∀ c : k, c^(p^d)=c) : Ω →ₐ[k] Ω :=
  { iterateFrobenius Ω p d with
    commutes' := fun c => by
      change (algebraMap k Ω c)^(p^d)=algebraMap k Ω c
      rw [← map_pow,hc] }

/-- The integral closure in the entire pure root field is isomorphic
to the preceding integral closure by the indicated power map. -/
noncomputable def pureNormalizationFrobeniusEquiv [PerfectRing Ω p] (F : IntermediateField k Ω)
    (d : ℕ) (hc : ∀ c : k, c^(p^d)=c) :
    normalizedInField (F.comap (constantFixingFrobenius p d hc)) ≃ₐ[k] normalizedInField F := by
  let φ := constantFixingFrobenius (Ω := Ω) p d hc
  let C := normalizedInField (F.comap φ)
  let N := normalizedInField F
  let f := (φ.comp C.val).codRestrict N (fun x =>
    ⟨x.property.1,x.property.2.pow (p^d)⟩)
  apply AlgEquiv.ofBijective f
  refine ⟨fun a b h => Subtype.ext (φ.injective (congrArg Subtype.val h)),?_⟩
  intro y
  obtain ⟨a,ha⟩ := (iterateFrobeniusEquiv Ω p d).surjective (y : Ω)
  change a^(p^d)=(y : Ω) at ha
  have hi : IsIntegral k[X] a := (ha ▸ y.property.2).of_pow (pow_pos (Fact.out : p.Prime).pos d)
  have hF : a^(p^d) ∈ F := ha ▸ y.property.1
  exact ⟨⟨a,hF,hi⟩,Subtype.ext ha⟩

/-- Smoothness of the old normalization transfers across the actual
weighted pure stage, including arbitrarily deep inseparable field steps. -/
theorem smooth_pure_normalization [PerfectRing Ω p] (F : IntermediateField k Ω)
    (d : ℕ) (hc : ∀ c : k, c^(p^d)=c) [Algebra.Smooth k (normalizedInField F)] :
    Algebra.Smooth k (normalizedInField (F.comap (constantFixingFrobenius p d hc))) :=
  Algebra.Smooth.of_equiv (pureNormalizationFrobeniusEquiv p F d hc).symm

/-- Frobenius return of the old normalization into the old order gives
return of the entire new normalization into the weighted order. The
exponents on individual affine functions can differ. -/
theorem pure_normalization_return (F : IntermediateField k Ω) (A B : Subalgebra k Ω) (hAB : A ≤ B)
    (d : ℕ) (hc : ∀ c : k, c^(p^d)=c)
    (hold : ∀ a ∈ normalizedInField F, ∃ n : ℕ, a^(p^n) ∈ A) :
    ∀ a ∈ normalizedInField (F.comap (constantFixingFrobenius p d hc)),
      ∃ n : ℕ, a^(p^n) ∈ B := by
  intro a ha
  obtain ⟨n,hn⟩ := hold (a^(p^d)) ⟨ha.1,ha.2.pow _⟩
  exact ⟨d+n,by rw [pow_add,pow_mul]; exact hAB hn⟩

end HereditaryAtomicity.PrimeCounterexample

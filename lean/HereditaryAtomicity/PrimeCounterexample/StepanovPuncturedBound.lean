import HereditaryAtomicity.PrimeCounterexample.StepanovTwistedPoints
import HereditaryAtomicity.PrimeCounterexample.StepanovPuncturedChart

/-! # Twisted point counts on normal punctured affine curves -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.StepanovAffinePoints

open FunctionField FunctionField.Chart StepanovPuncturedChart
open scoped Polynomial RatFunc

variable (k K : Type*) [Field k] [Fintype k] [Field K] [Algebra k K]
  [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
variable (A Rₜ : Type*) [CommRing A] [IsIntegrallyClosed A]
  [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Algebra A K]
  [IsScalarTower k[X] A K] [IsFractionRing A K] [CommRing Rₜ]
  [Algebra k[X] Rₜ] [Algebra Rₜ A] [htower : IsScalarTower k[X] Rₜ A]
  (t : k[X]) [hlocal : IsLocalization.Away t Rₜ] [hint : Algebra.IsIntegral Rₜ A]
local instance stepanovPuncturedBoundRatFuncDecEq : DecidableEq k⟮X⟯ := Classical.decEq _

include htower hlocal hint

/-- Over the punctured base, integral normality identifies the point count
with a subset of the normalized finite-chart points. The bound is uniform for
the actions of all deck transformations of the rational parameter. -/
theorem exists_punctured_twisted_point_bound (p : ℕ) [Fact p.Prime] [CharP K p]
    (P₀ : PlaceA k K) (h₀ : placeDegree k K P₀ = 1) :
    ∃ g : ℕ, ∀ e : ℕ, g^2 + 3*g + 1 < p^e →
      ∀ (Ω : Type*) [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
        (τ : A ≃ₐ[k[X]] A),
      let S := {f : A →ₐ[k] Ω | ∀ a, f (τ a) = f a ^ (p^e*p^e)}
      S.Finite ∧ S.ncard ≤ p^e*p^e + (2*g+1)*p^e := by
  classical
  obtain ⟨g,H⟩ := exists_twisted_point_bound k K p P₀ h₀
  refine ⟨g, ?_⟩
  intro e he Ω _ _ _ τ S
  let σ := IsFractionRing.fieldEquivOfAlgEquiv k⟮X⟯ K K τ
  have hcompat (a : A) : σ (algebraMap A K a) = algebraMap A K (τ a) :=
    IsFractionRing.fieldEquivOfAlgEquiv_algebraMap k⟮X⟯ K K τ a
  let B := ringOfIntegers k K
  let ι : B →ₐ[k[X]] A := normalizationMap k[X] A K
  let res (f : A →ₐ[k] Ω) : B →ₐ[k] Ω := f.comp (ι.restrictScalars k)
  have hinj : Function.Injective res := by
    intro f g h
    exact AlgHom.coe_ringHom_injective
      ((point_restriction_injective (Rₜ := Rₜ) (t := t) (A := A) (K := K) Ω)
        (congrArg AlgHom.toRingHom h))
  let U := twistedPoints k K Ω σ (p^e*p^e)
  have hU : U.Finite ∧ U.ncard ≤ _ := H e he Ω σ
  have hmaps : Set.MapsTo res S U := by
    intro f hf a
    have ha : ι ((σ.restrictScalars k[X]).mapIntegralClosure a) = τ (ι a) := by
      apply IsFractionRing.injective A K
      calc
        _ = σ (a : K) := algebraMap_normalizationMap k[X] A K _
        _ = σ (algebraMap A K (ι a)) :=
          congrArg σ (algebraMap_normalizationMap k[X] A K a).symm
        _ = _ := hcompat _
    change f (ι _) = f (ι a) ^ _
    rw [ha]
    exact hf (ι a)
  exact ⟨Set.Finite.of_finite_image (hU.1.subset hmaps.image_subset) hinj.injOn,
    (Set.ncard_le_ncard_of_injOn res hmaps hinj.injOn hU.1).trans hU.2⟩

end HereditaryAtomicity.PrimeCounterexample.StepanovAffinePoints

import HereditaryAtomicity.PrimeCounterexample.InterleavedCurveReturn
import HereditaryAtomicity.PrimeCounterexample.NonnormalBoundaryResidue

/-! # Pole data on a raw affine order from its normalized field valuation -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn

open scoped WithZero
variable {k A K : Type*} [Field k] [CommRing A] [IsDomain A] [Field K]
    [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]

/-- Nonnegative poles and a rational residue field on the normalization
give the pole data of the original order. At pole zero, cancellation
with one gives a difference that must vanish in the raw order. -/
def PoleData.ofBoundary (v : Valuation K ℤᵐ⁰)
    (regular : ∀ a : A, a≠0 → 0 ≤ (v (algebraMap A K a)).log)
    (cancel : ∀ x y : K, y≠0 → v x=v y → ∃ c : k, v (x-algebraMap k K c*y)<v x) :
    PoleData k A := by
  let e := FractionRing.algEquiv A K
  let w := v.comap e.toRingHom
  have value (a : A) : w (algebraMap A (FractionRing A) a) = v (algebraMap A K a) :=
    congrArg v (e.commutes a)
  have positive (a : A) (ha : a≠0) : 1 ≤ v (algebraMap A K a) := by
    have hv : v (algebraMap A K a) ≠ 0 := v.ne_zero_iff.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha)
    simpa only [WithZero.log_one] using
      (WithZero.log_le_log one_ne_zero hv).mp (by simpa only [WithZero.log_one] using regular a ha)
  refine ⟨w,fun a ha => (value a).symm ▸ positive a ha,?_,?_⟩
  · intro x y hy hxy
    rw [value,value] at hxy
    have hy₀ : y≠0 := fun h => hy (h ▸ map_zero _)
    obtain ⟨c,hc⟩ := cancel _ _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hy₀) hxy
    refine ⟨c,?_⟩
    rwa [value,value,map_sub,map_mul,← IsScalarTower.algebraMap_apply k A K]
  · intro x hx
    rw [value]
    have xne : x≠0 := fun h => hx ⟨0,(map_zero _).trans h.symm⟩
    refine lt_of_le_of_ne (positive x xne) fun eq => ?_
    obtain ⟨c,hc⟩ := cancel (algebraMap A K x) 1 one_ne_zero (eq.symm.trans v.map_one.symm)
    rw [mul_one,← eq,IsScalarTower.algebraMap_apply k A K,← map_sub] at hc
    have zero : x-algebraMap k A c=0 := by
      by_contra h
      exact hc.not_ge (positive _ h)
    exact hx ⟨c,(sub_eq_zero.mp zero).symm⟩

end HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn

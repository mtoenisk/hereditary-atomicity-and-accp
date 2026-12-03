import HereditaryAtomicity.PrimeCounterexample.BalancedWildGeometricGap

/-! # Wild row estimates at a geometric balanced step

The total loss is fixed before the auxiliary prime and before the choice
of prolongation. The signed basis may therefore be used for a marked ideal
with coefficients taken from the old fraction field.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open IsDedekindDomain HereditaryAtomicity.CharTwoCounterexample

/-- Joint large-prime bounds for old coefficients in any wild balanced
step, at every actual prolongation of the marked boundary prime. -/
theorem eventually_geometric_wild_expansion_bounds {A K R : Type*} (k : Type*) [Field k]
    [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.EssFiniteType k A]
    [Field K] [Algebra A K] [IsFractionRing A K] [CommRing R] [Algebra R K]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
    (v : HeightOneSpectrum A) (f : R) {h : ℕ} (hh : 0 < h)
    (hf : ∀ b : K, b^p ≠ algebraMap R K f) (hpole : 1 < v.valuation K (algebraMap R K f))
    (hH : WithZero.log (v.valuation K (algebraMap R K f)) = (p:ℤ)*h) :
    ∃ (loss : ℚ) (N : ℕ), ∀ L : ℕ, N ≤ L → L.Prime →
      ∀ {B E : Type*} [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
        [Module.IsTorsionFree A B] [Field E] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
        [Algebra B E] [IsFractionRing B E] [IsScalarTower A B E]
        [Algebra R E] [IsScalarTower R K E] (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal],
      let n := smallExponent p L
      ∀ φ : FactorCover.Ring f (p*L-n) n →ₐ[R] E,
        WildExpansionBounds K (FactorCover.normalizedBranchOrder A E w) p L
          (φ (FactorCover.B f (p*L-n) n)) (φ (FactorCover.C f (p*L-n) n))
          (-((n : ℤ)*h)) ((n : ℚ)*h/L) loss := by
  obtain ⟨a, loss, hloss, N, hN⟩ := eventually_wild_gap_data k p v hh hf hpole hH
  refine ⟨((p-1 : ℕ) : ℚ)*loss, N, ?_⟩
  intro L hLN hL B E _ _ _ _ _ _ _ _ _ _ _ _ _ _ w _
  let n := smallExponent p L
  intro _ φ
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  obtain ⟨h7, hpL, hhL, hdom, hobs, hgain, hroom⟩ := hN L hLN hL
  obtain ⟨hc, hh', ht, _⟩ := smallExponent_spec hp.out hL h7
  change (p*L).Coprime n at hc
  change 2*n < p*L at hh'
  change p*L < 3*n at ht
  have hsum : p*L-n+n=p*L := by omega
  apply wild_expansion_bounds_at_prime v w p f hL hpL hh hhL (by omega) (by omega) (by omega)
    hsum hc hpole hH (a^n) φ ?_ hobs loss hloss hgain hroom
  rw [hsum]
  exact hdom

end HereditaryAtomicity.PrimeCounterexample.BalancedCover

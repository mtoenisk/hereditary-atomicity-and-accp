import HereditaryAtomicity.PrimeCounterexample.MixedFiniteSliceChart
import HereditaryAtomicity.PrimeCounterexample.MixedExceptionalSlice
import HereditaryAtomicity.PrimeCounterexample.MixedSlicePointFibers
import HereditaryAtomicity.PrimeCounterexample.MixedSlopeCounting
import HereditaryAtomicity.PrimeCounterexample.MixedSlopeSpread

/-! # Uniform point counts on a fixed four-parameter chart

For a finite étale cover of a principal open of slope space times the time
line, a geometrically integral generic curve gives the sharp bound on a
principal open of slopes. A fixed spanning family bounds every remaining
slope fibre. The constants are chosen over the original field.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedFamilyPointEstimate

open MixedSlicePointFibers
open scoped Polynomial TensorProduct

universe v

variable (k : Type*) [Field k]
variable (T B : Type*) [CommRing T] [CommRing B] [Algebra k B]
  [Algebra (Slopes k) T] [Algebra (Slopes k) B] [IsScalarTower k (Slopes k) B]
  [Algebra (Slopes k)[X] T] [IsScalarTower (Slopes k) (Slopes k)[X] T]
  [Algebra (Slopes k)[X] B] [Algebra T B] [IsScalarTower (Slopes k) T B]
  [IsScalarTower (Slopes k)[X] T B] (h : (Slopes k)[X]) [IsLocalization.Away h T]
  [Module.Finite T B] [Algebra.Etale T B]

include T h

/-- Sum the good and exceptional slice bounds using one nonzero equation for
the exceptional slopes. The bound holds for every finite constant extension. -/
theorem exists_uniform_point_bound_of_open (p : ℕ) [Fact p.Prime] [CharP k p]
    (H : Slopes k) (hH : H ≠ 0)
    (hopen : ∀ {E : Type v} [Field E] [Algebra (Slopes k) E], algebraMap (Slopes k) E H ≠ 0 →
      IsDomain (E ⊗[Slopes k] B)) :
    ∃ g C : ℕ, ∀ (L : Type v) [Field L] [Fintype L] [Algebra k L] (e s : ℕ),
      Fintype.card L = p^e*s → p^e ≤ s → g^2+3*g+1 < p^e →
      Nat.card (B →ₐ[k] L) ≤ (Fintype.card L)^4 + C*(Fintype.card L)^3*s := by
  classical
  let U := Slopes k
  have : Algebra.FinitePresentation U[X] T := IsLocalization.Away.finitePresentation h
  have : Algebra.FiniteType U T := Algebra.FiniteType.trans (S := U[X]) inferInstance inferInstance
  have : Algebra.FiniteType U B := Algebra.FiniteType.trans (S := T) inferInstance inferInstance
  obtain ⟨g, hgood⟩ := MixedFiniteSliceChart.exists_uniform_good_slice_bound U T B h p
  obtain ⟨n, hbad⟩ := MixedExceptionalSlice.exists_uniform_bad_slice_bound U T B h
  refine ⟨g, 2*g+1+n*H.totalDegree, ?_⟩
  intro L _ _ _ e s hq hrs hg
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  rw [card_eq_sum (k := k) B]
  apply MixedSlopeCounting.sum_le H hH (fun v => Nat.card (fiberPoints (k := k) B v)) hrs
    ((pow_pos (Fact.out : Nat.Prime p).pos e).trans_le hrs)
  · intro v hv
    let := (MvPolynomial.aeval v : U →ₐ[k] L).toRingHom.toAlgebra
    have : IsDomain (L ⊗[U] B) := hopen hv
    exact hgood L e s hq hrs hg
  · intro v
    let := (MvPolynomial.aeval v : U →ₐ[k] L).toRingHom.toAlgebra
    exact hbad L

/-- For a geometrically integral generic slope fibre, the exceptional equation
and both point-count constants are uniform in the extension of constants. -/
theorem exists_uniform_point_bound (p : ℕ) [Fact p.Prime] [CharP k p]
    (F Ω : Type*) [Field F] [Algebra (Slopes k) F] [IsFractionRing (Slopes k) F]
    [Field Ω] [IsAlgClosed Ω] [Algebra (Slopes k) Ω] [Algebra F Ω] [IsScalarTower (Slopes k) F Ω]
    [IsDomain (Ω ⊗[Slopes k] B)] :
    ∃ g C : ℕ, ∀ (L : Type v) [Field L] [Fintype L] [Algebra k L] (e s : ℕ),
      Fintype.card L = p^e*s → p^e ≤ s → g^2+3*g+1 < p^e →
      Nat.card (B →ₐ[k] L) ≤ (Fintype.card L)^4 + C*(Fintype.card L)^3*s := by
  let U := Slopes k
  have : Algebra.FinitePresentation U[X] T := IsLocalization.Away.finitePresentation h
  have : Algebra.FiniteType U T := Algebra.FiniteType.trans (S := U[X]) inferInstance inferInstance
  have : Algebra.FiniteType U B := Algebra.FiniteType.trans (S := T) inferInstance inferInstance
  obtain ⟨H, hH, hgeom⟩ := MixedSlopeSpread.exists_principal_open_of_direct_fiber
    (R := U) (F := F) (Ω := Ω) (B := B)
  exact exists_uniform_point_bound_of_open k T B h p H hH (fun hj => hgeom hj)

end HereditaryAtomicity.PrimeCounterexample.MixedFamilyPointEstimate

import HereditaryAtomicity.PrimeCounterexample.TwoEndpointUnion
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSeed

/-! # Projection and dimension for the actual two translated polynomial coordinates -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower

/-- Both endpoint projections use the same transverse variables. Translating
the first variable by any seed constant generates the whole polynomial
ring after that constant is restored. -/
theorem integral_coordinates_of_polynomial_seed {k l D : Type*} [Field k] [Field l]
    [CommRing D] [Algebra l D] (s : ℕ) (f : MvPolynomial (Fin (s+1)) k →+* D) (hf : f.IsIntegral)
    (hconst : ∀ c : k, ∃ x : l, algebraMap l D x = f (MvPolynomial.C c)) (a : k) :
    Algebra.IsIntegral (Algebra.adjoin l (insert (f (MvPolynomial.X 0-MvPolynomial.C a))
      (Set.range fun j : Fin s => f (MvPolynomial.X j.succ)))) D := by
  let t := f (MvPolynomial.X 0-MvPolynomial.C a)
  let u (j : Fin s) := f (MvPolynomial.X j.succ)
  let B := Algebra.adjoin l (insert t (Set.range u))
  have hc (c : k) : f (MvPolynomial.C c) ∈ B := by
    obtain ⟨x,hx⟩ := hconst c
    exact hx ▸ B.algebraMap_mem x
  have hX (j : Fin (s+1)) : f (MvPolynomial.X j) ∈ B := by
    cases j using Fin.cases with
    | zero =>
      have h : t ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
      have eq : f (MvPolynomial.X 0) = t + f (MvPolynomial.C a) := by dsimp only [t]; rw [map_sub,sub_add_cancel]
      exact eq ▸ B.add_mem h (hc a)
    | succ j => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self j))
  have hmem (x) : f x ∈ B := by
    induction x using MvPolynomial.induction_on with
    | C c => exact hc c
    | add g h hg hh => simpa only [map_add] using B.add_mem hg hh
    | mul_X g j hg => simpa only [map_mul] using B.mul_mem hg (hX j)
  exact algebraMap_isIntegral_iff.mp (RingHom.IsIntegral.tower_top (f.codRestrict B.toSubring hmem)
    (algebraMap B D) hf)

namespace Run
universe u
variable {Ω : Type u} {F σ k : Type*} [Field Ω] [Field F] [IsAlgClosed F] [Field k] {p : ℕ}
    {field : σ → IntermediateField k (AlgebraicClosure k)}
    {view : σ → Stage Ω} {eligible : σ → Ω → Prop} (T : Run field view eligible p F)

/-- The map from the initial polynomial ring is integral all the way to
the actual scheduled union, even as the constant fields increase. -/
def polynomialSeed {k₀ : Type*} [Field k₀] {r : ℕ}
    (E : MvPolynomial (Fin r) k₀ ≃+* (T.atStage 0).ring) : MvPolynomial (Fin r) k₀ →+* T.domain :=
  (T.inc 0).comp E.toRingHom

theorem polynomialSeed_integral {k₀ : Type*} [Field k₀] {r : ℕ}
    (E : MvPolynomial (Fin r) k₀ ≃+* (T.atStage 0).ring) : (T.polynomialSeed E).IsIntegral :=
  (E.toRingHom.isIntegral_of_surjective E.surjective).trans _ _ (T.inc_integral 0)

theorem polynomialSeed_injective {k₀ : Type*} [Field k₀] {r : ℕ}
    (E : MvPolynomial (Fin r) k₀ ≃+* (T.atStage 0).ring) : Function.Injective (T.polynomialSeed E) :=
  fun _ _ h => E.injective (Subtype.ext (congrArg (fun x : T.domain => (x : Ω)) h))

attribute [local instance] ZMod.algebra

/-- In particular a common polynomial surface gives both Krull dimension
two and absolute transcendence degree two. -/
theorem dimensions [Fact p.Prime] [CharP T.domain p] {r : ℕ}
    {k₀ : Type u} [Field k₀] [CharP k₀ p] [Algebra.IsAlgebraic (ZMod p) k₀]
    (E : MvPolynomial (Fin r) k₀ ≃+* (T.atStage 0).ring) :
    ringKrullDim T.domain = r ∧ Algebra.trdeg (ZMod p) (FractionRing T.domain) = r :=
  dimensions_of_mvPolynomial_seed (p := p) r (T.polynomialSeed E)
    (T.polynomialSeed_injective E) (T.polynomialSeed_integral E)

end Run
end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower

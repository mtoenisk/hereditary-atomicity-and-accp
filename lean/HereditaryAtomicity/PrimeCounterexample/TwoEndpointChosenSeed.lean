import HereditaryAtomicity.PrimeCounterexample.TwoEndpointChosenReturn
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveSeed

/-! # Initializing the selected alternating tower at the polynomial seed -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

open MixedAdaptiveTower MixedPoints
variable {p s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {eligible : (i : ℕ) → Adaptive.State p S i → U → Prop}
    (V : History u eligible)

/-- A polynomial presentation of the seed gives the two projections on the
whole union, with the same transverse coordinates and finite starting field. -/
theorem seed_projections {k₀ : Type*} [Field k₀]
    (E : MvPolynomial (Fin (s+1)) k₀ ≃+* S)
    (translates : Bool → k₀)
    (he : ∀ c, V.seedInDomain (E (MvPolynomial.X 0 - MvPolynomial.C (translates c))) = V.run.ep 0 c)
    (hu : ∀ j : Fin s, E (MvPolynomial.X j.succ) = u j)
    (hc : ∀ z : k₀, ∃ t : FinalConstants p V.C, algebraMap _ V.run.domain t = V.seedInDomain (E (MvPolynomial.C z))) :
    ∀ c, Algebra.IsIntegral (Algebra.adjoin (FinalConstants p V.C)
      (insert (V.run.ep 0 c) (Set.range (V.seedInDomain ∘ u)))) V.run.domain := by
  intro c
  let f := V.seedInDomain.comp E.toRingHom
  have hf := (E.toRingHom.isIntegral_of_surjective E.surjective).trans _ _ V.seed_integral
  have sets : insert (f (MvPolynomial.X 0 - MvPolynomial.C (translates c)))
      (Set.range fun j : Fin s => f (MvPolynomial.X j.succ)) =
      insert (V.run.ep 0 c) (Set.range (V.seedInDomain ∘ u)) := by
    change insert (V.seedInDomain (E _)) (Set.range fun j : Fin s => V.seedInDomain (E (MvPolynomial.X j.succ))) = _
    simp only [he,hu,Function.comp_def]
  rw [← sets]
  exact integral_coordinates_of_polynomial_seed s f hf hc (translates c)

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed

open MixedAdaptiveTower MixedRoundPreparation MixedGeometricSeed MixedAdaptiveTower.PolynomialSeed MixedPoints
open scoped Classical MixedPrimeAlgebra

variable (p s : ℕ) [Fact p.Prime]
private local instance : Algebra (ConstantClosure p) (Ambient (Fin (s+1)) (ConstantClosure p)) :=
  (constantsMap p s).toAlgebra

private local instance : CharP (Ambient (Fin (s+1)) (ConstantClosure p)) p :=
  charP_of_injective_algebraMap (algebraMap (ConstantClosure p) _).injective p

private abbrev seedMap₀ := algebraMap (ZMod p) (ConstantClosure p)

def initialState : State p (ring p s) 0 := by
  let A := TwoEndpointTower.seed s (seedMap₀ p)
  have nz (b : Bool) : (A.endpoint b : Ambient (Fin (s+1)) (ConstantClosure p)) ≠ 0 := by
    exact (map_ne_zero_iff A.ring.subtype Subtype.val_injective).mpr
      (seed_endpoint_point s (seedMap₀ p) (seedMap₀ p) b).1
  exact ⟨start p s, A.endpoint true,nz true,1⟩

theorem initial_endpoint (c : Bool) :
    (initialState p s).marked.endpoint c = (TwoEndpointTower.seed s (seedMap₀ p)).endpoint c := by
  cases c with
  | true => rfl
  | false =>
    change equiv p s (MvPolynomial.X 0) = equiv p s (MvPolynomial.X 0 - MvPolynomial.C 0)
    simp

theorem initial_difference :
    (initialState p s).marked.endpoint true = (initialState p s).marked.endpoint false-1 := by
  rw [initial_endpoint,initial_endpoint]
  exact seed_difference s (seedMap₀ p)

theorem initial_points (c : Bool) : (initialState p s).marked.endpoint c ≠ 0 ∧
    ∃ P : (initialState p s).A →+* ConstantClosure p, P ((initialState p s).marked.endpoint c) = 0 := by
  rw [initial_endpoint]
  exact seed_endpoint_point s (seedMap₀ p) (seedMap₀ p) c

variable {p s} {eligible : (i : ℕ) → State p (ring p s) i → Ambient (Fin (s+1)) (ConstantClosure p) → Prop}
  (V : History (retained p s) eligible) (h₀ : V.stage 0 = initialState p s)

instance unionCharP : CharP V.run.domain p :=
  CharP.subring (Ambient (Fin (s+1)) (ConstantClosure p)) p (@Subalgebra.toSubring ℤ _ _ _ (Ring.toIntAlgebra _) V.run.domain)

include h₀ in
theorem initial_seed_equiv : Nonempty (MvPolynomial (Fin (s+1)) (ZMod p) ≃+* (V.stage 0).A) := by
  rw [h₀]
  exact ⟨equiv p s⟩

include h₀ in
theorem initial_projections :
    ∀ c, Algebra.IsIntegral (Algebra.adjoin (FinalConstants p V.C)
      (insert (V.run.ep 0 c) (Set.range (V.seedInDomain ∘ retained p s)))) V.run.domain := by
  apply V.seed_projections (equiv p s) (fun c => if c then 1 else 0)
  · intro b
    apply Subtype.ext
    change _ = ((V.stage 0).marked.endpoint b : Ambient (Fin (s+1)) (ConstantClosure p))
    rw [h₀,initial_endpoint]
    rfl
  · intro j
    rfl
  · intro z
    refine ⟨algebraMap (ZMod p) _ z,?_⟩
    let f := (algebraMap (FinalConstants p V.C) V.run.domain).comp (algebraMap (ZMod p) (FinalConstants p V.C))
    let g := V.seedInDomain.comp ((equiv p s).toRingHom.comp MvPolynomial.C)
    exact RingHom.congr_fun (Subsingleton.elim f g) z

attribute [local instance] ZMod.algebra

include h₀ in
/-- This includes the surface case s=1 and all higher-dimensional seeds. -/
theorem dimensions : ringKrullDim V.run.domain = (s+1 : ℕ) ∧
    Algebra.trdeg (ZMod p) (FractionRing V.run.domain) = (s+1 : ℕ) := by
  exact V.run.dimensions (initial_seed_equiv V h₀).some

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.PolynomialSeed

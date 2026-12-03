import HereditaryAtomicity.AffinePerfection.DegreeInfinity
import HereditaryAtomicity.AffinePerfection.ExtensionOrder
import HereditaryAtomicity.AffinePerfection.IntegralConstants
import HereditaryAtomicity.AffinePerfection.NoetherChart
import HereditaryAtomicity.ValuationAlgebra.DegreeBound
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Integral coordinates for units in a finite polynomial chart

The coordinates are the normalized orders at the finitely many prolongations
of the total-degree valuation. Zero orders make a unit integral at every such
prolongation. Integrality over the ordinary chart then detects algebraic constants.
-/

noncomputable section

namespace HereditaryAtomicity.AffinePerfection

open ValuationAlgebra

/-- The units of an algebra finite over a positive-dimensional polynomial chart
admit finitely many integer orders whose common kernel consists of algebraic elements. -/
theorem exists_unit_orders_of_chart (σ k B K E : Type*) [Nonempty σ] [Field k]
    [CommRing B] [IsDomain B] [Field K] [Field E]
    [Algebra k B] [Algebra k K] [Algebra k E]
    [Algebra (MvPolynomial σ k) B] [Module.Finite (MvPolynomial σ k) B]
    [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]
    [IsScalarTower k (MvPolynomial σ k) K]
    [Algebra B E] [IsFractionRing B E] [IsScalarTower k B E]
    [Algebra (MvPolynomial σ k) E] [Algebra K E] [FiniteDimensional K E]
    [IsScalarTower (MvPolynomial σ k) B E] [IsScalarTower (MvPolynomial σ k) K E]
    [IsScalarTower k K E] :
    ∃ (n : ℕ) (φ : Bˣ →* (Fin n → Multiplicative ℤ)), ∀ u, φ u = 1 → IsAlgebraic k (u : B) := by
  classical
  let V := (degreeInfinity σ k (K := K)).valuationSubring
  let : IsDiscreteValuationRing V := degreeInfinity_isDiscreteValuationRing σ k
  let F := extensionFiber (algebraMap K E) V
  let : Fintype F := (extensionFiber_finite V).fintype
  let : ∀ W : F, IsDiscreteValuationRing W.val :=
    fun W => isDiscreteValuationRing_of_mem_extensionFiber V W.val W.property
  let e := Fintype.equivFin F
  let liftUnit := Units.map (algebraMap B E).toMonoidHom
  let φ : Bˣ →* (Fin (Fintype.card F) → Multiplicative ℤ) :=
    MonoidHom.pi fun i => (signedOrder (e.symm i).val).comp liftUnit
  refine ⟨_, φ, fun u hu => ?_⟩
  apply (isAlgebraic_algebraMap_iff (IsFractionRing.injective B E)).mp
  apply isAlgebraic_of_integral_of_mem_prolongations k (MvPolynomial σ k) V
    (range_inf_degreeInfinity_le_constants σ k)
  · exact (Algebra.IsIntegral.isIntegral (R := MvPolynomial σ k) (u : B)).map
      (IsScalarTower.toAlgHom (MvPolynomial σ k) B E)
  · intro W hW
    let w : F := ⟨W, hW⟩
    have hz := congrFun hu (e w)
    change signedOrder (e.symm (e w)).val (liftUnit u) = 1 at hz
    simp only [e.symm_apply_apply] at hz
    exact (signedOrder_nonneg_iff w.val (liftUnit u)).mp
      (le_of_eq (congrArg Multiplicative.toAdd hz).symm)

/-- An ordinary affine domain admits a finite family of additive integral
orders on its units whose common kernel consists of algebraic elements. -/
theorem exists_unit_orders (k B : Type*) [Field k] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] :
    ∃ (m : ℕ) (φ : Bˣ →* (Fin m → Multiplicative ℤ)),
      ∀ u : Bˣ, φ u = 1 → IsAlgebraic k (u : B) := by
  obtain ⟨n, g, _hg, hgfin, j, hjfin, hj⟩ := exists_finite_polynomial_chart k B
  let P := MvPolynomial (Fin n) k
  let K := FractionRing P
  let E := FractionRing B
  let : Algebra P B := g.toRingHom.toAlgebra
  let : Module.Finite P B := hgfin
  let : IsScalarTower k P B := IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  cases n with
  | zero =>
    let : Module.Finite k P := Module.Finite.of_surjective
      (Algebra.linearMap k P) (MvPolynomial.C_surjective (R := k) (Fin 0))
    let : Module.Finite k B := Module.Finite.trans P B
    exact ⟨0, 1, fun u _ => Algebra.IsAlgebraic.isAlgebraic (u : B)⟩
  | succ n =>
    let : Algebra K E := j.toRingHom.toAlgebra
    let : FiniteDimensional K E := hjfin
    let : IsScalarTower P K E := IsScalarTower.of_algebraMap_eq
      (fun f => (IsScalarTower.algebraMap_apply P B E f).trans (hj f).symm)
    let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq (fun c => (j.commutes c).symm)
    exact exists_unit_orders_of_chart (Fin (n + 1)) k B K E

end HereditaryAtomicity.AffinePerfection

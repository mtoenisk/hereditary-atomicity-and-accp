import HereditaryAtomicity.PrimeCounterexample.InterleavedNormalizedChartModel
import HereditaryAtomicity.PrimeCounterexample.InterleavedOrdinaryModel

/-! # Applying signed ordinary descent with the moving separating coordinate -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation CharTwoCounterexample
open scoped Polynomial RatFunc WithZero

variable {p : ℕ} [Fact p.Prime] {A D K E : Type*} [CommRing A] [IsDomain A] [CommRing D] [Field K] [Field E]
    [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A] [Algebra (ZMod p)[X] A] [IsScalarTower (ZMod p) (ZMod p)[X] A]
    [Algebra (ZMod p) K] [Algebra (ZMod p)[X] K] [IsScalarTower (ZMod p) (ZMod p)[X] K]
    [Module.Finite (ZMod p)[X] (integralClosure (ZMod p)[X] K)]
    [Algebra A K] [Algebra K E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) K E] [Algebra A E]
variable [IsDedekindDomain (integralClosure (ZMod p)[X] K)] [CharP (integralClosure (ZMod p)[X] K) p] [Algebra A (integralClosure (ZMod p)[X] K)] [Algebra.IsIntegral A (integralClosure (ZMod p)[X] K)]
    [IsScalarTower A (integralClosure (ZMod p)[X] K) K]  [IsScalarTower A (integralClosure (ZMod p)[X] K) E]
    {ι : Type*} [Fintype ι] {j : A →+* D} {e : A} {x y : D}
    {I : ι ↪ Ideal A} {c : Subfield (AlgebraicClosure (ZMod p))} [Fintype c] {i : ℕ}
    (q : InterleavedBlockReturn.Round p j (algebraMap (ZMod p)[X] A X) e x y I c i)
local notation "k₀" => ZMod p
local notation "N₀" => integralClosure (ZMod p)[X] K
local notation "R₀" => Ring e 0 q.lower q.choice.m q.choice.n

attribute [local instance 2000] Algebra.toSMul

set_option maxHeartbeats 2000000 in
theorem ordinary_registered_moving_descent (f : A) {b : k₀[X]} (hb : b≠0) (dvd : f∣algebraMap k₀[X] A b)
    (served : b.natDegree ≤ i) (T : Finset A) (reg : f∈T) (inj : Function.Injective (algebraMap A N₀))
    (hf : f≠0) (hF : q.lower.natDegree<q.choice.n) (v : Valuation K ℤᵐ⁰)
    (hp : 0<(v (algebraMap A K e)).log) (positive : ∀ a : N₀,0≤(v (a:K)).log)
    (newton : q.choice.m*(v (algebraMap A K e)).log.natAbs<q.choice.m+q.choice.n)
    (first : ℕ) (cut : postPureRoundCut (algebraMap A N₀) T first v≤q.round)
    (w : Valuation E ℤᵐ⁰) {xx yy : E} (M : SignedFieldModel (B := N₀) e 0 q.lower q.choice.m q.choice.n xx yy)
    (c₀ : MovingPoleChart (k := k₀) K) (d : MovingPoleChart (k := k₀) E)
    (dval : d.valuation=w) (coord : d.coordinate=algebraMap K E c₀.coordinate)
    {N : ℕ} (hN : 0<N) (pow : c₀.coordinate^N=algebraMap k₀[X] K X)
    (res : ∀ a : K,w (algebraMap K E a)=(v a)^(q.choice.m+q.choice.n))
    (ratioLog : (w yy).log=q.choice.m*(v (algebraMap A K e)).log)
    {s : ℚ} (hs : 0<s) (large : 1≤s*(w xx).log)
    (g : R₀) (hg : g∣algebraMap A R₀ f) (small : s*(w (M.raw g)).log<1) :
    ∃ (a : A) (n : ℕ), a∣f ∧ g=algebraMap A R₀ a*(ratio e 0 q.lower q.choice.m q.choice.n)^n := by
  obtain ⟨z,_,actions⟩ := movingNormalizationActions (L := E) c₀.coordinate c₀.transcendental hN pow
  rw [← coord] at actions
  let := (aeval z : k₀[X] →ₐ[k₀] N₀).toRingHom.toAlgebra
  let := (aeval d.coordinate : k₀[X] →ₐ[k₀] E).toRingHom.toAlgebra
  let := (rationalParameter d.coordinate d.transcendental).toRingHom.toAlgebra
  let : IsScalarTower k₀[X] k₀⟮X⟯ E := .of_algebraMap_eq fun h => (rationalParameter_polynomial _ d.transcendental h).symm
  obtain ⟨finit,faith,tower⟩ := actions
  let := d.finite
  let := d.separable
  let := M.signed.toRingHom.toAlgebra
  let := M.dedekind
  let := M.fraction
  let := M.baseTower
  let := M.movingTower (k := k₀)
  exact ordinary_registered_model_descent q (AlgHom.id k₀[X] A) f hb dvd served T reg inj hf hF v hp positive newton
    first cut k₀ d.infinity w dval M.raw (M.rawX.trans M.signedX.symm) (M.rawY.trans M.signedY.symm)
    res (by simpa only [M.rawY] using ratioLog) hs (by simpa only [M.rawX] using large) g hg small

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

import HereditaryAtomicity.PrimeCounterexample.HayesChainDomain
import HereditaryAtomicity.PrimeCounterexample.HayesBasePoles
import HereditaryAtomicity.PrimeCounterexample.HayesTopLocalization
import Mathlib.RingTheory.Unramified.Dedekind
import Mathlib.NumberTheory.RamificationInertia.Unramified

/-! # Geometric integrality of the affine Hayes coordinate rings

The first chain grows over the polynomial line and is totally ramified at
infinity. It is finite étale at zero, so the reciprocal parameter retains
its pole of order q−1 above zero. This drives the second chain on the
punctured line, over any constant field of the prescribed characteristic.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial IsDedekindDomain WithZero
open HayesTopLocalization

universe u
variable (k : Type u) [Field k] {p e : ℕ} [hp : Fact p.Prime] [CharP k p]

private theorem scale_order_coprime (he : 0 < e) : p.Coprime (p^e-1) :=
  ((Nat.coprime_self_sub_right (Nat.one_le_pow _ _ hp.out.pos)).mpr (Nat.coprime_one_right _)).of_dvd_left
    (dvd_pow (dvd_refl p) he.ne')

/-- The realization on the polynomial line has a prime-to-p pole at
infinity even before inverting the parameter. -/
theorem hayesTopPolynomialStage_isDomain (he : 0 < e) (l : ℕ) :
    IsDomain (polynomialStage k (p^e) l).ring := by
  let q := p^e
  let d := q-1
  let c : k[X] := X^d
  let s := ArtinSchreierStage.initial k[X]
  have hq : 1 < q := Nat.one_lt_pow he.ne' hp.out.one_lt
  have hd : 0 < d := Nat.sub_pos_of_lt hq
  let v := HayesBasePoles.infinityPoint k
  have hval : v.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) c) = exp (d : ℤ) := by
    rw [show c = X^d from rfl, map_pow, RatFunc.algebraMap_X, map_pow, HayesBasePoles.infinityPoint_X,
      ← exp_nsmul, Int.nsmul_eq_mul, mul_one]
  let P : s.Pole p c := {
    K := RatFunc k
    coord := algebraMap k[X] (RatFunc k)
    injective := IsFractionRing.injective k[X] _
    V := FunctionField.Chart.inftyValuationSubring k
    point := v
    scaleOrder := d
    nextOrder := d
    positive := hd
    coprime := scale_order_coprime he
    scaleVal := hval
    nextVal := by
      change v.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) (c * 1)) = _
      rw [mul_one]
      exact hval }
  exact P.chain_domain he l

/-- Every scalar extension of the two-chain affine coordinate algebra is a
domain. At the chosen zero prime only the ramification index matters, so the
constant field need not contain the field with q elements. -/
theorem hayesAffineCoordinateRing_isDomain (he : 0 < e) (l r : ℕ) :
    IsDomain (HayesAffineCoordinateRing k (p^e) l r) := by
  classical
  let q := p^e
  let d := q-1
  let S := polynomialStage k q l
  let U := laurentStage k q l
  let K := FractionRing S.ring
  let v := Polynomial.idealX k
  let : IsDomain S.ring := hayesTopPolynomialStage_isDomain k he l
  let s := ArtinSchreierStage.initial k[X]
  have : CharP s.ring p := inferInstanceAs (CharP k[X] p)
  have : Module.Finite k[X] s.ring := inferInstanceAs (Module.Finite k[X] k[X])
  have : Module.Free k[X] s.ring := inferInstanceAs (Module.Free k[X] k[X])
  have : Algebra.Etale k[X] s.ring := inferInstanceAs (Algebra.Etale k[X] k[X])
  obtain ⟨hchar, hfin, hfree, het, _⟩ :=
    s.chain_properties (p := p) he (X^(q-1)) l
  have : CharP S.ring p := hchar
  have : Module.Finite k[X] S.ring := hfin
  have : Module.Free k[X] S.ring := hfree
  have : Algebra.Etale k[X] S.ring := het
  have : IsDedekindDomain S.ring := IsDedekindDomain.of_formallyUnramified k[X] S.ring
  have : CharP K p := IsFractionRing.charP_of_isFractionRing S.ring p
  obtain ⟨g, hg, _, hneg⟩ := exists_fraction_embedding k (p := p) (i := l) he
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S.ring) v.asIdeal
  let w : HeightOneSpectrum S.ring :=
    ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have : w.asIdeal.LiesOver v.asIdeal := hQv
  have hram : v.asIdeal.ramificationIdx' w.asIdeal = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]
    exact w.asIdeal.ramificationIdx_eq_one k[X]
  have hx : w.intValuation (algebraMap k[X] S.ring X) = exp (-1 : ℤ) := by
    rw [← v.intValuation_liesOver w, hram, pow_one]
    exact v.intValuation_singleton X_ne_zero (Polynomial.idealX_span k)
  let c : LaurentPolynomial k := LaurentPolynomial.T (-(d : ℤ))
  have hneg' : g (algebraMap (LaurentPolynomial k) U.ring c) =
      (algebraMap S.ring K (algebraMap k[X] S.ring (X^d)))⁻¹ := hneg
  have hval : w.valuation K (g (algebraMap (LaurentPolynomial k) U.ring c)) = exp (d : ℤ) := by
    rw [hneg', map_inv₀, map_pow, map_pow, map_pow,
      w.valuation_of_algebraMap, hx, ← exp_nsmul, Int.nsmul_eq_mul, mul_neg, mul_one, exp_neg, inv_inv]
  have hq : 1 < q := Nat.one_lt_pow he.ne' hp.out.one_lt
  let P : U.restart.Pole p c := {
    K := K
    coord := g
    injective := hg
    V := S.ring
    point := w
    scaleOrder := d
    nextOrder := d
    positive := Nat.sub_pos_of_lt hq
    coprime := scale_order_coprime he
    scaleVal := hval
    nextVal := by
      change w.valuation K (g (algebraMap (LaurentPolynomial k) U.ring c * 1)) = _
      rw [mul_one]
      exact hval }
  exact P.chain_domain he r

end HereditaryAtomicity.PrimeCounterexample

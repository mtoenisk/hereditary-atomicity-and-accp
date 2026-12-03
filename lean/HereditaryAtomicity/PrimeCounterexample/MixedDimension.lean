import HereditaryAtomicity.PrimeCounterexample.ReturnConsequences
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Dimension of the mixed tower from its polynomial seed

The seed is a polynomial ring in `r` independent coordinates over an
algebraic constant field of characteristic `p`. Integrality and injectivity
of its map to the union determine both dimensions. The extension of constants
may have infinite degree.
-/

namespace HereditaryAtomicity.PrimeCounterexample

universe u

attribute [local instance] ZMod.algebra

local instance charPSubring {p : ℕ} {D : Type u} [CommRing D] [CharP D p]
    (S : Subring D) : CharP S p :=
  S.subtype.charP Subtype.val_injective p

local instance charPFractionRing {p : ℕ} (D : Type u) [CommRing D] [IsDomain D] [CharP D p] :
    CharP (FractionRing D) p :=
  IsFractionRing.charP_of_isFractionRing D p

/-- Going up lifts finite prime chains, while incomparability makes
contraction strictly monotone on each chain. -/
theorem ringKrullDim_eq_of_integral_injective {R B : Type*} [CommRing R] [CommRing B]
    (f : R →+* B) (hinj : Function.Injective f) (hint : f.IsIntegral) :
    ringKrullDim R = ringKrullDim B := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R B := ⟨hint⟩
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr hinj
  apply le_antisymm
  · apply iSup_le
    intro c
    obtain ⟨Q, hQ, hQP⟩ := Ideal.nonempty_primesOver (S := B) c.head.asIdeal
    obtain ⟨C, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp c Q
    exact hlen ▸ Order.LTSeries.length_le_krullDim C
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f) fun {P Q} hPQ =>
      Ideal.IsIntegral.under_lt_under (R := R) (I := P.asIdeal) (J := Q.asIdeal) hPQ

/-- The Krull dimension of an integral extension of the embedded polynomial
seed equals the number of its variables. -/
theorem ringKrullDim_of_mvPolynomial_seed (r : ℕ) (k D : Type*) [Field k] [CommRing D]
    (i : MvPolynomial (Fin r) k →+* D) (hinj : Function.Injective i) (hint : i.IsIntegral) :
    ringKrullDim D = r := by
  rw [← ringKrullDim_eq_of_integral_injective i hinj hint,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

/-- Algebraic enlargement of the constant field preserves absolute
transcendence degree, including for an infinite algebraic extension. -/
theorem trdeg_eq_over_algebraic_prime_constants
    (p : ℕ) [Fact p.Prime] (k F : Type u) [Field k] [Field F] [Algebra k F]
    [Algebra (ZMod p) k] [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) k] :
    Algebra.trdeg (ZMod p) F = Algebra.trdeg k F := by
  have : IsScalarTower (ZMod p) k F := IsScalarTower.of_algebraMap_eq fun a =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod p) F)
      ((algebraMap k F).comp (algebraMap (ZMod p) k))) a
  rw [← trdeg_add_eq (ZMod p) k, trdeg_eq_zero (R := ZMod p) (A := k), zero_add]

/-- The polynomial variables remain a transcendence basis after an integral
extension and passage to its fraction field. Algebraic constants do not change
the absolute transcendence degree. -/
theorem trdeg_fractionRing_of_mvPolynomial_seed
    (p r : ℕ) [Fact p.Prime] (k D : Type u) [Field k] [CharP k p]
    [Algebra.IsAlgebraic (ZMod p) k] [CommRing D] [IsDomain D] [CharP D p]
    (i : MvPolynomial (Fin r) k →+* D) (hinj : Function.Injective i)
    (hint : i.IsIntegral) :
    Algebra.trdeg (ZMod p) (FractionRing D) = r := by
  let P := MvPolynomial (Fin r) k
  let F := FractionRing D
  let := i.toAlgebra
  let : Algebra k D := (i.comp (algebraMap k P)).toAlgebra
  let : IsScalarTower k P D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral P D := algebraMap_isIntegral_iff.mp hint
  have : Algebra.IsAlgebraic D F := IsLocalization.isAlgebraic _ (nonZeroDivisors D)
  have : FaithfulSMul P D := (faithfulSMul_iff_algebraMap_injective ..).mpr hinj
  have : Algebra.IsAlgebraic P F := Algebra.IsAlgebraic.trans P D F
  have : FaithfulSMul P F := (faithfulSMul_iff_algebraMap_injective ..).mpr
    ((IsScalarTower.algebraMap_eq P D F) ▸ (IsFractionRing.injective D F).comp hinj)
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin r) k).algebraMap_comp (A := F)
  have hk : Algebra.trdeg k F = r := by
    simpa using hb.lift_cardinalMk_eq_trdeg.symm
  exact (trdeg_eq_over_algebraic_prime_constants p k F).trans hk

section Seed

variable {p : ℕ} [Fact p.Prime] {k D : Type u} [Field k] [CharP k p]
  [Algebra.IsAlgebraic (ZMod p) k] [CommRing D] [IsDomain D] [CharP D p]

/-- The same tower union has the prescribed Krull dimension and absolute
transcendence degree. -/
theorem dimensions_of_mvPolynomial_seed (r : ℕ)
    (i : MvPolynomial (Fin r) k →+* D) (hinj : Function.Injective i) (hint : i.IsIntegral) :
    ringKrullDim D = r ∧ Algebra.trdeg (ZMod p) (FractionRing D) = r :=
  ⟨ringKrullDim_of_mvPolynomial_seed r k D i hinj hint,
    trdeg_fractionRing_of_mvPolynomial_seed p r k D i hinj hint⟩

/-- Every non-ACCP subring has the dimensions of the
polynomial seed, provided the constructed union satisfies Frobenius return. -/
theorem dimensions_nonACCP_subring_of_mvPolynomial_seed (r : ℕ)
    (i : MvPolynomial (Fin r) k →+* D) (hinj : Function.Injective i) (hint : i.IsIntegral)
    (hreturn : ∀ S : Subring D, ¬ WfDvdMonoid S →
      ∀ v : D, ∃ n : ℕ, v ^ (p ^ n) ∈ S)
    (S : Subring D) (hS : ¬ WfDvdMonoid S) :
    ringKrullDim S = r ∧ Algebra.trdeg (ZMod p) (FractionRing S) = r := by
  obtain ⟨hdim, htr⟩ := dimensions_of_mvPolynomial_seed (p := p) r i hinj hint
  exact ⟨(ringKrullDim_eq_of_elementwise_return S (hreturn S hS)).trans hdim,
    (trdeg_fractionRing_eq_of_elementwise_return S (hreturn S hS)).trans htr⟩

/-- The curve and surface specializations use the same polynomial-base input.
This packages the ambient dimensions together with the non-ACCP subring conclusion. -/
theorem dimensions_of_curve_seed
    (i : MvPolynomial (Fin 1) k →+* D) (hinj : Function.Injective i) (hint : i.IsIntegral)
    (hreturn : ∀ S : Subring D, ¬ WfDvdMonoid S →
      ∀ v : D, ∃ n : ℕ, v ^ (p ^ n) ∈ S) :
    (ringKrullDim D = 1 ∧ Algebra.trdeg (ZMod p) (FractionRing D) = 1) ∧
      ∀ S : Subring D, ¬ WfDvdMonoid S →
        ringKrullDim S = 1 ∧ Algebra.trdeg (ZMod p) (FractionRing S) = 1 := by
  exact ⟨by simpa using dimensions_of_mvPolynomial_seed (p := p) 1 i hinj hint,
    fun S hS => by simpa using dimensions_nonACCP_subring_of_mvPolynomial_seed 1 i hinj hint hreturn S hS⟩

/-- The first higher-dimensional case gives dimension and absolute
transcendence degree two for the same domain and each of its non-ACCP subrings. -/
theorem dimensions_of_surface_seed
    (i : MvPolynomial (Fin 2) k →+* D) (hinj : Function.Injective i) (hint : i.IsIntegral)
    (hreturn : ∀ S : Subring D, ¬ WfDvdMonoid S →
      ∀ v : D, ∃ n : ℕ, v ^ (p ^ n) ∈ S) :
    (ringKrullDim D = 2 ∧ Algebra.trdeg (ZMod p) (FractionRing D) = 2) ∧
      ∀ S : Subring D, ¬ WfDvdMonoid S →
        ringKrullDim S = 2 ∧ Algebra.trdeg (ZMod p) (FractionRing S) = 2 := by
  exact ⟨by simpa using dimensions_of_mvPolynomial_seed (p := p) 2 i hinj hint,
    fun S hS => by simpa using dimensions_nonACCP_subring_of_mvPolynomial_seed 2 i hinj hint hreturn S hS⟩

end Seed

/-- An increasing tower after extension to its common constant field. The
stage hypotheses supply integrality of the actual union. Injectivity from the
polynomial seed is checked in the common ambient field. -/
theorem dimensions_of_integral_stage_union
    (p r : ℕ) [Fact p.Prime] (k K : Type u) [Field k] [CharP k p]
    [Algebra.IsAlgebraic (ZMod p) k] [Field K] [CharP K p]
    [Algebra (MvPolynomial (Fin r) k) K]
    (A : ℕ →o Subalgebra (MvPolynomial (Fin r) k) K)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) k) K))
    (hint : ∀ n, Algebra.IsIntegral (MvPolynomial (Fin r) k) (A n)) :
    let D := ⨆ n, A n
    letI : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
    ringKrullDim D = r ∧ Algebra.trdeg (ZMod p) (FractionRing D) = r := by
  dsimp only
  let D := ⨆ n, A n
  let : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
  have hD : Algebra.IsIntegral (MvPolynomial (Fin r) k) D :=
    (Algebra.isIntegral_iSup (fun n => A n)).mpr hint
  exact dimensions_of_mvPolynomial_seed (p := p) r (algebraMap _ D)
    (fun _ _ h => hinj (congrArg Subtype.val h)) hD.1

end HereditaryAtomicity.PrimeCounterexample

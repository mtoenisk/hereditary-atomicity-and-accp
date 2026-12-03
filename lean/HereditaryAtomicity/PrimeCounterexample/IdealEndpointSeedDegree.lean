import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedAlgebra
import HereditaryAtomicity.PrimeCounterexample.MixedPrincipalSize
import HereditaryAtomicity.PrimeCounterexample.MixedNormality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Extension
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-!
# The total-degree norm of the weighted seed

All conjugates of an element of the seed have the same normalized pole
order. The product over the roots of its minimal polynomial retains
multiplicities in inseparable characteristic.
-/

noncomputable section
open Polynomial
open scoped Polynomial IntermediateField nonZeroDivisors

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed

private theorem valuation_norm_pow {K L F Γ : Type*} [Field K] [Field L] [Field F]
    [Algebra K L] [FiniteDimensional K L] [Algebra K F] [IsAlgClosed F]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (x : L) (m : ℕ) (c : Γ)
    (h : ∀ φ : L →ₐ[K] F, v (φ x) ^ m = c) :
    v (algebraMap K F (Algebra.norm K x)) ^ m = c ^ Module.finrank K L := by
  classical
  let u := (minpoly K x).aroots F
  have hroot {a : F} (ha : a ∈ u) : v a ^ m = c := by
    obtain ⟨φ,hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun y : L ↦ ⟨IsIntegral.of_finite K y, IsAlgClosed.splits _⟩)
      (Polynomial.mem_aroots'.mp ha).2
    rw [← hφ]
    exact h φ
  have hcard : u.card = Module.finrank K K⟮x⟯ := by
    change ((minpoly K x).map (algebraMap K F)).roots.card = _
    rw [splits_iff_card_roots.mp (IsAlgClosed.splits _),
      Polynomial.natDegree_map_eq_of_injective (algebraMap K F).injective,
      IntermediateField.adjoin.finrank (IsIntegral.of_finite K x)]
  have hprod : v u.prod ^ m = c ^ u.card := by
    rw [map_multiset_prod, ← Multiset.prod_map_pow]
    have he : u.map (fun a => v a ^ m) = u.map (fun _ => c) :=
      Multiset.map_congr rfl (fun a ha => hroot ha)
    rw [he, Multiset.map_const', Multiset.prod_replicate]
  rw [Algebra.norm_eq_prod_roots F (IsAlgClosed.splits _)]
  change v (u.prod ^ Module.finrank K⟮x⟯ L) ^ m = _
  rw [map_pow, pow_right_comm, hprod, ← pow_mul, hcard, Module.finrank_mul_finrank]

section

variable {σ k : Type*} [Field k] {ℓ b : ℕ}
local notation "S" => MvPolynomial (Option σ) k
local notation "B" => Coordinates σ k ℓ b
local notation "K₀" => FractionRing S
local notation "L" => FractionRing B
attribute [local instance] FractionRing.liftAlgebra

variable [IsDomain (Coordinates σ k ℓ b)] [IsIntegrallyClosed (Coordinates σ k ℓ b)]
    [Module.Finite (MvPolynomial (Option σ) k) (Coordinates σ k ℓ b)]
    [FaithfulSMul (MvPolynomial (Option σ) k) (Coordinates σ k ℓ b)]

set_option maxHeartbeats 1600000 in
/-- Pole orders give the degree of the integral norm after scaling by the
degree of the fraction extension. The base algebra is specified by its
action on the coefficient polynomials of the seed. -/
theorem norm_degree_mul_of_coordinate_map
    (hmap : ∀ q : (Parameters σ k)[X], algebraMap S B ((MvPolynomial.optionEquivLeft k σ).symm q) =
      AdjoinRoot.of (equation _ ℓ b) q)
    (hℓ : 0 < ℓ) (hb : 1 < b) (hcop : b.Coprime ℓ) {z : B} (hz : z ≠ 0) :
    (Algebra.intNorm S B z).totalDegree * ℓ = poleOrder hℓ z * Module.finrank K₀ L := by
  classical
  let : FiniteDimensional K₀ L := .of_isLocalization S B S⁰
  let F := AlgebraicClosure K₀
  let ι : L →ₐ[K₀] F := (IntermediateField.nonempty_algHom_of_splits
    (fun x : L ↦ ⟨IsIntegral.of_finite K₀ x, IsAlgClosed.splits _⟩)).some
  let j (φ : L →ₐ[K₀] F) : B →+* F := φ.toRingHom.comp (algebraMap B L)
  obtain ⟨W,hW⟩ := exists_boundary hℓ (j ι) (ι.injective.comp (IsFractionRing.injective B L))
  let T := t (Parameters σ k) ℓ b
  let E := MvPolynomial.optionEquivLeft k σ
  have hbase (φ : L →ₐ[K₀] F) (a : S) :
      j φ (algebraMap S B a) = algebraMap K₀ F (algebraMap S K₀ a) := by
    change φ (algebraMap B L (algebraMap S B a)) = _
    rw [← IsScalarTower.algebraMap_apply S B L, IsScalarTower.algebraMap_apply S K₀ L, φ.commutes]
  have hcoeff (φ : L →ₐ[K₀] F) (q : (Parameters σ k)[X]) :
      j φ (AdjoinRoot.of (equation _ ℓ b) q) = j ι (AdjoinRoot.of (equation _ ℓ b) q) := by
    rw [← hmap, hbase, hbase]
  have hT (φ : L →ₐ[K₀] F) : j φ T = j ι T := hcoeff φ X
  have hboundary (φ : L →ₐ[K₀] F) : IsBoundary (W.valuation.comap (j φ)) := by
    constructor
    · change 1 < W.valuation (j φ T)
      rw [hT]
      exact hW.outside
    · intro q hq
      change W.valuation (j φ (AdjoinRoot.of _ q)) = W.valuation (j φ T) ^ _
      rw [hcoeff, hT]
      exact hW.coefficient q hq
  let N := Algebra.intNorm S B z
  have hN : N ≠ 0 := Algebra.intNorm_ne_zero.mpr hz
  have hpoly : W.valuation (algebraMap K₀ F (algebraMap S K₀ N)) =
      W.valuation (j ι T) ^ N.totalDegree := by
    have hc := hW.coefficient (E N) ((map_ne_zero_iff _ E.injective).mpr hN)
    change W.valuation (j ι (AdjoinRoot.of _ (E N))) = _ at hc
    rw [← hmap, E.symm_apply_apply, hbase] at hc
    simpa [coefficientDegree, E] using hc
  have hnorm := valuation_norm_pow (K := K₀) W.valuation (algebraMap B L z) ℓ
      (W.valuation (j ι T) ^ poleOrder hℓ z) (fun φ => by
        have hh := (hboundary φ).value_pow hℓ hb hcop hz
        change W.valuation (j φ z) ^ ℓ = W.valuation (j φ T) ^ _ at hh
        exact hh.trans (by rw [hT]))
  rw [← Algebra.algebraMap_intNorm_fractionRing, hpoly, ← pow_mul, ← pow_mul] at hnorm
  exact (pow_right_strictMono₀ hW.outside).injective hnorm

/-- The normalization used for the marked seed agrees with half its affine
pole order. -/
theorem size_of_coordinate_map [Finite σ]
    (hmap : ∀ q : (Parameters σ k)[X], algebraMap S B ((MvPolynomial.optionEquivLeft k σ).symm q) =
      AdjoinRoot.of (equation _ ℓ b) q)
    (hℓ : 0 < ℓ) (hb : 1 < b) (hcop : b.Coprime ℓ) {z : B} (hz : z ≠ 0) :
    (ℓ : ℝ) / 16 * MixedPrincipalSize.size (ι := Option σ) (k := k) B z =
      (poleOrder hℓ z : ℝ) / 2 := by
  let : FiniteDimensional K₀ L := .of_isLocalization S B S⁰
  have hd : ((Algebra.intNorm S B z).totalDegree : ℝ) * ℓ =
      (poleOrder hℓ z : ℝ) * Module.finrank K₀ L := by
    exact_mod_cast norm_degree_mul_of_coordinate_map hmap hℓ hb hcop hz
  have hr : (Module.finrank K₀ L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  unfold MixedPrincipalSize.size
  field_simp
  nlinarith only [hd]

end

/-- Over a field of characteristic `p`, the smooth weighted seed with
Frobenius exponent is a normal domain in every finite dimension. -/
theorem coordinate_normalDomain {σ k : Type*} [Field k] [Finite σ] {ℓ p a : ℕ}
    [hp : Fact p.Prime] [CharP k p] (hℓ : 0 < ℓ) (ha : 0 < a) :
    IsDomain (Coordinates σ k ℓ (p ^ a)) ∧ IsIntegrallyClosed (Coordinates σ k ℓ (p ^ a)) := by
  let R := Parameters σ k
  let B := Coordinates σ k ℓ (p ^ a)
  let : IsDomain B := seed_domain R hℓ (one_lt_pow₀ hp.out.one_lt ha.ne')
  let : Algebra.Smooth R B := smooth R ha
  let : Algebra.Smooth k B := Algebra.Smooth.comp k R B
  refine ⟨inferInstance, IsIntegrallyClosed.of_localization_maximal fun Q _ _ => ?_⟩
  exact MixedNormality.isIntegrallyClosed_atPrime_of_isSmoothAt (k := k) Q

section

variable {σ k : Type*} [Field k] {ℓ b : ℕ}
variable [IsDomain (Coordinates σ k ℓ b)] [IsIntegrallyClosed (Coordinates σ k ℓ b)]
local notation "S" => MvPolynomial (Option σ) k
local notation "B" => Coordinates σ k ℓ b
attribute [local instance] FractionRing.liftAlgebra

/-- The integral norm over the polynomial base of the actual seed has total
 degree equal to the weighted order, independently of separability. -/
theorem coordinate_norm_degree (hℓ : 0 < ℓ) (hb : 1 < b) (hcop : b.Coprime ℓ)
    {z : B} (hz : z ≠ 0) :
    let := (coordinate_finite_free (σ := σ) (k := k) (b := b) hℓ).1
    let := coordinate_faithful (σ := σ) (k := k) (b := b) hℓ
    (Algebra.intNorm S B z).totalDegree = poleOrder hℓ z := by
  dsimp only
  have := (coordinate_finite_free (σ := σ) (k := k) (b := b) hℓ).1
  have := coordinate_faithful (σ := σ) (k := k) (b := b) hℓ
  have H := norm_degree_mul_of_coordinate_map coordinate_algebraMap_symm hℓ hb hcop hz
  rw [IsFractionRing.finrank_eq S _ B _, coordinate_finrank hℓ] at H
  exact Nat.eq_of_mul_eq_mul_right hℓ H

/-- Half the weighted pole order is the normalized principal size of the
 seed in the actual finite tower over its option-indexed polynomial base. -/
theorem coordinate_size [Finite σ] (hℓ : 0 < ℓ) (hb : 1 < b) (hcop : b.Coprime ℓ)
    {z : B} (hz : z ≠ 0) :
    let := (coordinate_finite_free (σ := σ) (k := k) (b := b) hℓ).1
    let := coordinate_faithful (σ := σ) (k := k) (b := b) hℓ
    (ℓ : ℝ) / 16 * MixedPrincipalSize.size (ι := Option σ) (k := k) B z =
        (poleOrder hℓ z : ℝ) / 2 := by
  dsimp only
  have := (coordinate_finite_free (σ := σ) (k := k) (b := b) hℓ).1
  have := coordinate_faithful (σ := σ) (k := k) (b := b) hℓ
  exact size_of_coordinate_map coordinate_algebraMap_symm hℓ hb hcop hz

end

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed

import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSheetLocalization
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorProbes
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointConstantDescent
import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedOrders
import HereditaryAtomicity.PrimeCounterexample.MixedRoundBlocks

/-! # Divisor cutoffs after complete marked rounds -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open Polynomial IdealEndpointFibreDegrees
open scoped Polynomial

/-- A reserved arithmetic divisor stays radical in the actual ordinary model,
even when its residue field has more than one geometric sheet. -/
theorem radical_in_affine_model {A B E : Type*} [CommRing A] [IsDomain A] [CommRing B] [Field E]
    [Algebra A B] [Algebra A E] [Module.Flat A B] (P : Ideal A) [P.IsPrime] (J : Ideal A)
    {y : E} (e : B ≃ₐ[A] extension J y) (inj : Function.Injective (algebraMap A E))
    (H W : A) (F : A[X]) {m n q ℓ : ℕ} (hy : y ≠ 0) (hm : 0 < m) (hℓ : 0 < ℓ)
    (hmeq : m = ℓ*q) (hJ : J^ℓ = Ideal.span {H}) (hne : H ≠ 0) (hF : F.natDegree < n)
    (root : aeval y (eliminant H W F m n q)=0) (tests : ResidueTests (algebraMap A P.ResidueField) H W F m n q) :
    (P.map (algebraMap A B)).IsRadical := by
  let π := algebraMap A P.ResidueField
  have branch : π H = 0 ↔ J ≤ P := by
    rw [Ideal.algebraMap_residueField_eq_zero,←Ideal.span_singleton_le_iff_mem,←hJ,Ideal.IsPrime.pow_le_iff hℓ.ne']
  have : Module.Flat A (extension J y) := Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  apply radical_of_equiv_map e.toRingEquiv
  rw [Ideal.map_map]
  change (P.map (e.toRingHom.comp (algebraMap A B))).IsRadical
  rw [show e.toRingHom.comp (algebraMap A B) = algebraMap A (extension J y) from RingHom.ext e.commutes]
  apply radical_map_at_protected_prime P J inj H W F hy hm hℓ hmeq hJ hne hF root
  · intro h
    have hz : algebraMap A P.ResidueField H = 0 := branch.mpr h
    obtain ⟨a,b⟩ := tests.1 hz
    exact ⟨a,b,by simpa only [protectedPolynomial,ite_eq_left hz] using tests.2.2⟩
  · intro h
    have hn : algebraMap A P.ResidueField H ≠ 0 := fun he => h (branch.mp he)
    have eq : (eliminant H W F m n q).map π = eliminant (π H) (π W) (F.map π) m n q := by simp [eliminant]
    rw [eq]
    simpa only [protectedPolynomial,ite_eq_right hn] using tests.2.2

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open CharTwoCounterexample StageUnion SmallDivisorDescent MixedDivisorDegree MixedPrincipalSize
  MixedDivisorMarking MixedAffineFormula MixedZeroOrders AffinePerfection

variable {T ι k U : Type*} [CommRing T] [Nontrivial T] [Field k] [Field U]
    [Algebra T (Seed ι k)] [Algebra (Seed ι k) U]
    (A : ℕ →o Subalgebra (Seed ι k) U) [∀ i, IsIntegrallyClosed (A i)] [∀ i, IsNoetherianRing (A i)]
    [∀ i, Module.Finite (Seed ι k) (A i)] [∀ i, FaithfulSMul (Seed ι k) (A i)]
    [∀ i, Algebra T (A i)] [∀ i, IsScalarTower T (Seed ι k) (A i)] [∀ i, FaithfulSMul T (A i)]
    [∀ i, Algebra.IsIntegral T (A i)]

/-- A finite seed enumeration gives one eventual exponent bound per dividend.
Protected ordinary pullbacks followed by balanced radical-preserving repairs
bound all later orders. The dyadic loss estimate independently supplies the
strict degree inequality at the same cutoff. -/
theorem scaled_divisor_tails (enum : ℕ → T) (henum : Function.Surjective enum)
    (m M : ℕ → ℕ) (loss : ∀ i, 2^(i+4)*m i < M i)
    (τ : ℝ) (hτ : 0 ≤ τ) (y : ∀ i, A (i+1))
    (rad : ∀ i, ∀ P ∈ marked (A i) enum i,
      (P.val.asIdeal.map (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom).IsRadical)
    (one : ∀ i (f : A i) (g : A (i+1)) (R : ℕ), f ≠ 0 →
      g ∣ Subalgebra.inclusion (A.monotone (Nat.le_succ i)) f → τ*size (ι := ι) (k := k) (A (i+1)) g < 1 →
      m i * R < M i → (∀ P : Zeros f, P.val ∈ marked (A i) enum i ∧ affineOrder (A i) P.val f ≤ (R:ℤ)) →
      ∃ (b : A i) (r : ℕ), b∣f ∧ r≤R ∧ (g : U)=(b : U)*(y i : U)^r)
    {j : ℕ} (w : A j) (hw : w ≠ 0) :
    ∃ c ≥ j, ∃ R : ℕ, ∃ f : A c, inclusion A c f = inclusion A j w ∧
      InterleavedDivisorSteps (afterCutoff A c) f (fun _ => True) (fun i => y (c+i))
        (fun a => τ*MixedUnionSize.ambient A a) R := by
  obtain ⟨n,hj,R,hR⟩ := embedded_future_orders A enum henum (fun _ => True) (fun i _ => rad i)
    (fun _ h => (h trivial).elim) w hw (Algebra.IsIntegral.isIntegral w)
  let c := max n R
  have hnc : n≤c := Nat.le_max_left ..
  have hjc := hj.trans hnc
  let f := Subalgebra.inclusion (A.monotone hjc) w
  refine ⟨c,hjc,R,f,rfl,?_⟩
  apply DivisorCutoff.interleaved_of_normal_integral_steps
  · intro i; exact inferInstanceAs (IsIntegrallyClosed (A (c+i)))
  · intro i; exact MixedUnionSize.integral_inclusion A (Nat.le_succ (c+i))
  · intro i a b ha hb
    change τ * MixedUnionSize.ambient A ((a*b : A (c+i)) : U) = _
    rw [MixedUnionSize.ambient_in_stage A (c+i) (a*b),MixedUnionSize.ambient_in_stage A (c+i) a,
      MixedUnionSize.ambient_in_stage A (c+i) b,←mul_add]
    exact congrArg (fun z : ℝ => τ*z) ((length (ι := ι) (k := k) (A (c+i))).map_mul a b ha hb)
  · intro i a ha
    rw [MixedUnionSize.ambient_in_stage A (c+i) a]
    exact mul_nonneg hτ ((length (ι := ι) (k := k) (A (c+i))).nonneg _ ha)
  · intro i _ g hg hs
    let hci := Nat.le_add_right c i
    let hi := hjc.trans hci
    let z := Subalgebra.inclusion (A.monotone hi) w
    have hs' : τ*size (ι := ι) (k := k) (A (c+i+1)) g<1 := by
      simpa only [MixedUnionSize.ambient_in_stage A (c+i+1) g] using hs
    have hRpow : R ≤ 2^(c+i+4) :=
      ((Nat.le_max_right n R).trans (show c≤c+i+4 by omega)).trans (show c+i+4 < 2^(c+i+4) from Nat.lt_two_pow_self).le
    have hdeg : m (c+i)*R < M (c+i) := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_right _ hRpow).trans_lt (loss _)
    exact one (c+i) z g R ((map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr hw) hg hs' hdeg (hR _ (hnc.trans hci) hi)
  · intro i h; exact (h trivial).elim

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

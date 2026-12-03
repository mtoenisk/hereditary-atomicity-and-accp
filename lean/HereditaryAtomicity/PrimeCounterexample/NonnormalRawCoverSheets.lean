import HereditaryAtomicity.PrimeCounterexample.NonnormalActiveNormalization
import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverSchedule
import HereditaryAtomicity.PrimeCounterexample.NonnormalTupleRegularity
import HereditaryAtomicity.PrimeCounterexample.NonnormalWeakACCP
import Factorization.Transport

/-! # Finite normalized sheet tests for the raw common-divisor cover -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Factorization IsDedekindDomain Polynomial
open scoped Polynomial WithZero

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [Algebra k[X] Ω]
  [IsScalarTower k k[X] Ω]

/-- Orders of two actual functions at a prolongation on the indicated curve. -/
def NormalizedPairOrders (E : IntermediateField k Ω) (t w : Ω) (seed ord : ℕ) : Prop :=
  ∃ ht : t ∈ normalizedInField E, ∃ hw : w ∈ normalizedInField E,
    ∃ (v : Valuation (normalizedInField E) ℤᵐ⁰) (r : ℕ), 0 < r ∧ (∀ a, v a ≤ 1) ∧
      v ⟨t,ht⟩ = WithZero.exp (-(r*seed : ℕ) : ℤ) ∧
      v ⟨w,hw⟩ = WithZero.exp (-(r*ord : ℕ) : ℤ)

/-- The second sheet measures the numerator and the powered cover coordinate
at the same point and with the same ramification. -/
def NormalizedCoverOrders (E : IntermediateField k Ω) (t f B : Ω) (seed ord power : ℕ) : Prop :=
  ∃ ht : t ∈ normalizedInField E, ∃ hf : f ∈ normalizedInField E, ∃ hB : B ∈ normalizedInField E,
    ∃ (v : Valuation (normalizedInField E) ℤᵐ⁰) (r : ℕ), 0 < r ∧ (∀ a, v a ≤ 1) ∧
      v ⟨t,ht⟩ = WithZero.exp (-(r*seed : ℕ) : ℤ) ∧
      v ⟨f,hf⟩ = WithZero.exp (-(r*ord : ℕ) : ℤ) ∧
      v ⟨B,hB⟩ = WithZero.exp (-(r*(power*seed) : ℕ) : ℤ)

/-- A cofactor in the integral union lies in the same finite normalization
as its numerator and denominator, even when this normalization is outside the union. -/
theorem NormalizedCoverOrders.quotient {E : IntermediateField k Ω} {t f B c : Ω}
    {seed ord power : ℕ} (h : NormalizedCoverOrders E t f B seed ord power)
    (hB₀ : B ≠ 0) (hc : IsIntegral k[X] c) (heq : f = B*c) (hle : power*seed ≤ ord) :
    NormalizedPairOrders E t c seed (ord-power*seed) := by
  obtain ⟨ht,hf,hB,v,r,hr,hreg,hvt,hvf,hvB⟩ := h
  have hdiv : c = f/B := (eq_div_iff hB₀).mpr (heq.trans (mul_comm ..)).symm
  have hc' : c ∈ normalizedInField E := ⟨hdiv ▸ E.div_mem hf.1 hB.1,hc⟩
  exact ⟨ht,hc',v,r,hr,hreg,hvt,valuation_residual_of_scaled_orders v
    (f := ⟨f,hf⟩) (B := ⟨B,hB⟩) (c := ⟨c,hc'⟩) (Subtype.ext heq) r power seed ord hle hvf hvB⟩

/-- View a subring of the common field inside the integral union, preserving
its own units, factors, and principal-ideal chains. -/
def insideEquiv (D : Subalgebra k Ω) (S : Subring Ω) (hS : S ≤ D.toSubring) :
    S ≃+* S.comap D.val.toRingHom where
  toFun x := ⟨⟨x,hS x.property⟩,x.property⟩
  invFun x := ⟨(x.val : Ω),x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

omit [Algebra k[X] Ω] [IsScalarTower k k[X] Ω] in
theorem strictChain_inside {D : Subalgebra k Ω} {S : Subring Ω} (hS : S ≤ D.toSubring)
    {x : S} (hx : HasStrictPrincipalIdealChainAt x) :
    HasStrictPrincipalIdealChainAt (insideEquiv D S hS x) := by
  let e := insideEquiv D S hS
  apply (not_acc_dvdNotUnit_iff_hasStrictPrincipalIdealChainAt (x := e x)
    ((map_ne_zero_iff _ e.injective).mpr hx.ne_zero)).mp
  intro h
  exact (not_acc_dvdNotUnit_iff_hasStrictPrincipalIdealChainAt hx.ne_zero).mpr hx
    (acc_dvdNotUnit_of_ringEquiv e x h)

variable (D : Subalgebra k Ω) (p : ℕ) [Fact p.Prime] [CharP D p] [Algebra (ZMod p) D]

/-- A positive difference of the two reference orders rules out the late
ratios and hence bounds intrinsic lengths in the specified ambient subring. -/
theorem bounded_of_late_pair_orders (hInt : ∀ c : D, IsIntegral k[X] (c : Ω))
    (L : NonnegativeAdditiveLength D) (y : ℕ → D) (hy : ∀ i, 0 < L.degree (y i))
    (hconst : ∀ x : D, x ≠ 0 → L.degree x=0 → IsIntegral (ZMod p) x)
    (S : Subring Ω) (hS : S ≤ D.toSubring) {w : D} (hw : w ≠ 0)
    (hsmall : HasSmallBlockDivisors L k y w) (seed ord : ℕ) (smaller : ord < seed)
    (stages : ℕ → IntermediateField k Ω)
    (lifts : ∃ cut, ∀ i ≥ cut, ∃ j, NormalizedPairOrders (stages j) (y i) w seed ord)
    (hs : (w : Ω) ∈ S) : HasBoundedFactorizations (⟨(w : Ω),hs⟩ : S) := by
  apply (hasBoundedFactorizations_mulEquiv_iff (insideEquiv D S hS).toMulEquiv _).mp
  apply bounded_of_late_normalized_sheet D p hInt L y hy hconst hw hsmall _ (S.comap D.val.toRingHom) hs
  obtain ⟨cut,H⟩ := lifts
  refine ⟨cut,fun i hi => ?_⟩
  obtain ⟨j,ht,hw',v,r,hr,hreg,hvt,hvw⟩ := H i hi
  refine ⟨stages j,ht,hw',v,hreg,?_⟩
  rw [hvt,hvw,WithZero.exp_lt_exp,neg_lt_neg_iff]
  exact_mod_cast Nat.mul_lt_mul_of_pos_left smaller hr

/-- The power in the terminal slot of a dividing block is tested on its
first available sheet, without choosing a prolongation on the union. -/
theorem terminal_bound_of_pair_orders (hInt : ∀ c : D, IsIntegral k[X] (c : Ω))
    (y : ℕ → D) {R : ℕ} (b : BoundedRatioBlock k R) {f : D} (hd : b.value y ∣ f)
    (seed ord : ℕ) {E : IntermediateField k Ω}
    (h : NormalizedPairOrders E (y (blockTerminal b)) f seed ord) :
    b.exponent (blockTerminal b)*seed ≤ ord := by
  obtain ⟨ht,hf,v,r,hr,hreg,hvt,hvf⟩ := h
  apply terminal_order_le_on_normalized_sheet D hInt E _ f ht hf _ seed ord r hr
    (Dvd.dvd.trans _ hd) v hreg hvt hvf
  exact (Finset.dvd_prod_of_mem (fun j => y j ^ b.exponent j) (b.support.max'_mem _)).mul_left _

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

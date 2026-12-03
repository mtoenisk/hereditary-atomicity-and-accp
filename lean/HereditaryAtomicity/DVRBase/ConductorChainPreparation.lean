import HereditaryAtomicity.DVRBase.FiniteConductorReturn

/-!
# Literal source chains returned by a finite conductor

A finite birational algebra has a proved nonzero conductor. In dimension at
most one a Jacobson top has a positive power in that conductor. Enlarging its
exponent once returns the entire chain, with exactly the endpoints
`x₀^(N-1) * xₙ`, to the original source and its Jacobson radical. No conductor
power or source-return target is assumed. The resulting top retains the exact
unit-times-uniformizer-power identity used in GALL/UCALL.
-/

noncomputable section
open scoped NNReal
namespace HereditaryAtomicity.DVRBase
variable {K : Type*} [Field K]

/-- Exact conductor-returned chain data in the original source ring. -/
structure ConductorScaledChain (A : Subring K) (E : Subalgebra A K)
    (x : ℕ → E) (t : ℕ → A) (floor : ℕ) where
  exponent : ℕ
  one_lt_exponent : 1 < exponent
  exponent_ge : floor ≤ exponent
  endpoint : ℕ → A
  endpoint_ne_zero : ∀ n, endpoint n ≠ 0
  endpoint_eq : ∀ n, (endpoint n : K) = (x 0 : K) ^ (exponent - 1) * (x n : K)
  factor_conductor : x 0 ^ (exponent - 1) ∈ sourceConductor A E
  endpoint_conductor : ∀ n, algebraMap A E (endpoint n) ∈ sourceConductor A E
  endpoint_jacobson : ∀ n, endpoint n ∈ (⊥ : Ideal A).jacobson
  step : ∀ n, endpoint n = endpoint (n + 1) * t n

namespace ConductorScaledChain
variable {A : Subring K} {E : Subalgebra A K} {x : ℕ → E} {t : ℕ → A} {floor : ℕ}
    (C : ConductorScaledChain A E x t floor)

/-- The fixed multiplier itself belongs to the original source through its
actual conductor membership. -/
theorem factor_mem_source : (x 0 : K) ^ (C.exponent - 1) ∈ A :=
  sourceConductor_mem_source A E _ C.factor_conductor

/-- Nonzero returned endpoints retain nonzero original endpoints. -/
theorem original_endpoint_ne_zero (C : ConductorScaledChain A E x t floor) (n : ℕ) : (x n : K) ≠ 0 := by
  intro h
  apply C.endpoint_ne_zero n
  apply Subtype.ext
  change (C.endpoint n : K) = 0
  rw [C.endpoint_eq, h, mul_zero]

/-- The fixed conductor multiplier is nonzero. -/
theorem factor_ne_zero : (x 0 : K) ^ (C.exponent - 1) ≠ 0 :=
  pow_ne_zero _ (C.original_endpoint_ne_zero 0)

/-- A normalized top of order at least one gives the same lower floor on
every returned endpoint when the original chain endpoints are valuation-bounded. -/
theorem endpoint_order_floor (w : Valuation K ℝ≥0)
    (hbounded : ∀ n, w (x n : K) ≤ 1)
    (htop : 1 ≤ realValuationOrder w (x 0 : K)) (n : ℕ) :
    1 ≤ realValuationOrder w (C.endpoint n : K) := by
  rw [C.endpoint_eq, realValuationOrder_mul w C.factor_ne_zero (C.original_endpoint_ne_zero n),
    realValuationOrder_pow]
  have hnonneg := (realValuationOrder_nonneg_iff w (C.original_endpoint_ne_zero n)).mpr (hbounded n)
  have hN : (1 : ℝ) ≤ ((C.exponent - 1 : ℕ) : ℝ) := by
    have := C.one_lt_exponent
    exact_mod_cast (show 1 ≤ C.exponent - 1 by omega)
  nlinarith

/-- The returned top is the exact chosen power of the original top. -/
theorem top : (C.endpoint 0 : K) = (x 0 : K) ^ C.exponent := by
  rw [C.endpoint_eq, ← pow_succ]
  congr 1
  have := C.one_lt_exponent
  omega

/-- An original unit-power normalization survives the conductor scaling with
its exact exponent and source endpoint. This identity itself needs no unit
assumption on `u`; actual unit clients retain their existing unit witness. -/
theorem unit_anchor (u π : K) (m : ℕ) (hanchor : u * (x 0 : K) = π ^ m) :
    u ^ C.exponent * (C.endpoint 0 : K) = π ^ (C.exponent * m) := by
  rw [C.top, ← mul_pow, hanchor, ← pow_mul, Nat.mul_comm m C.exponent]

end ConductorScaledChain

/-- A finite integral birational extension and an actual Jacobson-top chain
supply exact conductor-returned source endpoints, with any prescribed exponent
floor. The input ratios are literal elements of the original source. -/
theorem nonempty_conductorScaledChain (A : Subring K) [IsFractionRing A K]
    [Ring.KrullDimLE 1 A] (E : Subalgebra A K) [Module.Finite A E]
    (x : ℕ → E) (t : ℕ → A) (hx : ∀ n, x n ≠ 0)
    (hxJ : x 0 ∈ (⊥ : Ideal E).jacobson)
    (hstep : ∀ n, x n = x (n + 1) * algebraMap A E (t n)) (floor : ℕ) :
    Nonempty (ConductorScaledChain A E x t floor) := by
  obtain ⟨M, hM, hpow⟩ := exists_all_pow_mem_sourceConductor A E (x 0) hxJ
  let N := max (M + 1) (floor + 1)
  have hMN : M ≤ N - 1 := by dsimp [N]; omega
  have hN : 1 < N := by dsimp [N]; omega
  have hNfloor : floor ≤ N := by dsimp [N]; omega
  have hpowI : x 0 ^ (N - 1) ∈ sourceConductor A E := hpow _ hMN
  have hconductor : ∀ n, x 0 ^ (N - 1) * x n ∈ sourceConductor A E :=
    fun n => (sourceConductor A E).mul_mem_right (x n) hpowI
  let c (n : ℕ) : A := ⟨(x 0 : K) ^ (N - 1) * (x n : K),
    sourceConductor_mem_source A E _ (hconductor n)⟩
  have hce : ∀ n, algebraMap A E (c n) = x 0 ^ (N - 1) * x n := by
    intro n
    apply Subtype.ext
    rfl
  have hmapinj : Function.Injective (algebraMap A E) := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z : E => (z : K)) h
  refine ⟨⟨N, hN, hNfloor, c, ?_, fun _ => rfl, hpowI, ?_, ?_, ?_⟩⟩
  · intro n h
    have hz : (x 0 : K) ^ (N - 1) * (x n : K) = 0 :=
      congrArg (fun z : A => (z : K)) h
    have hxK : ∀ j, (x j : K) ≠ 0 := fun j h0 => hx j (Subtype.ext h0)
    exact mul_ne_zero (pow_ne_zero _ (hxK 0)) (hxK n) hz
  · intro n
    rw [hce]
    exact hconductor n
  · intro n
    apply mem_jacobson_of_integral_map_mem (algebraMap A E)
      Algebra.IsIntegral.isIntegral hmapinj (c n)
    rw [hce]
    apply (⊥ : Ideal E).jacobson.mul_mem_right (x n)
    exact Ideal.pow_mem_of_mem _ hxJ (N - 1) (by omega)
  · intro n
    apply hmapinj
    rw [map_mul, hce, hce, hstep n]
    ring

/-- The genuinely monogenic version: integrality of the specified element
itself supplies module finiteness, hence the nonzero conductor and all returned
source-chain data. No conductor hypothesis is added. -/
theorem nonempty_conductorScaledChain_adjoin (A : Subring K) [IsFractionRing A K]
    [Ring.KrullDimLE 1 A] (u : K) (hu : IsIntegral A u)
    (x : ℕ → Algebra.adjoin A {u}) (t : ℕ → A) (hx : ∀ n, x n ≠ 0)
    (hxJ : x 0 ∈ (⊥ : Ideal (Algebra.adjoin A {u})).jacobson)
    (hstep : ∀ n, x n = x (n + 1) * algebraMap A (Algebra.adjoin A {u}) (t n))
    (floor : ℕ) :
    Nonempty (ConductorScaledChain A (Algebra.adjoin A {u}) x t floor) := by
  let : Module.Finite A (Algebra.adjoin A {u}) := Algebra.finite_adjoin_simple_of_isIntegral hu
  exact nonempty_conductorScaledChain A (Algebra.adjoin A {u}) x t hx hxJ hstep floor

/-- The exact monogenic source-chain and anchor assembly, with all conductor
and positive-power choices discharged from the original algebraic hypotheses. -/
theorem exists_conductor_scaled_chain_and_anchor (A : Subring K) [IsFractionRing A K]
    [Ring.KrullDimLE 1 A] (u : K) (hu : IsIntegral A u)
    (x : ℕ → Algebra.adjoin A {u}) (t : ℕ → A) (hx : ∀ n, x n ≠ 0)
    (hxJ : x 0 ∈ (⊥ : Ideal (Algebra.adjoin A {u})).jacobson)
    (hstep : ∀ n, x n = x (n + 1) * algebraMap A (Algebra.adjoin A {u}) (t n))
    (π : K) (m : ℕ) (hanchor : u * (x 0 : K) = π ^ m) (floor : ℕ) :
    ∃ C : ConductorScaledChain A (Algebra.adjoin A {u}) x t floor,
      u ^ C.exponent * (C.endpoint 0 : K) = π ^ (C.exponent * m) := by
  obtain ⟨C⟩ := nonempty_conductorScaledChain_adjoin A u hu x t hx hxJ hstep floor
  exact ⟨C, C.unit_anchor u π m hanchor⟩

end HereditaryAtomicity.DVRBase

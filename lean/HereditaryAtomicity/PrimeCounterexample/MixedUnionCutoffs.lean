import HereditaryAtomicity.PrimeCounterexample.MixedUnionSize
import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedStage
import HereditaryAtomicity.PrimeCounterexample.CutoffBlocks

/-! # Divisor floors and bounded ratio blocks with the actual mixed union size -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedUnionSize

open CharTwoCounterexample StageUnion SmallDivisorDescent MixedDivisorDegree MixedPrincipalSize

variable {ι k U : Type*} [Field k] [Field U] [Algebra (Seed ι k) U]
variable (A : ℕ →o Subalgebra (Seed ι k) U) [∀ i, IsIntegrallyClosed (A i)]
    [∀ i, Module.Finite (Seed ι k) (A i)] [∀ i, FaithfulSMul (Seed ι k) (A i)]

attribute [local instance] FractionRing.liftAlgebra

omit [∀ i, IsIntegrallyClosed (A i)] [∀ i, FaithfulSMul (Seed ι k) (A i)] in
/-- Successive inclusions between stages are integral over the old stage. -/
theorem integral_inclusion {i j : ℕ} (h : i ≤ j) :
    (Subalgebra.inclusion (A.monotone h)).toRingHom.IsIntegral := by
  let φ := Subalgebra.inclusion (A.monotone h)
  let : Algebra (A i) (A j) := φ.toAlgebra
  let : IsScalarTower (Seed ι k) (A i) (A j) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module.Finite (A i) (A j) := .of_restrictScalars_finite (Seed ι k) _ _
  exact algebraMap_isIntegral_iff.mpr inferInstance

/-- The true normalized degree supplies the subunit divisor floor for every
power represented by this tail, on exactly this tower. -/
theorem surviving_power_floor {F : Type*} [Field F] [IsAlgClosed F]
    {c j R : ℕ} (ordinary : ℕ → Prop) (t : ∀ i, A (i+1)) (endpoint : ∀ i, A i)
    (hactive : ∀ i (P : A i →+* F), P (endpoint i) = 0 → ∃ Q : A (i+1) →+* F,
      Q.comp (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom = P ∧ Q (endpoint (i+1)) = 0)
    (hzero : ∀ i, ordinary i → ∀ P : A i →+* F, P (endpoint i) = 0 → ∃ Q : A (i+1) →+* F,
      Q.comp (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom = P ∧ Q (t i) = 0)
    (x : A j) (P : A j →+* F) (hP : P (endpoint j) = 0) (hx : P x ≠ 0)
    (n : ℕ) (f : A c) (hrep : inclusion A c f = (inclusion A j x)^n)
    (steps : InterleavedDivisorSteps (afterCutoff A c) f (fun i => ordinary (c+i))
      (fun i => t (c+i)) (ambient A) R) : HasDivisorFloor (length A) ((inclusion A j x)^n) :=
  DivisorCutoff.surviving_power_hasDivisorFloor (length A) (fun a => (ambient_in_union A a).symm)
    steps endpoint (fun _ => integral_inclusion A (Nat.le_succ _)) hactive hzero x P hP hx n hrep
    (quantum_pos A (max c j)) (fun a _ => stage_lattice A (max c j) a)

private abbrev fractionAlgebra (B : Type*) [CommRing B] [IsDomain B] [Algebra (Seed ι k) B]
    [FaithfulSMul (Seed ι k) B] : Algebra (FractionRing (Seed ι k)) (FractionRing B) :=
  FractionRing.liftAlgebra (Seed ι k) (FractionRing B)

local instance (i : ℕ) : Algebra (FractionRing (Seed ι k)) (FractionRing (A i)) :=
  fractionAlgebra (ι := ι) (k := k) (A i)

/-- Every nonzero finite-stage dividend eventually has an interleaved divisor descent. -/
abbrev DivisorTails (ordinary : ℕ → Prop) (u : ∀ i, A (i+1)) :=
  ∀ j (w : A j), w ≠ 0 → ∃ c ≥ j, ∃ R : ℕ, ∃ f : A c, inclusion A c f = inclusion A j w ∧
    InterleavedDivisorSteps (afterCutoff A c) f (fun i => ordinary (c+i))
      (fun i => u (c+i)) (ambient A) R

/-- Every positive power of a surviving element has a divisor floor. The cutoff
is chosen anew for its actual power dividend. -/
theorem surviving_powers_of_tails {F : Type*} [Field F] [IsAlgClosed F]
    (ordinary : ℕ → Prop) (t : ∀ i, A (i+1)) (endpoint : ∀ i, A i)
    (htails : DivisorTails A ordinary t)
    (hactive : ∀ i (P : A i →+* F), P (endpoint i) = 0 → ∃ Q : A (i+1) →+* F,
      Q.comp (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom = P ∧ Q (endpoint (i+1)) = 0)
    (hzero : ∀ i, ordinary i → ∀ P : A i →+* F, P (endpoint i) = 0 → ∃ Q : A (i+1) →+* F,
      Q.comp (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom = P ∧ Q (t i) = 0)
    (j : ℕ) (x : A j) (P : A j →+* F) (hP : P (endpoint j) = 0) (hx : P x ≠ 0) (n : ℕ) :
    HasDivisorFloor (length A) ((inclusion A j x)^n) := by
  have hx0 : x ≠ 0 := fun h => hx (by rw [h,map_zero])
  obtain ⟨c,_,N,f,he,hf⟩ := htails j (x^n) (pow_ne_zero n hx0)
  exact surviving_power_floor A ordinary t endpoint hactive hzero x P hP hx n f
    (he.trans (map_pow _ _ _)) hf

section Constants

variable [Nonempty ι] [∀ i, Algebra k (A i)] [∀ i, IsScalarTower k (Seed ι k) (A i)]
  [∀ i, Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing (A i))]
  [Algebra k (ring A)] [IsScalarTower k (Seed ι k) (ring A)]

/-- Size zero on the union forces algebraicity over the fixed seed constants,
using the single boundary on the stage at which the element first appears. -/
theorem isAlgebraic_of_length_zero
    (unique : ∀ i, ∃ Q : BoundaryFibre (ι := ι) (k := k) (A i), ∀ q, q = Q)
    (x : ring A) (hx : x ≠ 0) (hsize : (length A).degree x = 0) : IsAlgebraic k x := by
  obtain ⟨i,hi⟩ := (mem_ring A).mp x.property
  let a : A i := ⟨x,hi⟩
  obtain ⟨Q,hQ⟩ := unique i
  have ha : a ≠ 0 := fun h => hx ((congrArg (inclusion A i) h).trans (map_zero _))
  have hs : size (ι := ι) (k := k) (A i) a = 0 := (length_inclusion A i a).symm.trans hsize
  exact ((MixedSizeConstants.isAlgebraic_of_size_zero (A i) Q hQ a ha hs).isIntegral.map
    ((inclusion A i).restrictScalars k)).isAlgebraic

/-- The size-zero hypothesis for arbitrary subrings is over the prime field,
including when the final constant field is an infinite algebraic extension. -/
theorem integral_over_prime_of_length_zero {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) k] [Algebra.IsIntegral (ZMod p) k] [Algebra (ZMod p) (ring A)]
    [IsScalarTower (ZMod p) k (ring A)]
    (unique : ∀ i, ∃ Q : BoundaryFibre (ι := ι) (k := k) (A i), ∀ q, q = Q)
    (x : ring A) (hx : x ≠ 0) (hsize : (length A).degree x = 0) : IsIntegral (ZMod p) x :=
  isIntegral_trans x (isAlgebraic_of_length_zero A unique x hx hsize).isIntegral

/-- Over the final constants the zero-size coefficients are scalars. The
algebraically closed field is only a test for geometric integrality. -/
theorem scalar_of_length_zero {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (i : ℕ) [IsDomain (TensorProduct k Ω (A i))]
    (Q : BoundaryFibre (ι := ι) (k := k) (A i)) (hQ : ∀ q, q = Q)
    (a : A i) (ha : a ≠ 0) (hs : (length A).degree (inclusion A i a) = 0) :
    ∃ v : k, inclusion A i a = algebraMap k (ring A) v := by
  rw [length_inclusion] at hs
  obtain ⟨v,hv⟩ := MixedEmbeddedStage.full_constants_of_geometricDomain (L := Ω) a
    (MixedSizeConstants.isAlgebraic_of_size_zero (A i) Q hQ a ha hs).isIntegral
  exact ⟨v, hv ▸ ((inclusion A i).restrictScalars k).commutes v⟩

/-- Small positive divisors yield bounded ordinary ratio blocks with a scalar
in the final constant field and cutoff spacing from the very same tower. -/
theorem small_blocks {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (ordinary : ℕ → Prop) (u : ∀ i, A (i+1)) (index : ℕ → ℕ)
    (hinj : Set.InjOn index {i | ordinary i}) (t : ℕ → ring A)
    (ht : ∀ i, ordinary i → t (index i) = inclusion A (i+1) (u i))
    (c R : ℕ) [IsDomain (TensorProduct k Ω (A c))]
    (Q : BoundaryFibre (ι := ι) (k := k) (A c)) (hQ : ∀ q, q = Q)
    (f : A c) (hf : f ≠ 0)
    (steps : InterleavedDivisorSteps (afterCutoff A c) f (fun i => ordinary (c+i))
      (fun i => u (c+i)) (ambient A) R) : HasSmallBlockDivisors (length A) k t (inclusion A c f) :=
  DivisorCutoff.hasSmallBlockDivisors_of_cutoff (length A) (ambient A) (fun x => (ambient_in_union A x).symm)
    ordinary u index hinj t ht c R f hf steps (quantum_pos A c) (fun b _ => stage_lattice A c b)
    (scalar_of_length_zero (Ω := Ω) A c Q hQ)

/-- Every nonzero element of the actual union has the bounded-block divisor
property from its own future rounds. -/
theorem small_blocks_of_tails {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    [∀ i, IsDomain (TensorProduct k Ω (A i))]
    (unique : ∀ i, ∃ Q : BoundaryFibre (ι := ι) (k := k) (A i), ∀ q, q = Q)
    (ordinary : ℕ → Prop) (u : ∀ i, A (i+1)) (index : ℕ → ℕ)
    (hinj : Set.InjOn index {i | ordinary i}) (t : ℕ → ring A)
    (ht : ∀ i, ordinary i → t (index i) = inclusion A (i+1) (u i))
    (htails : DivisorTails A ordinary u) (w : ring A) (hw : w ≠ 0) :
    HasSmallBlockDivisors (length A) k t w := by
  obtain ⟨j,hj⟩ := (mem_ring A).mp w.property
  let x : A j := ⟨w,hj⟩
  have hx : x ≠ 0 := fun h => hw ((congrArg (inclusion A j) h).trans (map_zero _))
  obtain ⟨c,_,R,f,hrep,hs⟩ := htails j x hx
  have hf : f ≠ 0 := fun h => hw (hrep.symm.trans ((congrArg (inclusion A c) h).trans (map_zero _)))
  obtain ⟨Q,hQ⟩ := unique c
  change HasSmallBlockDivisors (length A) k t (inclusion A j x)
  rw [← hrep]
  exact small_blocks (Ω := Ω) A ordinary u index hinj t ht c R Q hQ f hf hs

end Constants
end HereditaryAtomicity.PrimeCounterexample.MixedUnionSize

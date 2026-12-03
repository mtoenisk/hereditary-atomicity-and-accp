import HereditaryAtomicity.CharTwoCounterexample.PoleGluing
import HereditaryAtomicity.PrimeCounterexample.MixedSizeTower
import HereditaryAtomicity.PrimeCounterexample.MixedSizeConstants

/-! # The normalized affine norm length on the mixed union

The polynomial seed and the ambient embedding are fixed. Finite normal stages
may have different fields of constants. Every inclusion preserves the size,
and the quantum at any finite stage depends on its actual field degree.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedUnionSize

open CharTwoCounterexample.StageUnion MixedDivisorDegree MixedPrincipalSize
open scoped nonZeroDivisors

variable {ι k U : Type*} [Field k] [Field U] [Algebra (Seed ι k) U]
local notation "S" => Seed ι k
variable (A : ℕ →o Subalgebra (Seed ι k) U) [∀ i, IsIntegrallyClosed (A i)]
    [∀ i, Module.Finite (Seed ι k) (A i)] [∀ i, FaithfulSMul (Seed ι k) (A i)]

attribute [local instance] FractionRing.liftAlgebra

/-- The norm sizes of two embedded finite stages agree on their intersection. -/
theorem size_inclusion {i j : ℕ} (h : i ≤ j) (a : A i) :
    size (ι := ι) (k := k) (A j) (Subalgebra.inclusion (A.monotone h) a) =
      size (ι := ι) (k := k) (A i) a := by
  let φ := Subalgebra.inclusion (A.monotone h)
  let : Algebra (A i) (A j) := φ.toAlgebra
  let : IsScalarTower S (A i) (A j) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : FaithfulSMul (A i) (A j) := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (Subalgebra.inclusion_injective _)
  let : Module.Finite (A i) (A j) := .of_restrictScalars_finite S _ _
  by_cases ha : a = 0
  · subst a
    simp [size]
  · exact MixedSizeTower.size_algebraMap (ι := ι) (k := k) (A i) (A j) a ha

/-- A positive lattice spacing supplied by the field degree of the embedded stage. -/
def quantum (i : ℕ) : ℝ := 8 / (Module.finrank (FractionRing S) (FractionRing (A i)) : ℝ)

private theorem pos_fraction_degree (B : Type*) [CommRing B] [IsDomain B] [Algebra S B]
    [Module.Finite S B] [FaithfulSMul S B] : 0 < Module.finrank (FractionRing S) (FractionRing B) := by
  have : FiniteDimensional (FractionRing S) (FractionRing B) := .of_isLocalization S B S⁰
  exact Module.finrank_pos

omit [∀ i, IsIntegrallyClosed (A i)] in
theorem quantum_pos (i : ℕ) : 0 < quantum A i := by
  unfold quantum
  exact div_pos (by norm_num) (by exact_mod_cast pos_fraction_degree (ι := ι) (k := k) (A i))


/-- Normalized size on the very same union of increasing embedded rings. -/
def length : NonnegativeAdditiveLength (ring A) :=
  glueLength A (fun i => MixedPrincipalSize.length (ι := ι) (k := k) (A i))
    (fun _ _ h a => size_inclusion A h a)

theorem length_inclusion (i : ℕ) (a : A i) :
    (length A).degree (inclusion A i a) = size (ι := ι) (k := k) (A i) a :=
  glueLength_inclusion A _ _ i a

/-- Ambient representative of the size for the signed-basis and interleaved descent APIs. -/
def ambient (x : U) : ℝ := by
  classical
  exact if h : x ∈ ring A then (length A).degree ⟨x,h⟩ else 0

@[simp] theorem ambient_in_union (x : ring A) : ambient A (x : U) = (length A).degree x := by
  classical
  simp [ambient, x.property]

@[simp] theorem ambient_in_stage (i : ℕ) (x : A i) :
    ambient A (x : U) = size (ι := ι) (k := k) (A i) x :=
  (ambient_in_union A (inclusion A i x)).trans (length_inclusion A i x)

/-- The actual union size on a stage is an integral multiple of its field-degree quantum. -/
theorem stage_lattice (i : ℕ) (a : A i) :
    ∃ n : ℤ, (length A).degree (inclusion A i a) = quantum A i * n := by
  refine ⟨(Algebra.intNorm S (A i) a).totalDegree, ?_⟩
  rw [length_inclusion]
  simp only [size, quantum, Int.cast_natCast]
  ring

/-- Every nonzero nonunit of the same union has strictly positive size. -/
theorem positive_of_nonunit (a : ring A) (ha : a ≠ 0) (hnu : ¬ IsUnit a) : 0 < (length A).degree a := by
  obtain ⟨i,hi⟩ := (mem_ring A).mp a.property
  let b : A i := ⟨a,hi⟩
  change 0 < (length A).degree (inclusion A i b)
  rw [length_inclusion]
  exact size_pos_of_nonunit (A i) b (fun h => ha (congrArg (inclusion A i) h |>.trans (map_zero _)))
    (fun h => hnu (h.map (inclusion A i)))

end HereditaryAtomicity.PrimeCounterexample.MixedUnionSize

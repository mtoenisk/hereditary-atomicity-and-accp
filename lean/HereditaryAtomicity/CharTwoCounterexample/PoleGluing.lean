import HereditaryAtomicity.CharTwoCounterexample.StageUnion
import HereditaryAtomicity.AdditiveLengthCriteria

/-! Gluing the pole sizes on an increasing sequence of embedded affine rings. -/

namespace HereditaryAtomicity.CharTwoCounterexample.StageUnion

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (A : ℕ →o Subalgebra R K)

private theorem lifts (x : ring A) : ∃ n, (x : K) ∈ A n :=
  (mem_ring A).mp x.property

/-- The value at an arbitrary stage containing the given element of the union. -/
noncomputable def glueValue {β : Type*} (f : (n : ℕ) → A n → β) (x : ring A) : β :=
  f (Classical.choose (lifts A x)) ⟨x, Classical.choose_spec (lifts A x)⟩

theorem glueValue_eq {β : Type*} (f : (n : ℕ) → A n → β)
    (h : ∀ i j (hij : i ≤ j) (a : A i), f j (Subalgebra.inclusion (A.monotone hij) a) = f i a)
    (x : ring A) {i : ℕ} (hx : (x : K) ∈ A i) : glueValue A f x = f i ⟨x, hx⟩ := by
  let n := Classical.choose (lifts A x)
  let a : A n := ⟨x, Classical.choose_spec (lifts A x)⟩
  let b : A i := ⟨x, hx⟩
  change f n a = f i b
  exact (h n (max n i) (Nat.le_max_left ..) a).symm.trans (h i (max n i) (Nat.le_max_right ..) b)

/-- A compatible family of affine lengths induces a nonnegative additive length
on the actual stage union. -/
noncomputable def glueLength (L : (n : ℕ) → NonnegativeAdditiveLength (A n))
    (h : ∀ i j (hij : i ≤ j) (a : A i),
      (L j).degree (Subalgebra.inclusion (A.monotone hij) a) = (L i).degree a) :
    NonnegativeAdditiveLength (ring A) where
  degree := glueValue A fun n => (L n).degree
  nonneg x hx := by
    obtain ⟨i, hi⟩ := lifts A x
    rw [glueValue_eq A _ h x hi]
    exact (L i).nonneg _ (fun hz => hx (Subtype.ext (congrArg (fun t : A i => (t : K)) hz)))
  map_mul x y hx hy := by
    classical
    obtain ⟨i, hi⟩ := exists_stage A {x, y}
    let a : A i := ⟨x, hi _ (by simp)⟩
    let b : A i := ⟨y, hi _ (by simp)⟩
    rw [glueValue_eq A _ h (x * y) ((A i).mul_mem a.property b.property),
      glueValue_eq A _ h x a.property, glueValue_eq A _ h y b.property]
    apply (L i).map_mul a b
    · exact fun hz => hx (Subtype.ext (congrArg (fun t : A i => (t : K)) hz))
    · exact fun hz => hy (Subtype.ext (congrArg (fun t : A i => (t : K)) hz))

/-- The glued length equals the original length on every stage, including zero. -/
theorem glueLength_inclusion (L : (n : ℕ) → NonnegativeAdditiveLength (A n))
    (h : ∀ i j (hij : i ≤ j) (a : A i),
      (L j).degree (Subalgebra.inclusion (A.monotone hij) a) = (L i).degree a)
    (n : ℕ) (a : A n) :
    (glueLength A L h).degree (inclusion A n a) = (L n).degree a :=
  glueValue_eq A _ h _ a.property

end HereditaryAtomicity.CharTwoCounterexample.StageUnion

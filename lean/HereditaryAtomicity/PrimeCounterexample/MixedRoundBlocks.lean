import HereditaryAtomicity.PrimeCounterexample.MixedUnionCutoffs

/-! # Bounded ordinary divisor blocks on the mixed tower -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedUnionSize

open CharTwoCounterexample StageUnion SmallDivisorDescent MixedDivisorDegree MixedPrincipalSize

noncomputable section

attribute [local instance] FractionRing.liftAlgebra

variable {ι k U : Type*} [Field k] [Field U] [Algebra (Seed ι k) U]
    (A : ℕ →o Subalgebra (Seed ι k) U) [∀ i, IsIntegrallyClosed (A i)]
    [∀ i, Module.Finite (Seed ι k) (A i)] [∀ i, FaithfulSMul (Seed ι k) (A i)]

local notation "L" => size (ι := ι) (k := k)

/-- After each dividend's cutoff, ordinary descents and balanced floors give
the tails used by the mixed small-block and surviving-power theorems. -/
theorem divisorTails_of_eventual_descent (ordinary : ℕ → Prop) (y : ∀ i, A (i+1))
    (hgap : ∀ i, ¬ ordinary i → ∀ g : A (i+1), (g : U) ∉ A i → 1 ≤ L (A (i+1)) g)
    (tail : ∀ j (f : A j), f ≠ 0 → ∃ c ≥ j, ∃ R : ℕ, ∀ i (_ : c ≤ i) (hji : j ≤ i),
      ordinary i → ∀ g : A (i+1), g ∣ Subalgebra.inclusion (A.monotone (hji.trans (Nat.le_succ _))) f →
        L (A (i+1)) g < 1 → ∃ (b : A i) (a : ℕ), b ∣ Subalgebra.inclusion (A.monotone hji) f ∧
          a ≤ R ∧ (g : U) = (b : U) * (y i : U)^a) : DivisorTails A ordinary y := by
  intro j f hf
  obtain ⟨c,hjc,R,hd⟩ := tail j f hf
  let fc := Subalgebra.inclusion (A.monotone hjc) f
  refine ⟨c,hjc,R,fc,rfl, ?_⟩
  apply DivisorCutoff.interleaved_of_normal_integral_steps
  · intro i; exact inferInstanceAs (IsIntegrallyClosed (A (c+i)))
  · intro i; exact integral_inclusion A (Nat.le_succ (c+i))
  · intro i x y hx hy
    exact (ambient_in_stage A (c+i) (x*y : A (c+i))).trans
      (((MixedPrincipalSize.length (ι := ι) (k := k) (A (c+i))).map_mul x y hx hy).trans
        (congrArg₂ (·+·) (ambient_in_stage A (c+i) x) (ambient_in_stage A (c+i) y)).symm)
  · intro i x hx
    rw [ambient_in_stage A (c+i) x]
    exact (MixedPrincipalSize.length (ι := ι) (k := k) (A (c+i))).nonneg _ hx
  · intro i ho g hg hs
    rw [ambient_in_stage A (c+i+1) g] at hs
    exact hd (c+i) (Nat.le_add_right c i) (hjc.trans (Nat.le_add_right c i)) ho g hg hs
  · intro i ho g hg
    rw [ambient_in_stage A (c+i+1) g]
    exact hgap _ ho g hg

end
end HereditaryAtomicity.PrimeCounterexample.MixedUnionSize

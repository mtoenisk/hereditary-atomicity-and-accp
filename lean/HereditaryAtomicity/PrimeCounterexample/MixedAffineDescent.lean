import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Trace.Basic

/-! # Affine descent over a finite Galois extension

An affine algebra with a semilinear Galois action is obtained from its fixed
algebra by extending constants. This permits deck permutations in the
Galois action and works when the characteristic divides its order.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

open scoped TensorProduct
open Module

variable {K E A : Type*} [Field K] [Field E] [Algebra K E]
  [CommRing A] [Algebra K A] [Algebra E A] [IsScalarTower K E A]

/-- Algebra automorphisms of the chart covering the automorphisms of constants. -/
structure Action (K E A : Type*) [Field K] [Field E] [Algebra K E] [CommRing A]
    [Algebra K A] [Algebra E A] where
  act : (E ≃ₐ[K] E) →* (A ≃ₐ[K] A)
  onConstants : ∀ σ t, act σ (algebraMap E A t) = algebraMap E A (σ t)

variable (ρ : Action K E A)

/-- The coordinate algebra of the descended form. -/
def fixed : Subalgebra K A where
  carrier := {x | ∀ σ, ρ.act σ x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' hx hy σ := by rw [map_add, hx σ, hy σ]
  one_mem' := fun _ => map_one _
  mul_mem' hx hy σ := by rw [map_mul, hx σ, hy σ]
  algebraMap_mem' t σ := (ρ.act σ).commutes t

omit [IsScalarTower K E A] in
theorem act_smul (σ : E ≃ₐ[K] E) (t : E) (a : A) :
    ρ.act σ (t • a) = σ t • ρ.act σ a := by
  simp only [Algebra.smul_def, map_mul, ρ.onConstants]

variable [FiniteDimensional K E] [IsGalois K E]

/-- The unnormalized Galois trace always has values in the fixed algebra. -/
def invariantTrace (a : A) : fixed ρ :=
  ⟨∑ σ, ρ.act σ a, fun g => by
    rw [map_sum]
    change (∑ σ, (ρ.act g * ρ.act σ) a) = _
    simp only [← map_mul]
    exact Function.Bijective.sum_comp (Group.mulLeft_bijective g) (fun σ => ρ.act σ a)⟩

omit [IsScalarTower K E A] [IsGalois K E] in
private theorem invariantTrace_add (a b : A) :
    invariantTrace ρ (a+b) = invariantTrace ρ a + invariantTrace ρ b :=
  Subtype.ext (by simp [invariantTrace, Finset.sum_add_distrib])

private theorem invariantTrace_smul_fixed (u : E) (v : fixed ρ) :
    invariantTrace ρ (u • (v : A)) = Algebra.trace K E u • v := by
  apply Subtype.ext
  change (∑ σ, ρ.act σ (u • (v : A))) = Algebra.trace K E u • (v : A)
  have hv (σ : E ≃ₐ[K] E) : ρ.act σ (v : A) = v := v.property σ
  simp only [act_smul, hv, ← Finset.sum_smul, ← trace_eq_sum_automorphisms, algebraMap_smul]

/-- The natural comparison sends a pure tensor to scalar multiplication. -/
def comparison : E ⊗[K] fixed ρ →ₐ[E] A :=
  AlgHom.liftEquiv K E (fixed ρ) A (fixed ρ).val

omit [FiniteDimensional K E] [IsGalois K E] in
@[simp] theorem comparison_tmul (t : E) (v : fixed ρ) :
    comparison ρ (t ⊗ₜ[K] v) = t • (v : A) := rfl

omit [IsGalois K E] in
private theorem comparison_surjective : Function.Surjective (comparison ρ) := by
  classical
  let b := Module.Free.chooseBasis K E
  have hspan : Submodule.span E (Set.range fun i (σ : E ≃ₐ[K] E) => σ (b i)) = ⊤ := by
    apply span_flip_eq_top_iff_linearIndependent.mpr
    exact ((linearIndependent_algHom_toLinearMap K E E).comp _
      (algEquivEquivAlgHom K E).injective).map' _ (b.constr E).symm.ker
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (hspan ▸ Submodule.mem_top (x := Pi.single 1 (1 : E)))
  intro a
  refine ⟨∑ i, c i ⊗ₜ[K] invariantTrace ρ (b i • a), ?_⟩
  rw [map_sum]
  simp only [comparison_tmul, invariantTrace, act_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have he (σ : E ≃ₐ[K] E) : ∑ i, c i * σ (b i) = (Pi.single 1 (1 : E) : (E ≃ₐ[K] E) → E) σ := by
    simpa using congrFun hc σ
  simp [he, Pi.single_apply]

include ρ in
private theorem comparison_injective : Function.Injective (comparison ρ) := by
  classical
  let b := Module.Free.chooseBasis K E
  let recov (a : A) : E ⊗[K] fixed ρ :=
    ∑ i, b.traceDual i ⊗ₜ[K] invariantTrace ρ (b i • a)
  have linv : Function.LeftInverse recov (comparison ρ) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul t v =>
      simp only [comparison_tmul, recov, smul_smul, invariantTrace_smul_fixed,
        ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
      congr 1
      convert b.traceDual.sum_repr t using 2 with i
      rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm]
    | add x y hx hy =>
      calc
        recov (comparison ρ (x + y)) = recov (comparison ρ x) + recov (comparison ρ y) := by
          simp only [map_add, recov, smul_add, invariantTrace_add, TensorProduct.tmul_add,
            Finset.sum_add_distrib]
        _ = x + y := congrArg₂ (· + ·) hx hy
  exact linv.injective

/-- Extending the constants of the descended affine algebra recovers the
original algebra, with its original scalar multiplication. -/
def baseChangeEquiv : E ⊗[K] fixed ρ ≃ₐ[E] A :=
  AlgEquiv.ofBijective (comparison ρ) ⟨comparison_injective ρ, comparison_surjective ρ⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

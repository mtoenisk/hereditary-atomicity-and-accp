import HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Rational points of the descended affine twist

For a semilinear action over a finite Galois extension, points over the base
field are the geometric points over the extension that respect the action.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

open scoped TensorProduct

variable {K E A : Type*} [Field K] [Field E] [Algebra K E]
  [CommRing A] [Algebra K A] [Algebra E A] [IsScalarTower K E A]
  [FiniteDimensional K E] [IsGalois K E] (ρ : Action K E A)

/-- Finite presentation descends to the affine twist. -/
theorem fixed_finitePresentation [Algebra.FinitePresentation E A] :
    Algebra.FinitePresentation K (fixed ρ) := by
  let : Algebra.FinitePresentation E (E ⊗[K] fixed ρ) :=
    Algebra.FinitePresentation.equiv (baseChangeEquiv ρ).symm
  exact Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat E

/-- Over any further extension of the constants, the descended component
recovers the given geometric algebra with its original scheme structure. -/
def furtherBaseChangeEquiv (Ω : Type*) [CommRing Ω] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower K E Ω] : Ω ⊗[K] fixed ρ ≃ₐ[Ω] Ω ⊗[E] A :=
  (Algebra.TensorProduct.cancelBaseChange K E Ω Ω _).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω) (baseChangeEquiv ρ))

theorem furtherBaseChange_isDomain_iff (Ω : Type*) [CommRing Ω] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower K E Ω] : IsDomain (Ω ⊗[K] fixed ρ) ↔ IsDomain (Ω ⊗[E] A) :=
  (furtherBaseChangeEquiv ρ Ω).toRingEquiv.toMulEquiv.isDomain_iff

/-- Geometric points obeying the given descent datum. -/
abbrev EquivariantPoint := {f : A →ₐ[E] E // ∀ σ a, f (ρ.act σ a) = σ (f a)}

private def extendHom (f : fixed ρ →ₐ[K] K) : A →ₐ[E] E :=
  (AlgHom.liftEquiv K E (fixed ρ) E ((Algebra.ofId K E).comp f)).comp
    (baseChangeEquiv ρ).symm.toAlgHom

private theorem extend_fixed (f : fixed ρ →ₐ[K] K) (v : fixed ρ) :
    extendHom ρ f v = algebraMap K E (f v) := by
  have h : (baseChangeEquiv ρ) (1 ⊗ₜ[K] v) = (v : A) := one_smul E _
  rw [← h]
  simp [extendHom]

/-- Finite Galois descent expresses every element as a sum of scalar
multiples of elements of the fixed algebra. -/
theorem gen_induction {P : A → Prop} (ht : ∀ t : E, ∀ v : fixed ρ, P (t • (v : A)))
    (ha : ∀ x y, P x → P y → P (x + y)) (x : A) : P x := by
  obtain ⟨z, rfl⟩ := (baseChangeEquiv ρ).surjective x
  induction z using TensorProduct.inductionOn with
  | tmul t v => exact ht t v
  | add x y hx hy => simpa using ha _ _ hx hy

private def extendPoint (f : fixed ρ →ₐ[K] K) : EquivariantPoint ρ :=
  ⟨extendHom ρ f, fun σ => gen_induction ρ (fun t v => by
    rw [act_smul, v.property σ, map_smul, map_smul, extend_fixed, smul_eq_mul, smul_eq_mul,
      map_mul, AlgEquiv.commutes]) (fun x y hx hy => by simp only [map_add, hx, hy])⟩

private def restrictPoint (f : EquivariantPoint ρ) : fixed ρ →ₐ[K] K :=
  (Algebra.botEquiv K E).toAlgHom.comp
    (((f.val.restrictScalars K).comp (fixed ρ).val).codRestrict ⊥ fun v =>
      (IsGalois.mem_range_algebraMap_iff_fixed (f.val v)).mpr fun σ =>
        (f.property σ v).symm.trans (congrArg f.val (v.property σ)))

private theorem restrict_value (f : EquivariantPoint ρ) (v : fixed ρ) :
    algebraMap K E (restrictPoint ρ f v) = f.val v := by
  let t : (⊥ : Subalgebra K E) := ⟨f.val v,
    (IsGalois.mem_range_algebraMap_iff_fixed (f.val v)).mpr fun σ =>
      (f.property σ v).symm.trans (congrArg f.val (v.property σ))⟩
  exact congrArg Subtype.val ((Algebra.botEquiv K E).symm_apply_apply t)

/-- The comparison between rational points of the descended form and the
twisted fixed points over the extension is a bijection. -/
def pointsEquiv : (fixed ρ →ₐ[K] K) ≃ EquivariantPoint ρ where
  toFun := extendPoint ρ
  invFun := restrictPoint ρ
  left_inv f := by
    ext v
    apply (algebraMap K E).injective
    exact (restrict_value ρ _ v).trans (extend_fixed ρ f v)
  right_inv f := by
    apply Subtype.ext
    ext x
    apply gen_induction ρ _ (fun _ _ hx hy => by simp only [map_add, hx, hy]) x
    intro t v
    change extendHom ρ (restrictPoint ρ f) (t • (v : A)) = f.val (t • (v : A))
    rw [map_smul, map_smul, extend_fixed, restrict_value]

end HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

import HereditaryAtomicity.PrimeCounterexample.MixedAffineTwistPoints

/-! # Points over further extensions of the base field

The same descended affine variety can be counted over many finite fields.
Galois acts on its geometric chart by restriction to the splitting constants.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

open scoped TensorProduct

variable {K E A F Ω : Type*} [Field K] [Field E] [Algebra K E]
  [CommRing A] [Algebra K A] [Algebra E A] [IsScalarTower K E A]
  [FiniteDimensional K E] [IsGalois K E] [Field F] [Field Ω]
  [Algebra K F] [Algebra K Ω] [Algebra F Ω] [Algebra E Ω]
  [IsScalarTower K F Ω] [IsScalarTower K E Ω] [FiniteDimensional F Ω] [IsGalois F Ω]
  (ρ : Action K E A) (r : (Ω ≃ₐ[F] Ω) → (E ≃ₐ[K] E))
  (hr : ∀ g t, g (algebraMap E Ω t) = algebraMap E Ω (r g t))

/-- Equivariance uses the Galois action at the new field of definition. -/
abbrev ExtensionPoint :=
  {f : A →ₐ[E] Ω // ∀ g a, f (ρ.act (r g) a) = g (f a)}

private def extendOver (f : fixed ρ →ₐ[K] F) : A →ₐ[E] Ω :=
  (AlgHom.liftEquiv K E (fixed ρ) Ω ((IsScalarTower.toAlgHom K F Ω).comp f)).comp
    (baseChangeEquiv ρ).symm.toAlgHom

omit [FiniteDimensional F Ω] [IsGalois F Ω] in
private theorem extendOver_fixed (f : fixed ρ →ₐ[K] F) (v : fixed ρ) :
    extendOver ρ f v = algebraMap F Ω (f v) := by
  have h : (baseChangeEquiv ρ) (1 ⊗ₜ[K] v) = (v : A) := one_smul E _
  rw [← h]
  simp [extendOver]

private def extendPointOver (f : fixed ρ →ₐ[K] F) : ExtensionPoint ρ r :=
  ⟨extendOver ρ f, fun g => gen_induction ρ (fun t v => by
    rw [act_smul, v.property (r g), map_smul, map_smul, extendOver_fixed, Algebra.smul_def,
      Algebra.smul_def, map_mul, hr, AlgEquiv.commutes])
    (fun _ _ hx hy => by simp only [map_add, hx, hy])⟩

private def restrictOver (f : ExtensionPoint ρ r) : fixed ρ →ₐ[K] F :=
  ((Algebra.botEquiv F Ω).restrictScalars K).toAlgHom.comp
    (((f.val.restrictScalars K).comp (fixed ρ).val).codRestrict
      ((⊥ : Subalgebra F Ω).restrictScalars K) fun v =>
      (IsGalois.mem_range_algebraMap_iff_fixed (f.val v)).mpr fun g =>
        (f.property g v).symm.trans (congrArg f.val (v.property (r g))))

omit [FiniteDimensional K E] [IsGalois K E] in
private theorem restrictOver_value (f : ExtensionPoint ρ r) (v : fixed ρ) :
    algebraMap F Ω (restrictOver ρ r f v) = f.val v := by
  let t : (⊥ : Subalgebra F Ω) := ⟨f.val v,
    (IsGalois.mem_range_algebraMap_iff_fixed (f.val v)).mpr fun g =>
      (f.property g v).symm.trans (congrArg f.val (v.property (r g)))⟩
  exact congrArg Subtype.val ((Algebra.botEquiv F Ω).symm_apply_apply t)

/-- Rational points of one fixed model over each constant extension. -/
def pointsOverEquiv : (fixed ρ →ₐ[K] F) ≃ ExtensionPoint ρ r where
  toFun := extendPointOver ρ r hr
  invFun := restrictOver ρ r
  left_inv f := by
    ext v
    apply (algebraMap F Ω).injective
    exact (restrictOver_value ρ r _ v).trans (extendOver_fixed ρ f v)
  right_inv f := by
    apply Subtype.ext
    ext x
    apply gen_induction ρ _ (fun _ _ hx hy => by simp only [map_add, hx, hy]) x
    intro t v
    change extendOver ρ (restrictOver ρ r f) (t • (v : A)) = f.val (t • (v : A))
    rw [map_smul, map_smul, extendOver_fixed, restrictOver_value]

/-- The restriction to the normal field of constants exists for every
embedding of both fields into the chosen common overfield. -/
def normalPointsOverEquiv :
    (fixed ρ →ₐ[K] F) ≃
      ExtensionPoint ρ (fun g : Ω ≃ₐ[F] Ω => (g.restrictScalars K).restrictNormal E) :=
  pointsOverEquiv ρ _ (fun g t => ((g.restrictScalars K).restrictNormal_commutes E t).symm)

end HereditaryAtomicity.PrimeCounterexample.MixedAffineDescent

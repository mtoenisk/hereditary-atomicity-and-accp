import HereditaryAtomicity.PrimeCounterexample.HayesLangCount

/-! # Rational points of the Lang equations -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial
open scoped Classical

private theorem hayesClass_eq_of_poly_eq {E : Type*} [Field E] {l r : ℕ} {f g : E[X]}
    {hf : f.Monic} {hg : g.Monic} {hfc : f.coeff 0 ≠ 0} {hgc : g.coeff 0 ≠ 0} (h : f = g) :
    hayesClass l r f hf hfc = hayesClass l r g hg hgc := by subst g; rfl

/-- Successive changes of coefficient field compose on Hayes classes. -/
theorem hayesClassMap_comp_apply {k F Ω : Type*} [Field k] [Field F] [Field Ω]
    (φ : k →+* F) (ψ : F →+* Ω) (l r : ℕ) (a : HayesClassGroup k l r) :
    hayesClassMap ψ l r (hayesClassMap φ l r a) = hayesClassMap (ψ.comp φ) l r a := by
  obtain ⟨f, hm, _, hc, hf⟩ := exists_monic_of_hayesClass (le_refl (l + (r+1))) a
  rw [← hf]
  simp only [hayesClassMap_class]
  exact hayesClass_eq_of_poly_eq (Polynomial.map_map φ ψ f)

/-- Extending along the identity leaves every Hayes class fixed. -/
theorem hayesClassMap_id_apply {F : Type*} [Field F] (l r : ℕ) (a : HayesClassGroup F l r) :
    hayesClassMap (RingHom.id F) l r a = a := by
  obtain ⟨f, hm, _, hc, hf⟩ := exists_monic_of_hayesClass (le_refl (l + (r+1))) a
  rw [← hf, hayesClassMap_class]
  exact hayesClass_eq_of_poly_eq (Polynomial.map_id (p := f))

/-- Iteration of coefficient change agrees with the corresponding iterate on the field. -/
theorem iterate_hayesClassMap_apply {F : Type*} [Field F] (φ : F →+* F) (l r n : ℕ)
    (a : HayesClassGroup F l r) :
    (hayesClassMap φ l r)^[n] a = hayesClassMap (φ ^ n) l r a := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, pow_zero, RingHom.one_def, hayesClassMap_id_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hayesClassMap_comp_apply]
    exact congrArg (fun θ : F →+* F => hayesClassMap θ l r a) (pow_succ' φ n).symm

/-- The solutions of the Lang equation over the degree-`N` field are the geometric
solutions fixed by the `N`th coefficient Frobenius in any common overfield. -/
noncomputable def hayesRationalLangFibreEquiv (k F Ω : Type*) [Field k] [Fintype k]
    [Field F] [Fintype F] [Field Ω] [Algebra k F] [Algebra k Ω] [Algebra F Ω]
    [IsScalarTower k F Ω] {N : ℕ} (hcard : Fintype.card F = Fintype.card k ^ N)
    (l r : ℕ) (t : Fˣ) :
    {a : HayesClassGroup F l r // langHom (hayesClassMap
      (FiniteField.frobeniusAlgHom k F).toRingHom l r) a = hayesLinearPointClass l r t} ≃
    {a : HayesClassGroup Ω l r // (hayesClassMap (FiniteField.frobeniusAlgHom k Ω).toRingHom l r)^[N] a = a ∧
      langHom (hayesClassMap (FiniteField.frobeniusAlgHom k Ω).toRingHom l r) a =
        hayesLinearPointClass l r (Units.map (algebraMap F Ω).toMonoidHom t)} := by
  classical
  let γ := algebraMap F Ω
  let f := (FiniteField.frobeniusAlgHom k F).toRingHom
  let g := (FiniteField.frobeniusAlgHom k Ω).toRingHom
  let ι := hayesClassMap γ l r
  let τ := hayesClassMap f l r
  let σ := hayesClassMap g l r
  let u := Units.map γ.toMonoidHom t
  let D := {a : HayesClassGroup Ω l r // σ^[N] a = a ∧ langHom σ a = hayesLinearPointClass l r u}
  let R := {a : HayesClassGroup F l r // langHom τ a = hayesLinearPointClass l r t}
  have hpow : g ^ N = (FiniteField.frobeniusAlgHom F Ω).toRingHom := by
    ext z
    change (fun y : Ω => y ^ Fintype.card k)^[N] z = z ^ Fintype.card F
    rw [pow_iterate, hcard]
  have hfix (a : HayesClassGroup Ω l r) : σ^[N] a = a ↔ a ∈ Set.range ι := by
    change (hayesClassMap g l r)^[N] a = a ↔ a ∈ Set.range ι
    rw [iterate_hayesClassMap_apply, hpow]
    exact (Set.ext_iff.mp (range_hayesClassMap_eq_fixed γ
      (FiniteField.frobeniusAlgHom F Ω).toRingHom (pow_card_eq_self_iff_mem_range F) l r) a).symm
  have hsq : γ.comp f = g.comp γ := RingHom.ext fun z => map_pow γ z _
  have hcomm (a : HayesClassGroup F l r) : ι (τ a) = σ (ι a) := by
    change hayesClassMap γ l r (hayesClassMap f l r a) = hayesClassMap g l r (hayesClassMap γ l r a)
    rw [hayesClassMap_comp_apply, hayesClassMap_comp_apply, hsq]
  have hlang (a : HayesClassGroup F l r) : ι (langHom τ a) = langHom σ (ι a) := by
    rw [langHom_apply, _root_.map_div, hcomm, langHom_apply]
  have hlin : ι (hayesLinearPointClass l r t) = hayesLinearPointClass l r u :=
    hayesClassMap_linearPoint γ l r t
  have hinj : Function.Injective ι := hayesClassMap_injective γ l r
  let lift (a : R) : D := ⟨ι a.val, (hfix _).mpr ⟨a.val, rfl⟩,
    (hlang a.val).symm.trans ((congrArg ι a.property).trans hlin)⟩
  apply Equiv.ofBijective lift
  constructor
  · intro a b he
    exact Subtype.ext (hinj (congrArg (fun z : D => z.val) he))
  · intro b
    obtain ⟨a, ha⟩ := (hfix b.val).mp b.property.1
    have he : langHom τ a = hayesLinearPointClass l r t := hinj (by rw [hlang, ha, b.property.2, hlin])
    exact ⟨⟨a, he⟩, Subtype.ext ha⟩

/-- The geometric fixed-point count is the number of solutions of the concrete
Lang equation with both the point and its lift defined over the finite extension. -/
theorem hayesLangPointCount_eq_rational_points (k F : Type*) [Field k] [Fintype k]
    [Field F] [Fintype F] [Algebra k F] {N : ℕ} (hcard : Fintype.card F = Fintype.card k ^ N)
    (l r : ℕ) : hayesLangPointCount k F N l r =
      Nat.card ((t : Fˣ) × {a : HayesClassGroup F l r //
        langHom (hayesClassMap (FiniteField.frobeniusAlgHom k F).toRingHom l r) a =
          hayesLinearPointClass l r t}) := by
  exact Nat.card_congr (Equiv.sigmaCongrRight fun t =>
    (hayesRationalLangFibreEquiv k F (AlgebraicClosure F) hcard l r t).symm)

end HereditaryAtomicity.PrimeCounterexample

import HereditaryAtomicity.AffinePerfection.BertiniParameter
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.FiniteStability

/-! Spreading absence of algebraic witnesses from the geometric generic fibre to
a nonempty principal open. Applied to finitely many factorization charts, this
is the generic-to-open step for absolutely irreducible hypersurfaces. -/

namespace HereditaryAtomicity.AffinePerfection

open scoped TensorProduct

variable {A F Ω : Type*} [CommRing A] [Field F] [Algebra A F]
  [frac : IsFractionRing A F] [Field Ω] [closed : IsAlgClosed Ω] [Algebra F Ω] [Algebra A Ω]
  [tower : IsScalarTower A F Ω]

include frac closed tower in
/-- A finite-type witness algebra with empty geometric generic fibre is already
empty above a nonempty principal open. The displayed element annihilates the whole
witness algebra after it is inverted. -/
theorem exists_nonzero_scalar_of_no_geometric_generic_point
    (B : Type*) [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (h : IsEmpty (B →ₐ[A] Ω)) : ∃ a : A, a ≠ 0 ∧ algebraMap A B a = 0 := by
  by_contra! hn
  have hi : Function.Injective (algebraMap A B) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h0
    exact hn a h0 ha
  have : Module.Flat A F := IsLocalization.flat F (nonZeroDivisors A)
  have : Nontrivial (F ⊗[A] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left A F B hi
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (F ⊗[A] B)
  let := Ideal.Quotient.field m
  have : Module.Finite F ((F ⊗[A] B) ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing F _
  let φ : (F ⊗[A] B) →ₐ[F] Ω := IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ F m)
  exact h.false ((φ.restrictScalars A).comp Algebra.TensorProduct.includeRight)

include frac closed tower in
/-- If equations in finitely many witness variables have no solution over the
geometric generic point, their ideal contains a nonzero parameter scalar. Such
a scalar gives a uniform certificate of insolubility under faithful specialization
on its principal open, including after extending any residue field. -/
theorem exists_nonzero_constant_mem_span_of_no_generic_solution
    {σ : Type*} [Finite σ] (P : Set (MvPolynomial σ A))
    (h : ∀ x : σ → Ω, ∃ f ∈ P, MvPolynomial.aeval x f ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ MvPolynomial.C a ∈ Ideal.span P := by
  let I := Ideal.span P
  let B := MvPolynomial σ A ⧸ I
  have hbad : IsEmpty (B →ₐ[A] Ω) := by
    constructor
    intro φ
    let ψ : MvPolynomial σ A →ₐ[A] Ω := φ.comp (Ideal.Quotient.mkₐ A I)
    let x (i : σ) := ψ (MvPolynomial.X i)
    have he : MvPolynomial.aeval x = ψ := by ext i; simp [x]
    obtain ⟨f, hf, hne⟩ := h x
    apply hne
    rw [he]
    have hz : Ideal.Quotient.mk I f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hf)
    change φ (Ideal.Quotient.mk I f) = 0
    rw [hz, map_zero]
  obtain ⟨a, ha, hz⟩ := exists_nonzero_scalar_of_no_geometric_generic_point
    (F := F) B hbad
  exact ⟨a, ha, Ideal.Quotient.eq_zero_iff_mem.mp hz⟩

include frac closed tower in
/-- One principal open excludes every geometric solution of the witness equations,
over every field of specialization. -/
theorem exists_principalOpen_of_no_generic_solution
    {σ : Type*} [Finite σ] (P : Set (MvPolynomial σ A))
    (h : ∀ x : σ → Ω, ∃ f ∈ P, MvPolynomial.aeval x f ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ {E : Type*} [Field E] (φ : A →+* E), φ a ≠ 0 →
      ∀ x : σ → E, ∃ f ∈ P, MvPolynomial.eval₂Hom φ x f ≠ 0 := by
  obtain ⟨a, ha, happ⟩ := exists_nonzero_constant_mem_span_of_no_generic_solution (F := F) P h
  refine ⟨a, ha, fun {E} _ φ hφ x ↦ ?_⟩
  by_contra! hbad
  have hle : Ideal.span P ≤ RingHom.ker (MvPolynomial.eval₂Hom φ x) :=
    Ideal.span_le.mpr fun f hf ↦ hbad f hf
  have hz := hle happ
  exact hφ (by simpa [RingHom.mem_ker] using hz)

end HereditaryAtomicity.AffinePerfection

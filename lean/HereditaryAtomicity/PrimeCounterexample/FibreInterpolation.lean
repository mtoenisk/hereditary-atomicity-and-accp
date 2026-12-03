import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.Basic

/-!
# Simultaneous Frobenius interpolation at closed points

At finitely many distinct closed points of an affine algebra over a finite
field, a single vector space of representatives realizes every prescribed
list of residue coefficients by pth powers. The space can be fixed before
the polynomials at the points are chosen.
-/

namespace HereditaryAtomicity.PrimeCounterexample

variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
variable [Finite k] [Finite ι] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- A linear section of reduction at the chosen closed points gives a
finite-dimensional space on which evaluation of pth powers is bijective.
The closed points may have different residue degrees over the constants. -/
theorem exists_frobenius_interpolation_space
    (M : ι → Ideal A) (hM : ∀ i, (M i).IsMaximal) (hd : Function.Injective M) :
    ∃ V : Submodule k A, FiniteDimensional k V ∧
      Function.Bijective (fun a : V => fun i => Ideal.Quotient.mk (M i) ((a : A) ^ p)) := by
  classical
  let (i : ι) : (M i).IsMaximal := hM i
  let (i : ι) : FiniteDimensional k (A ⧸ M i) := by
    let := Ideal.Quotient.field (M i)
    exact finite_of_finite_type_of_isJacobsonRing k (A ⧸ M i)
  let (i : ι) : Finite (A ⧸ M i) := Module.finite_of_finite k
  let (i : ι) : CharP (A ⧸ M i) p :=
    charP_of_injective_algebraMap (algebraMap k (A ⧸ M i)).injective p
  let q : A →ₗ[k] (∀ i, A ⧸ M i) :=
    LinearMap.pi fun i => (Ideal.Quotient.mkₐ k (M i)).toLinearMap
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨x, hx⟩ := Ideal.pi_quotient_surjective (I := M)
      (fun i j hij => Ideal.isCoprime_of_isMaximal (hd.ne hij)) a
    exact ⟨x, funext hx⟩
  obtain ⟨lift, hlift⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hinv : Function.RightInverse lift q := LinearMap.ext_iff.mp hlift
  refine ⟨LinearMap.range lift, inferInstance, ?_⟩
  have hred : Function.Bijective (fun a : LinearMap.range lift => q (a : A)) := by
    constructor
    · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ hab
      apply Subtype.ext
      exact congrArg lift ((hinv a).symm.trans (hab.trans (hinv b)))
    · exact fun a => ⟨⟨lift a, a, rfl⟩, hinv a⟩
  have hpow : Function.Bijective (fun x : (∀ i, A ⧸ M i) => fun i => x i ^ p) := by
    constructor
    · intro x y hxy
      exact funext fun i => (injective_frobenius (A ⧸ M i) p) (congrFun hxy i)
    · intro x
      choose y hy using fun i => surjective_frobenius (A ⧸ M i) p (x i)
      exact ⟨y, funext hy⟩
  simp only [map_pow]
  exact hpow.comp hred

/-- For a size function on the ambient ring, one bound on all the pth-power
coefficients works for every prescription, independently of its polynomial
degree or number of coefficient slots. -/
theorem exists_bounded_frobenius_interpolation_space
    {Γ : Type*} [LinearOrder Γ] (pole : A → Γ)
    (M : ι → Ideal A) (hM : ∀ i, (M i).IsMaximal) (hd : Function.Injective M) :
    ∃ (V : Submodule k A) (Θ : Γ), FiniteDimensional k V ∧
      (∀ a : V, pole ((a : A) ^ p) ≤ Θ) ∧
      Function.Bijective (fun a : V => fun i => Ideal.Quotient.mk (M i) ((a : A) ^ p)) := by
  obtain ⟨V, hV, heval⟩ := exists_frobenius_interpolation_space (k := k) (p := p) M hM hd
  let : FiniteDimensional k V := hV
  let : Finite V := Module.finite_of_finite k
  let : Nonempty Γ := ⟨pole 0⟩
  obtain ⟨Θ, hΘ⟩ := (Set.finite_range (fun a : V => pole ((a : A) ^ p))).bddAbove
  exact ⟨V, Θ, hV, fun a => hΘ ⟨a, rfl⟩, heval⟩

end HereditaryAtomicity.PrimeCounterexample

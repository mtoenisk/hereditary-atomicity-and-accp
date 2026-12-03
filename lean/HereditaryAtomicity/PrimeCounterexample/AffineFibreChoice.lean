import HereditaryAtomicity.PrimeCounterexample.TwistedFibreChoice
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Jacobson.Ring

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Separating geometric points of a prime-field affine algebra

A point factors through the embedding of its kernel quotient. This converts
the residue-field choice into a simultaneous selection on protected closed
points, with the degree sum computed over the prime field.
-/

namespace HereditaryAtomicity.PrimeCounterexample

section PointQuotients

open Polynomial

variable {A Ω : Type*} [CommRing A] [Field Ω]

/-- The embedding of the residue quotient induced by a geometric point with
the specified kernel. At a closed point of an affine ring over a finite
field, this quotient is its finite residue field. -/
def pointResidueHom {I : Ideal A} (φ : A →+* Ω) (hφ : RingHom.ker φ = I) :
    A ⧸ I →+* Ω :=
  Ideal.Quotient.lift I φ fun _ hx => RingHom.mem_ker.mp (hφ ▸ hx)

@[simp] theorem pointResidueHom_mk {I : Ideal A} (φ : A →+* Ω) (hφ : RingHom.ker φ = I)
    (x : A) : pointResidueHom φ hφ (Ideal.Quotient.mk I x) = φ x := rfl

theorem pointResidueHom_injective {I : Ideal A} (φ : A →+* Ω) (hφ : RingHom.ker φ = I) :
    Function.Injective (pointResidueHom φ hφ) :=
  RingHom.lift_injective_of_ker_le_ideal I _ hφ.le

theorem pointResidueHom_ne {I : Ideal A} {φ ψ : A →+* Ω}
    (hφ : RingHom.ker φ = I) (hψ : RingHom.ker ψ = I) (hne : φ ≠ ψ) :
    pointResidueHom φ hφ ≠ pointResidueHom ψ hψ := by
  intro heq
  exact hne (RingHom.ext fun a => RingHom.congr_fun heq (Ideal.Quotient.mk I a))

/-- Reducing coefficients at a closed point, then applying its residue
embedding, agrees with directly evaluating the coefficients at the geometric
point. -/
theorem map_pointResidueHom_map_quotient {I : Ideal A} (φ : A →+* Ω)
    (hφ : RingHom.ker φ = I) (g : A[X]) :
    (g.map (Ideal.Quotient.mk I)).map (pointResidueHom φ hφ) = g.map φ := by
  rw [map_map]
  rfl

/-- The two comparisons of the fibre-choice theorem (distinct residue
embeddings of one label, or distinct labels) give separation at arbitrary
distinct geometric points with protected kernels. The roots in this statement
are field elements; the twist set consists of units. -/
theorem root_ratio_avoids_twists_at_points {ι : Type*} (I : ι → Ideal A)
    (f : ∀ i, (A ⧸ I i)[X]) (twists : Finset Ωˣ)
    (hnz : ∀ i (φ : A ⧸ I i →+* Ω) (a : Ω), ((f i).map φ).IsRoot a → a ≠ 0)
    (hsame : ∀ i (φ ψ : A ⧸ I i →+* Ω), φ ≠ ψ → ∀ x y : Ωˣ,
      ((f i).map φ).IsRoot (x : Ω) → ((f i).map ψ).IsRoot (y : Ω) → y / x ∉ twists)
    (hdistinct : ∀ i j, i ≠ j → ∀ (φ : A ⧸ I i →+* Ω) (ψ : A ⧸ I j →+* Ω) (x y : Ωˣ),
      ((f i).map φ).IsRoot (x : Ω) → ((f j).map ψ).IsRoot (y : Ω) → y / x ∉ twists)
    {i j : ι} {φ ψ : A →+* Ω} (hφ : RingHom.ker φ = I i) (hψ : RingHom.ker ψ = I j)
    (hne : φ ≠ ψ) {a b : Ω} (ha : ((f i).map (pointResidueHom φ hφ)).IsRoot a)
    (hb : ((f j).map (pointResidueHom ψ hψ)).IsRoot b) :
    a ≠ 0 ∧ b ≠ 0 ∧ b / a ∉ Units.val '' (twists : Set Ωˣ) := by
  have ha' := hnz i (pointResidueHom φ hφ) a ha
  have hb' := hnz j (pointResidueHom ψ hψ) b hb
  let x := Units.mk0 a ha'
  let y := Units.mk0 b hb'
  have hratio : y / x ∉ twists := by
    by_cases hij : i = j
    · subst j
      exact hsame i _ _ (pointResidueHom_ne hφ hψ hne) x y ha hb
    · exact hdistinct i j hij _ _ x y ha hb
  refine ⟨ha', hb', ?_⟩
  rintro ⟨w, hw, hwval⟩
  have heq : w = y / x := Units.ext (by simpa [x, y] using hwval)
  exact hratio (heq ▸ hw)

end PointQuotients


open Polynomial

/-- Hsu's arithmetic estimate, specialized to the finite residue field of a
closed point of a finite-type prime-field algebra. -/
def ClosedPointHsuEstimate (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A] (I : Ideal A) (hI : I.IsMaximal) :
    Prop :=
  let _ : I.IsMaximal := hI
  let _ : Field (A ⧸ I) := Ideal.Quotient.field I
  let _ : Module.Finite (ZMod p) (A ⧸ I) :=
    finite_of_finite_type_of_isJacobsonRing (ZMod p) (A ⧸ I)
  let _ : Finite (A ⧸ I) := Module.finite_of_finite (ZMod p)
  let _ : Fintype (A ⧸ I) := Fintype.ofFinite _
  HsuCoefficientEstimate (A ⧸ I)

/-- Simultaneous irreducible fibre polynomials on finitely many protected
closed points of an affine scheme over the prime field. The only counting
input is Hsu's estimate on the residue fields of those points. The degree sum
in the growth hypothesis is the actual sum of the residue degrees. -/
theorem exists_affine_fibres_separating_points
    (p : ℕ) [Fact p.Prime] {A ι : Type*} [CommRing A] [Algebra (ZMod p) A]
    [Algebra.FiniteType (ZMod p) A] [Fintype ι] (I : ι ↪ Ideal A)
    (hI : ∀ i, (I i).IsMaximal) (hsu : ∀ i, ClosedPointHsuEstimate p (I i) (hI i))
    {M m : ℕ} (N l h : ι → ℕ) (hnear : ∀ i, M - m ≤ N i) (hNM : ∀ i, N i ≤ M)
    (hM : 32 * (m + 1) ≤ M) (hh : ∀ i, 0 < h i) (hcoeff : ∀ i, 16 * (l i + h i) ≤ M)
    (top : ∀ i, Fin (l i) → A ⧸ I i) (bottom : ∀ i, Fin (h i) → A ⧸ I i)
    (hunit : ∀ i, bottom i ⟨0, hh i⟩ ≠ 0)
    (twists : Finset (AlgebraicClosure (ZMod p))ˣ) (htwist : ∀ x ∈ twists, x ^ p ∈ twists)
    (hinv : ∀ x ∈ twists, x⁻¹ ∈ twists)
    (hgrowth : (4 : ℝ) * (M : ℝ) ^ 2 * twists.card *
      (↑(∑ i, Module.finrank (ZMod p) (A ⧸ I i)) : ℝ) < (2 : ℝ) ^ (13 * (M : ℝ) / 32)) :
    ∃ f : (i : ι) → (A ⧸ I i)[X],
      (∀ i, (f i).Monic ∧ (f i).natDegree = N i ∧ Irreducible (f i) ∧
        (∀ j : Fin (l i), (f i).coeff (N i - (j.val + 1)) = top i j) ∧
        ∀ j : Fin (h i), (f i).coeff j = bottom i j) ∧
      (∀ i (φ : A →+* AlgebraicClosure (ZMod p)) (hφ : RingHom.ker φ = I i) y,
        ((f i).map (pointResidueHom φ hφ)).IsRoot y → y ≠ 0) ∧
      ∀ i j (φ ψ : A →+* AlgebraicClosure (ZMod p))
        (hφ : RingHom.ker φ = I i) (hψ : RingHom.ker ψ = I j), φ ≠ ψ →
        ∀ a b : AlgebraicClosure (ZMod p),
          ((f i).map (pointResidueHom φ hφ)).IsRoot a →
          ((f j).map (pointResidueHom ψ hψ)).IsRoot b →
          b / a ∉ Units.val '' (twists : Set (AlgebraicClosure (ZMod p))ˣ) := by
  classical
  let (i : ι) : (I i).IsMaximal := hI i
  let (i : ι) : Field (A ⧸ I i) := Ideal.Quotient.field (I i)
  let (i : ι) : Module.Finite (ZMod p) (A ⧸ I i) :=
    finite_of_finite_type_of_isJacobsonRing (ZMod p) _
  let (i : ι) : Finite (A ⧸ I i) := Module.finite_of_finite (ZMod p)
  let (i : ι) : Fintype (A ⧸ I i) := Fintype.ofFinite _
  let (i : ι) : CharP (A ⧸ I i) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (A ⧸ I i)).injective p
  let embedding (i : ι) : (A ⧸ I i) →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  let (i : ι) : Algebra (A ⧸ I i) (AlgebraicClosure (ZMod p)) := (embedding i).toRingHom.toAlgebra
  let d (i : ι) := Module.finrank (ZMod p) (A ⧸ I i)
  have hd (i : ι) : 0 < d i := Module.finrank_pos
  have hk (i : ι) : Fintype.card (A ⧸ I i) = p ^ d i := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  obtain ⟨f, hclass, hnonzero, hsame, hdist⟩ :=
    exists_family_separating_embeddings (fun i => A ⧸ I i) hsu d N l h hd hk hnear hNM hM
      hh hcoeff top bottom hunit twists htwist hinv hgrowth
  refine ⟨f, fun i => mem_prescribedIrreducibles.mp (hclass i),
    fun i φ hφ => hnonzero i (pointResidueHom φ hφ), ?_⟩
  intro i j φ ψ hφ hψ hne a b ha hb
  exact (root_ratio_avoids_twists_at_points I f twists hnonzero hsame hdist hφ hψ hne ha hb).2.2

end HereditaryAtomicity.PrimeCounterexample

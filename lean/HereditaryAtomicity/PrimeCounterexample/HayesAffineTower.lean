import HereditaryAtomicity.PrimeCounterexample.ArtinSchreierStep
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The affine Artin–Schreier tower over the punctured line

Each stage retains the last coordinate, which occurs on the right-hand side
of the next additive equation. Both chains start at one. Their scales are
opposite powers of the Laurent parameter.
-/

namespace HereditaryAtomicity.PrimeCounterexample

universe u

/-- An algebra in the coordinate tower together with its most recent coordinate. -/
structure ArtinSchreierStage (A : Type u) [CommRing A] where
  ring : CommAlgCat.{u} A
  last : ring

namespace ArtinSchreierStage

variable {A : Type u} [CommRing A]

/-- Start a new coordinate chain over the given stage. -/
def restart (s : ArtinSchreierStage A) : ArtinSchreierStage A := ⟨s.ring, 1⟩

/-- Adjoin the next root in a chain with fixed Laurent coefficient `c`. -/
noncomputable def next (s : ArtinSchreierStage A) (q : ℕ) (c : A) : ArtinSchreierStage A :=
  let f := artinSchreierPolynomial q (algebraMap A s.ring c * s.last)
  ⟨CommAlgCat.of A (AdjoinRoot f), AdjoinRoot.root f⟩

/-- A chain of arbitrary finite length. -/
noncomputable def chain (s : ArtinSchreierStage A) (q : ℕ) (c : A) (n : ℕ) :
    ArtinSchreierStage A := (fun t => next t q c)^[n] s

/-- The starting stage over an unextended coefficient algebra. -/
def initial (A : Type u) [CommRing A] : ArtinSchreierStage A := ⟨CommAlgCat.of A A, 1⟩

private theorem next_properties (s : ArtinSchreierStage A) {p e : ℕ} [Fact p.Prime]
    [CharP s.ring p] (he : 0 < e) (c : A) [Module.Finite A s.ring] [Module.Free A s.ring]
    [Algebra.Etale A s.ring] [Nontrivial A] :
    let T := (s.next (p^e) c).ring
    CharP T p ∧ Module.Finite A T ∧ Module.Free A T ∧ Algebra.Etale A T ∧
      Module.finrank A T = Module.finrank A s.ring * p^e := by
  let a := algebraMap A s.ring c * s.last
  let f := artinSchreierPolynomial (p^e) a
  let T := AdjoinRoot f
  have : Nontrivial s.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  obtain ⟨hfin, hfree, hdim, het⟩ := artinSchreierStep_finite_free_etale (p := p) he a
  have hmon := artinSchreierPolynomial_isMonicOfDegree (p := p) he a
  have hpos : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by
    rw [show f.natDegree = p^e from hmon.natDegree_eq]
    exact pow_pos (Fact.out : p.Prime).pos _)
  have hchar : CharP T p := charP_of_injective_algebraMap
    (AdjoinRoot.of.injective_of_monic_of_degree_pos hmon.monic hpos) p
  change CharP (AdjoinRoot f) p ∧ Module.Finite A (AdjoinRoot f) ∧ Module.Free A (AdjoinRoot f) ∧
    Algebra.Etale A (AdjoinRoot f) ∧ Module.finrank A (AdjoinRoot f) = Module.finrank A s.ring * p^e
  refine ⟨hchar, Module.Finite.trans s.ring (AdjoinRoot f), ?_, Algebra.Etale.comp A s.ring (AdjoinRoot f), ?_⟩
  · exact Module.Free.of_basis
      ((Module.Free.chooseBasis A s.ring).smulTower (Module.Free.chooseBasis s.ring (AdjoinRoot f)))
  · exact (Module.finrank_mul_finrank A s.ring (AdjoinRoot f)).symm.trans
      (congrArg (Module.finrank A s.ring * ·) hdim)

theorem chain_properties (s : ArtinSchreierStage A) {p e : ℕ} [Fact p.Prime]
    [CharP s.ring p] (he : 0 < e) (c : A) [Module.Finite A s.ring] [Module.Free A s.ring]
    [Algebra.Etale A s.ring] [Nontrivial A] (n : ℕ) :
    let T := (s.chain (p^e) c n).ring
    CharP T p ∧ Module.Finite A T ∧ Module.Free A T ∧ Algebra.Etale A T ∧
      Module.finrank A T = Module.finrank A s.ring * (p^e)^n := by
  induction n with
  | zero =>
    exact ⟨inferInstanceAs (CharP s.ring p), inferInstanceAs (Module.Finite A s.ring),
      inferInstanceAs (Module.Free A s.ring), inferInstanceAs (Algebra.Etale A s.ring), by rw [pow_zero, mul_one]; rfl⟩
  | succ n ih =>
    let t := s.chain (p^e) c n
    obtain ⟨hcp, hfin, hfree, het, hdim⟩ := ih
    have hnext : s.chain (p^e) c (n+1) = t.next (p^e) c :=
      Function.iterate_succ_apply' _ _ _
    rw [hnext]
    have hstep := next_properties t he c
    obtain ⟨hcp', hfin', hfree', het', hd⟩ := hstep
    exact ⟨hcp', hfin', hfree', het', hd.trans (by rw [hdim, pow_succ, mul_assoc])⟩

end ArtinSchreierStage

/-- The full ordinary affine Lang tower with the zero and infinity chains. -/
noncomputable def hayesAffineStage (k : Type u) [Field k] (q l r : ℕ) :
    ArtinSchreierStage (LaurentPolynomial k) :=
  let base := ArtinSchreierStage.initial (LaurentPolynomial k)
  let top := base.chain q (LaurentPolynomial.T ((q-1 : ℕ) : ℤ)) l
  top.restart.chain q (LaurentPolynomial.T (-((q-1 : ℕ) : ℤ))) r

/-- The coordinate algebra of the affine tower over the punctured line. -/
abbrev HayesAffineCoordinateRing (k : Type u) [Field k] (q l r : ℕ) :=
  (hayesAffineStage k q l r).ring.carrier

/-- The two chains give a finite free étale algebra of rank `q^(l+r)` over
the Laurent polynomial ring. -/
theorem hayesAffineCoordinateRing_finite_free_etale (k : Type u) [Field k]
    {p e : ℕ} [Fact p.Prime] [CharP k p] (he : 0 < e) (l r : ℕ) :
    let B := LaurentPolynomial k
    let S := HayesAffineCoordinateRing k (p^e) l r
    Module.Finite B S ∧ Module.Free B S ∧ Algebra.Etale B S ∧ Module.finrank B S = (p^e)^(l+r) := by
  let B := LaurentPolynomial k
  let base := ArtinSchreierStage.initial B
  let c : B := LaurentPolynomial.T ((((p^e)-1 : ℕ) : ℤ))
  let b : B := LaurentPolynomial.T (-((((p^e)-1 : ℕ) : ℤ)))
  let : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  let : CharP base.ring p := inferInstanceAs (CharP B p)
  let : Module.Finite B base.ring := inferInstanceAs (Module.Finite B B)
  let : Module.Free B base.ring := inferInstanceAs (Module.Free B B)
  let : Algebra.Etale B base.ring := inferInstanceAs (Algebra.Etale B B)
  let top := base.chain (p^e) c l
  obtain ⟨htc, htf, htfr, hte, htd⟩ := base.chain_properties he c l
  let : CharP top.restart.ring p := htc
  let : Module.Finite B top.restart.ring := htf
  let : Module.Free B top.restart.ring := htfr
  let : Algebra.Etale B top.restart.ring := hte
  obtain ⟨_, hf, hfr, het, hd⟩ := top.restart.chain_properties he b r
  refine ⟨hf, hfr, het, hd.trans ?_⟩
  change Module.finrank B top.ring * (p^e)^r = (p^e)^(l+r)
  rw [show Module.finrank B top.ring = Module.finrank B B * (p^e)^l from htd,
    Module.finrank_self, one_mul, pow_add]

/-- The scalar action obtained by composing the two structure maps of the affine tower. -/
noncomputable abbrev hayesAffineBaseAlgebra (k : Type u) [Field k] (q l r : ℕ) :
    Algebra k (HayesAffineCoordinateRing k q l r) :=
  ((algebraMap (LaurentPolynomial k) (HayesAffineCoordinateRing k q l r)).comp
    (algebraMap k (LaurentPolynomial k))).toAlgebra

end HereditaryAtomicity.PrimeCounterexample

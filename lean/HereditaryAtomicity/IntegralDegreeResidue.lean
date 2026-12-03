import HereditaryAtomicity.IntegralDegree
import HereditaryAtomicity.FiniteFieldEquations
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Finite-residue gluing under bounded integral degree

Monic equations descend to actual residue fields. Over a finite source residue
field, a single irreducible polynomial of degree one above the bound is rootless
on every branch. Its lifted homogeneous form gives simultaneous source gluing.
-/

noncomputable section
namespace HereditaryAtomicity
open Polynomial

set_option backward.isDefEq.respectTransparency false in
/-- A surjective algebra map preserves the bound after extending the coefficient
ring through a compatible scalar tower. -/
theorem integralDegreeLE_of_surjective_baseChange
    {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R R'] [Algebra R' S'] [Algebra R S']
    [IsScalarTower R R' S'] (f : S →ₐ[R] S') (hf : Function.Surjective f)
    {d : ℕ} (hd : IntegralDegreeLE R S d) : IntegralDegreeLE R' S' d := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨p, hp, hdeg, hx⟩ := hd x
  refine ⟨p.map (algebraMap R R'), hp.map _, (natDegree_map_le).trans hdeg, ?_⟩
  have hc : (algebraMap R' S').comp (algebraMap R R') =
      f.toRingHom.comp (algebraMap R S) := by
    ext r
    exact (IsScalarTower.algebraMap_apply R R' S' r).symm.trans (f.commutes r).symm
  have he := Polynomial.map_aeval_eq_aeval_map (φ := algebraMap R R')
    (ψ := f.toRingHom) hc p x
  simpa [hx] using he.symm

/-- In particular the original degree bound descends to quotient rings over
quotients of the coefficient ring. -/
theorem integralDegreeLE_quotient
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (m : Ideal R) (Q : Ideal B) [Q.LiesOver m] {d : ℕ}
    (hd : IntegralDegreeLE R B d) : IntegralDegreeLE (R ⧸ m) (B ⧸ Q) d :=
  integralDegreeLE_of_surjective_baseChange
    (IsScalarTower.toAlgHom R B (B ⧸ Q)) Ideal.Quotient.mk_surjective hd

/-- A finite coefficient residue field and bounded integral degree give an actual
finite residue extension, with the same bound on its vector-space dimension. -/
theorem finite_residue_quotient_of_integralDegreeLE
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (m : Ideal R) [m.IsMaximal] [Finite (R ⧸ m)]
    (Q : Ideal B) [Q.IsMaximal] [Q.LiesOver m] {d : ℕ}
    (hd : IntegralDegreeLE R B d) :
    Module.Finite (R ⧸ m) (B ⧸ Q) ∧ Finite (B ⧸ Q) ∧
      Module.finrank (R ⧸ m) (B ⧸ Q) ≤ d := by
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let : Field (B ⧸ Q) := Ideal.Quotient.field Q
  exact finite_of_finiteField_bounded_monic_equations (R ⧸ m) (B ⧸ Q) d
    (integralDegreeLE_quotient m Q hd)

/-- An irreducible polynomial whose degree exceeds every monic equation degree
has no root in the extension. -/
theorem irreducible_aeval_ne_zero_of_integralDegreeLE
    {k E : Type*} [Field k] [Field E] [Algebra k E] {d : ℕ}
    (hd : IntegralDegreeLE k E d) (p : k[X]) (hp : p.Monic)
    (hirr : Irreducible p) (hdeg : d < p.natDegree) (x : E) : aeval x p ≠ 0 := by
  intro hx
  obtain ⟨q, hq, hqdeg, hqx⟩ := hd x
  have hmin := natDegree_le_natDegree (minpoly.min k x hq hqx)
  have heq := minpoly.Irreducible.eq_minpoly hirr hx
  have hpd : p.natDegree = (minpoly k x).natDegree := by
    rw [heq, hp.leadingCoeff, C_1, one_mul]
  exact (not_lt_of_ge (hpd ▸ hmin.trans hqdeg)) hdeg

/-- A single explicitly existing monic irreducible polynomial works in every
extension satisfying the displayed monic-equation bound. -/
theorem exists_uniform_rootless_finiteField_polynomial
    (k : Type*) [Field k] [Finite k] (d : ℕ) :
    ∃ p : k[X], p.Monic ∧ Irreducible p ∧ p.natDegree = d+1 ∧
      ∀ (E : Type*) [Field E] [Algebra k E], IntegralDegreeLE k E d →
        ∀ x : E, aeval x p ≠ 0 := by
  obtain ⟨p, hp, hirr, hdeg⟩ := finiteField_exists_monic_irreducible_natDegree k (d+1)
    (Nat.succ_pos d)
  refine ⟨p, hp, hirr, hdeg, fun E _ _ hE x => ?_⟩
  exact irreducible_aeval_ne_zero_of_integralDegreeLE hE p hp hirr
    (by omega) x

end HereditaryAtomicity

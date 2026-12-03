import HereditaryAtomicity.PrimeCounterexample.MixedRepresentativeCount
import HereditaryAtomicity.PrimeCounterexample.MixedOrbitDegreeProgression

/-! # One list of orbit products over every allowed constant field

Each polynomial in the irreducible-cubic count descends from the old constants.
After embedding in the common closure its factors are the same Frobenius
iterates for all allowed extensions. This permits fixing the representative
list before choosing the constant field to be counted.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

open Polynomial Module IntermediateField MixedSpecialization
open scoped Polynomial

variable {A Ω : Type*} [CommRing A] [Field Ω] (P : Labels A Ω)

section Base

variable (F : Type*) [Field F] [Finite F] [Algebra F Ω] [Algebra.IsAlgebraic F Ω]

local instance (u : A →+* Ω) : FiniteDimensional F (coords P F {u}) := finite_coords P F {u}
local instance (u : A →+* Ω) : Finite (coords P F {u}) := Module.finite_of_finite F

/-- The descended graph of one old point, with the specified constants. -/
def pointOrbitPolynomial (m n : ℕ) (u : A →+* Ω) : F[X][X] :=
  let v := point P F u
  orbitPolynomial F (taggedGraph (v P.e) (v P.w) (fun a : P.slots => v (P.tags a)) Subtype.val m n)

theorem image_pointOrbitPolynomial (m n : ℕ) (u : A →+* Ω) :
    (pointOrbitPolynomial P F m n u).map (mapRingHom (algebraMap F Ω)) =
    ∏ j ∈ Finset.range (finrank F (coords P F {u})),
      taggedGraph (u P.e ^ ((Nat.card F)^j)) (u P.w ^ ((Nat.card F)^j))
        (fun a : P.slots => u (P.tags a) ^ ((Nat.card F)^j)) Subtype.val m n := by
  classical
  let : Fintype F := Fintype.ofFinite _
  unfold pointOrbitPolynomial
  rw [image_orbitPolynomial_frobenius, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_taggedGraph]
  have ev (a : A) : ((algebraMap (coords P F {u}) Ω).comp
      ((FiniteField.frobeniusAlgEquivOfAlgebraic F (coords P F {u}) ^ j.val).toRingHom))
        (point P F u a) = u a ^ ((Nat.card F)^j.val) := by
    change (((FiniteField.frobeniusAlgEquivOfAlgebraic F (coords P F {u}) ^ j.val)
      (point P F u a) : coords P F {u}) : Ω) = _
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Nat.card_eq_fintype_card]
    exact map_pow (algebraMap (coords P F {u}) Ω) _ _
  simp only [Function.comp_def, ev]

end Base

variable {k : Type*} [Field k] [Finite k] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
variable (K : IntermediateField k Ω) [FiniteDimensional k K]

local instance : Finite K := Module.finite_of_finite k
local instance : Fintype K := Fintype.ofFinite _

/-- The orbit product for a full scheduled label is obtained by mapping its
old polynomial coefficientwise to the new constants. -/
theorem orbitAt_eq_map (m n : ℕ) (u : P.points)
    (h : finrank k K ≡ 1 [MOD finrank k (coords P k P.points)]) :
    orbitAt P K m n u = (pointOrbitPolynomial P k m n u.val).map (mapRingHom (algebraMap k K)) := by
  classical
  apply Polynomial.map_injective (f := mapRingHom (algebraMap K Ω))
    (Polynomial.map_injective (algebraMap K Ω) (algebraMap K Ω).injective)
  change (pointOrbitPolynomial P K m n u.val).map (mapRingHom (algebraMap K Ω)) = _
  rw [Polynomial.map_map, mapRingHom_comp, ← IsScalarTower.algebraMap_eq k K Ω,
    image_pointOrbitPolynomial, image_pointOrbitPolynomial,
    coords_finrank_eq P K {u.val} (Finset.singleton_subset_iff.mpr u.property) h]
  simp only [iterate_point_eq P K h]

/-- Representatives may be selected over the old field even though the cubic
is evaluated over a newly chosen extension. -/
theorem irreducibleCubics_fixed_representatives (m n : ℕ)
    (h : finrank k K ≡ 1 [MOD finrank k (coords P k P.points)]) :
    let O (u : P.points) := pointOrbitPolynomial P k m n u.val
    letI : Fintype K := Fintype.ofFinite _
    irreducibleCubics (fun j : representatives O => orbitAt P K m n j.val) =
      goodCubics P K m n := by
  classical
  dsimp only
  let O (u : P.points) := pointOrbitPolynomial P k m n u.val
  change irreducibleCubics (fun j : representatives O => orbitAt P K m n j.val) =
    irreducibleCubics (orbitAt P K m n)
  ext c
  simp only [mem_irreducibleCubics]
  constructor
  · rintro ⟨hl, hi⟩
    refine ⟨hl,fun i => ?_⟩
    obtain ⟨j,hj,hij⟩ := representatives_cover O i
    have heq : orbitAt P K m n j = orbitAt P K m n i := by
      rw [orbitAt_eq_map P K m n j h, orbitAt_eq_map P K m n i h]
      exact congrArg (Polynomial.map (mapRingHom (algebraMap k K))) hij
    exact heq ▸ hi ⟨j,hj⟩
  · rintro ⟨hl,hi⟩
    exact ⟨hl,fun j => hi j.val⟩

end HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

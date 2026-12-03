import HereditaryAtomicity.PrimeCounterexample.MixedJointOpenFrames
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedSheetTransport

/-! # Orbit products and the cyclic equations on their geometric factors

The conjugates indexed by Frobenius powers multiply to the descended orbit
polynomial. This gives the actual divisibility needed to compare a joint
discriminant open with the arithmetic chart. The cyclic sheet equations
curry to the factor-by-factor equations for its standard full-cycle twist.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

open Polynomial Module MixedOrbitRootFrobenius MixedOrbitRootLabels MixedSpecialization
open MixedTaggedSheetTransport
open scoped Polynomial
open Fin.NatCast
noncomputable section

variable {F I Ω : Type*} [Field F] [Fintype F] [Fintype I] [Field Ω] [Algebra F Ω]
  (H : I → Type*) [∀ i, Field (H i)] [∀ i, Finite (H i)] [∀ i, Algebra F (H i)]
  [∀ i, FiniteDimensional F (H i)] [∀ i, IsGalois F (H i)] [∀ i, Algebra (H i) Ω]
  [∀ i, IsScalarTower F (H i) Ω] (G : (i : I) → (H i)[X][X]) {r d : I → ℕ}
  (hs : ∀ i, finrank F (H i) = r i+1)

/-- A conjugate geometric factor of the specialization at a specified cubic. -/
abbrev conjugateAt (c : Parameters F) (s : Label r) : (H s.1)[X] :=
  ((G s.1).eval ((polynomial c).map (algebraMap F (H s.1)))).map
    (frobeniusLabelsOfRank F (H s.1) (hs s.1) s.2).toRingHom

omit [Fintype I] in
/-- A descended arithmetic orbit is precisely its full product of geometric
factors indexed by the successive Frobenius powers, with coefficients in Ω. -/
theorem orbit_eq_product_conjugateAt (c : Parameters F) (i : I) :
    (((orbitPolynomial F (G i)).eval (polynomial c)).map (algebraMap F Ω)) =
      ∏ j : Fin (r i+1), (conjugateAt H G hs c ⟨i,j⟩).map (algebraMap (H i) Ω) := by
  rw [IsScalarTower.algebraMap_eq F (H i) Ω, ← map_map, orbit_specialization_map (G i) _
    (orbitPolynomial_map (G i)), Polynomial.map_prod]
  exact (Equiv.prod_comp (frobeniusLabelsOfRank F (H i) (hs i)) _).symm

/-- Each arithmetic orbit polynomial divides the joint geometric product
as soon as its indicated polynomials are the corresponding conjugate factors. -/
theorem orbit_dvd_joint_conjugates (c : Parameters F) (A : Label r → Polynomial Ω)
    (hA : ∀ s, A s = (conjugateAt H G hs c s).map (algebraMap (H s.1) Ω)) (i : I) :
    (((orbitPolynomial F (G i)).eval (polynomial c)).map (algebraMap F Ω)) ∣ ∏ s, A s := by
  rw [orbit_eq_product_conjugateAt H G hs, Fintype.prod_sigma]
  have he := Finset.prod_congr rfl (fun j (_ : j ∈ Finset.univ) => (hA ⟨i,j⟩).symm)
  rw [he]
  exact Finset.dvd_prod_of_mem (fun k : I => ∏ j : Fin (r k+1), A ⟨k,j⟩)
    (Finset.mem_univ i)

/-- The chart's single list of all conjugate factors, with the literal
Frobenius equations for its canonical cyclic edges. -/
abbrev actualCyclicFrames (d : I → ℕ) (c : Parameters F) :=
  {u : (s : Label r) → Fin (d s.1) ≃ (conjugateAt H G hs c s).rootSet Ω //
    ∀ (i : I) (j : Fin (r i+1)) (b : Fin (d i)),
      (u ⟨i,j⟩ b : Ω) ^ Fintype.card F = (u ⟨i,j+1⟩ (cyclicEdges j b) : Ω)}

private theorem cyclicRotation_pair {m n : ℕ} (j : Fin (n+1)) (b : Fin m) :
    (cyclicRotation m n).val (j,b) = (j+1, cyclicEdges j b) := rfl

set_option pp.explicit true in
/-- Curry the sheet coordinates and group them by arithmetic orbit. The
residue rank used in the canonical frame count is determined by the fields. -/
def actualCyclicFramesEquiv (d : I → ℕ)
    (c : SquarefreeCubics (fun i => orbitPolynomial F (G i))) :
    actualCyclicFrames (Ω := Ω) H G hs d c.val ≃ factorCubicFibre H Ω G d c := by
  have hr : r = fun i => finrank F (H i) - 1 := by
    funext i
    rw [hs i, Nat.add_sub_cancel]
  subst r
  refine
    { toFun := fun u i => ⟨fun j => u.val ⟨i,j⟩, ?_⟩
      invFun := fun v => ⟨fun s => (v s.1).val s.2, ?_⟩
      left_inv := fun _ => Subtype.ext (by rfl)
      right_inv := fun _ => funext fun _ => Subtype.ext (by rfl) }
  · rintro ⟨j,b⟩
    have hu := u.property i j b
    simp only [Fintype.card_eq_nat_card] at hu
    simp only [pow_one, cyclicRotation_pair]
    with_unfolding_all exact hu
  · intro i j b
    have hv := (v i).property (j,b)
    simp only [pow_one, cyclicRotation_pair] at hv
    rw [Fintype.card_eq_nat_card]
    with_unfolding_all exact hv

end
end HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

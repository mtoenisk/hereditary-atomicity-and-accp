import HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists
import HereditaryAtomicity.PrimeCounterexample.MixedOrbitRootFrobenius

/-! # Residue labels on the roots of a specialized orbit product

Over a label field the descended polynomial factors as a product indexed by
its Galois labels. On the separable locus exactly one factor vanishes at
each geometric root. Over a splitting overfield all label fibres have the
degree of the geometric polynomial.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrbitRootLabels

open Polynomial
open scoped Polynomial

noncomputable section

variable {K L E : Type*} [Field K] [Field L] [Field E]
  [Algebra K L] [FiniteDimensional K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]

/-- The actual coefficient identity after specializing a descended orbit product. -/
def IsOrbitProduct (P : K[X]) (Q : L[X]) : Prop :=
  P.map (algebraMap K L) = ∏ σ : L ≃ₐ[K] L, Q.map σ.toRingHom

/-- The orbit polynomial of a labelled graph satisfies the factorization
identity for every specialization over the base field. -/
theorem specialization_isOrbitProduct [IsGalois K L] (G : L[X][X]) (f : K[X]) :
    IsOrbitProduct ((MixedSpecialization.orbitPolynomial K G).eval f)
      (G.eval (f.map (algebraMap K L))) :=
  MixedSpecialization.orbit_specialization_map G _ (MixedSpecialization.orbitPolynomial_map G) f

variable {P : K[X]} {Q : L[X]} (hprod : IsOrbitProduct P Q) (hsep : P.Separable)

include hprod

private theorem factor_dvd (σ : L ≃ₐ[K] L) : Q.map σ.toRingHom ∣ P.map (algebraMap K L) := by
  rw [hprod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ σ)

theorem monic_of_orbit (hm : Q.Monic) : P.Monic := by
  apply (monic_map_iff (f := algebraMap K L)).mp
  rw [hprod]
  exact monic_prod_of_monic _ _ fun _ _ => hm.map _

include hsep

theorem natDegree_le_of_orbit : Q.natDegree ≤ P.natDegree := by
  have hd := natDegree_le_of_dvd (factor_dvd hprod (1 : L ≃ₐ[K] L)) hsep.map.ne_zero
  simpa only [natDegree_map] using hd

/-- A geometric root lies over precisely one Galois label. -/
theorem existsUnique_root_label (x : P.rootSet E) :
    ∃! σ : L ≃ₐ[K] L, aeval (x : E) (Q.map σ.toRingHom) = 0 := by
  classical
  have hx := aeval_eq_zero_of_mem_rootSet x.property
  rw [← aeval_map_algebraMap L, hprod, map_prod] at hx
  obtain ⟨σ, _, hσ⟩ := Finset.prod_eq_zero_iff.mp hx
  refine ⟨σ, hσ, fun τ hτ => ?_⟩
  by_contra hne
  have hdvd : Q.map τ.toRingHom * Q.map σ.toRingHom ∣ P.map (algebraMap K L) := by
    rw [hprod]
    simpa [hne] using Finset.prod_dvd_prod_of_subset ({τ, σ} : Finset (L ≃ₐ[K] L))
      Finset.univ (fun γ : L ≃ₐ[K] L => Q.map γ.toRingHom) (Finset.subset_univ _)
  exact (aeval_ne_zero_of_isCoprime (hsep.map.of_dvd hdvd).isCoprime (x : E)).elim
    (fun h => h hτ) (fun h => h hσ)

/-- The residue label attached to a geometric root by its vanishing factor. -/
def residueLabel (x : P.rootSet E) : L ≃ₐ[K] L :=
  (existsUnique_root_label hprod hsep x).exists.choose

theorem residueLabel_eq_iff (x : P.rootSet E) (σ : L ≃ₐ[K] L) :
    residueLabel hprod hsep x = σ ↔ aeval (x : E) (Q.map σ.toRingHom) = 0 := by
  have h := (existsUnique_root_label hprod hsep x).exists.choose_spec
  exact ⟨fun e => e ▸ h, fun hx => (existsUnique_root_label hprod hsep x).unique h hx⟩

/-- The fibre of the residue label is the root set of its conjugate factor. -/
def fibreEquivRoots (σ : L ≃ₐ[K] L) :
    {x : P.rootSet E // residueLabel hprod hsep x = σ} ≃ (Q.map σ.toRingHom).rootSet E where
  toFun x := ⟨x.val.val, mem_rootSet.mpr ⟨(hsep.map.of_dvd (factor_dvd hprod σ)).ne_zero,
    (residueLabel_eq_iff hprod hsep x.val σ).mp x.property⟩⟩
  invFun y := by
    have hy := aeval_eq_zero_of_mem_rootSet y.property
    have hP : aeval (y : E) P = 0 := by
      rw [← aeval_map_algebraMap L]
      have hdiv := _root_.map_dvd (aeval (y : E)) (factor_dvd hprod σ)
      rw [hy] at hdiv
      exact zero_dvd_iff.mp hdiv
    let x : P.rootSet E := ⟨y.val, mem_rootSet.mpr ⟨hsep.ne_zero, hP⟩⟩
    exact ⟨x, (residueLabel_eq_iff hprod hsep x σ).mpr hy⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over a splitting overfield every residue label has the geometric sheet degree. -/
theorem card_fibre (hsp : (P.map (algebraMap K E)).Splits) (σ : L ≃ₐ[K] L) :
    Nat.card {x : P.rootSet E // residueLabel hprod hsep x = σ} = Q.natDegree := by
  classical
  have hdvd := Polynomial.map_dvd (algebraMap L E) (factor_dvd hprod σ)
  rw [Polynomial.map_map (algebraMap K L) (algebraMap L E) P, ← IsScalarTower.algebraMap_eq] at hdvd
  have hsplit := hsp.of_dvd hsep.map.ne_zero hdvd
  rw [Nat.card_congr (fibreEquivRoots hprod hsep σ), Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree (hsep.map.of_dvd (factor_dvd hprod σ)) hsplit,
    natDegree_map]

/-- A label-compatible numbering of all the sheets by actual residue labels
and the geometric degree. -/
def rootFrame (hsp : (P.map (algebraMap K E)).Splits) :
    MixedChebotarevTwists.Frame (Prod.fst : (L ≃ₐ[K] L) × Fin Q.natDegree → _)
      (residueLabel hprod hsep (E := E)) := by
  classical
  let e (σ : L ≃ₐ[K] L) :=
    (Fintype.equivFinOfCardEq
      ((Fintype.card_eq_nat_card).trans (card_fibre hprod hsep hsp σ))).symm
  refine ⟨((Equiv.sigmaEquivProd _ _).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaFiberEquiv (residueLabel hprod hsep)), ?_⟩
  rintro ⟨σ,j⟩
  exact (e σ j).property

section Frobenius

open MixedOrbitRootFrobenius MixedFrobeniusDensity

variable [Fintype K] [Fintype E]

/-- Arithmetic Frobenius on the actual roots acts on the residue labels by
postcomposition with the relative Frobenius of the label field. -/
theorem residueLabel_frobenius (x : P.rootSet E) :
    residueLabel hprod hsep (rootFrobenius P x) =
      (residueLabel hprod hsep x).trans (FiniteField.frobeniusAlgEquivOfAlgebraic K L) := by
  apply (residueLabel_eq_iff hprod hsep _ _).mpr
  have hx := (residueLabel_eq_iff hprod hsep x _).mp rfl
  change aeval ((x : E) ^ Fintype.card K) _ = 0
  rw [Fintype.card_eq_nat_card, aeval_conjugate_qpow, hx, zero_pow (Nat.card_pos (α := K)).ne']

/-- Number the labels of an orbit of residue degree r+1 by Frobenius powers. -/
def numberedLabel {r : ℕ} (hr : Module.finrank K L = r+1) (x : P.rootSet E) : Fin (r+1) :=
  letI : Finite L := Module.finite_of_finite K
  (frobeniusLabelsOfRank K L hr).symm (residueLabel hprod hsep x)

open Fin.NatCast in
theorem numberedLabel_frobenius {r : ℕ} (hr : Module.finrank K L = r+1) (x : P.rootSet E) :
    numberedLabel hprod hsep hr (rootFrobenius P x) = numberedLabel hprod hsep hr x + 1 := by
  let : Finite L := Module.finite_of_finite K
  exact numberedLabel_succ K L hr _ _ (residueLabel_frobenius hprod hsep) x

/-- A reference frame for the actual polynomial roots with cyclically
numbered residue labels. -/
def numberedRootFrame (hsp : (P.map (algebraMap K E)).Splits) {r : ℕ}
    (hr : Module.finrank K L = r+1) :
    MixedChebotarevTwists.Frame (@Prod.fst (Fin (r+1)) (Fin Q.natDegree))
      (numberedLabel hprod hsep (E := E) hr) := by
  letI : Finite L := Module.finite_of_finite K
  exact numberedFrame (frobeniusLabelsOfRank K L hr) (rootFrame hprod hsep hsp)

/-- The same numbering in coordinates of a fixed geometric sheet degree d. -/
def numberedRootFrameOfDegree (hsp : (P.map (algebraMap K E)).Splits) {r d : ℕ}
    (hr : Module.finrank K L = r+1) (hd : Q.natDegree = d) :
    MixedChebotarevTwists.Frame (@Prod.fst (Fin (r+1)) (Fin d))
      (numberedLabel hprod hsep (E := E) hr) := by
  subst d
  exact numberedRootFrame hprod hsep hsp hr

end Frobenius


end
end HereditaryAtomicity.PrimeCounterexample.MixedOrbitRootLabels

import HereditaryAtomicity.PrimeCounterexample.MixedSliceSummation

/-! # Uniform half-main-term estimates by summing the fixed twists

Finitely many independent degree and genus bounds fit a common threshold.
The Frobenius split is chosen after the residue field has been specified. -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedUniformTwistMass
open MixedSliceSummation

/-- A common threshold for every residue field, independent of its universe. -/
def threshold {G : Type*} [Fintype G] (p H : ℕ) (g C : G → ℕ) : ℕ :=
  p * (max (Finset.univ.sup fun v => (g v)^2+3*g v+1)
    (2*Fintype.card G*(H+Finset.univ.sup C)))^2

theorem half_of_threshold {G : Type*} [Fintype G] (p H : ℕ) [Fact p.Prime]
    (g C : G → ℕ) (L : Type*) [Field L] [Fintype L] [CharP L p]
    (hB : threshold p H g C < Nat.card L) (count : G → ℕ) (good : ℕ)
    (hmass : ∑ v, count v = Fintype.card G * good)
    (hgood : (Nat.card L)^4 ≤ good + H*(Nat.card L)^3)
    (hu : ∀ v e s, Nat.card L = p^e*s → p^e ≤ s →
          (g v)^2+3*g v+1 < p^e →
          count v ≤ (Nat.card L)^4 + C v*(Nat.card L)^3*s)
    (a : G) : (Nat.card L)^4 ≤ 2 * count a := by
  classical
  let C' := Finset.univ.sup C
  let T := Finset.univ.sup fun v => (g v)^2+3*g v+1
  let D := max T (2*Fintype.card G*(H+C'))
  change p*D^2 < Nat.card L at hB
  obtain ⟨e,s,hcard,he,hes,-⟩ := exists_factors L p D (by simpa only [Fintype.card_eq_nat_card] using hB)
  rw [Fintype.card_eq_nat_card] at hcard
  apply half_main_of_slices a count hcard ((pow_pos (Fact.out : p.Prime).pos e).trans_le hes)
    hmass hgood (C := C') ?_ ((le_max_right _ _).trans he.le)
  intro v
  have ht : (g v)^2+3*g v+1 ≤ T :=
    Finset.le_sup (f := fun v => (g v)^2+3*g v+1) (Finset.mem_univ v)
  have hc : C v ≤ C' := Finset.le_sup (Finset.mem_univ v)
  exact (hu v e s hcard hes ((ht.trans (le_max_left _ _)).trans_lt he)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)) _)

/-- Count the rational points of any coefficient-descended principal open
inside an ambient common field containing a finite parameter extension. -/
theorem openTuple_mass {K E F Ω : Type*} [Field K] [Field E] [Field F] [Field Ω]
    [Algebra K E] [Algebra K F] [Algebra E Ω] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower K E Ω] [IsScalarTower K F Ω] [Fintype F]
    (h : MvPolynomial (Fin 4) K) (hn : h ≠ 0) :
    (Nat.card F)^4 ≤ Nat.card {a : Fin 4 → F //
      MvPolynomial.aeval (R := E) (fun i => algebraMap F Ω (a i)) (MvPolynomial.map (algebraMap K E) h) ≠ 0}
      + h.totalDegree*(Nat.card F)^3 := by
  let H := MvPolynomial.map (algebraMap K F) h
  have hH : H ≠ 0 := fun he => hn (MvPolynomial.map_injective (algebraMap K F) (FaithfulSMul.algebraMap_injective K F) (he.trans (map_zero _).symm))
  have eq (a : Fin 4 → F) :
      MvPolynomial.aeval (R := E) (fun i => algebraMap F Ω (a i)) (MvPolynomial.map (algebraMap K E) h)
        = algebraMap F Ω (MvPolynomial.eval a H) := by
    change MvPolynomial.eval₂Hom (algebraMap E Ω) _ _ = _
    rw [MvPolynomial.eval₂Hom_map_hom]
    dsimp only [H]
    rw [MvPolynomial.eval_map, MvPolynomial.hom_eval₂]
    rw [← IsScalarTower.algebraMap_eq K E Ω, ← IsScalarTower.algebraMap_eq K F Ω]
    rfl
  have ec : {a : Fin 4 → F // MvPolynomial.eval a H ≠ 0} ≃
      {a : Fin 4 → F // MvPolynomial.aeval (R := E) (fun i => algebraMap F Ω (a i))
        (MvPolynomial.map (algebraMap K E) h) ≠ 0} :=
    Equiv.subtypeEquivRight fun a => by rw [eq a, map_ne_zero (algebraMap F Ω)]
  have hdeg : H.totalDegree ≤ h.totalDegree := Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  apply (principal_open_mass hH).trans
  rw [Nat.card_congr ec]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hdeg) _

end HereditaryAtomicity.PrimeCounterexample.MixedUniformTwistMass

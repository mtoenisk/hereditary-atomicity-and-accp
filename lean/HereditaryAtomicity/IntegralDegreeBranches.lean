import HereditaryAtomicity.IntegralDegree
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Integral degree bounds the number of branches over a large residue field

The proof interpolates distinct source residues at actual maximal ideals by
Chinese remainders. A bounded monic equation cannot have too many such roots.
-/

noncomputable section
namespace HereditaryAtomicity
open Polynomial

/-- Distinct residue values at distinct branches force at least that much
integral degree. The extension need not be finite as a module. -/
theorem card_le_integralDegree_of_distinct_residues
    (R S : Type*) [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S]
    {d : ℕ} (hdeg : IntegralDegreeLE R S d)
    {ι : Type*} [Fintype ι]
    (Q : ι → MaximalSpectrum S) (hQ : Function.Injective Q)
    (c : ι → IsLocalRing.ResidueField R) (hc : Function.Injective c) :
    Fintype.card ι ≤ d := by
  classical
  let : Algebra.IsIntegral R S := ⟨hdeg.isIntegral⟩
  choose r hr using fun i => IsLocalRing.residue_surjective (c i)
  have hcop : Pairwise (fun i j => IsCoprime (Q i).asIdeal (Q j).asIdeal) := by
    intro i j hij
    let : (Q i).asIdeal.IsMaximal := (Q i).isMaximal
    let : (Q j).asIdeal.IsMaximal := (Q j).isMaximal
    exact Ideal.isCoprime_of_isMaximal (fun h => hij (hQ (MaximalSpectrum.ext h)))
  obtain ⟨w, hw⟩ := Ideal.exists_forall_sub_mem_ideal hcop (fun i => algebraMap R S (r i))
  obtain ⟨p, hp, hpd, hpw⟩ := hdeg w
  let pbar := p.map (IsLocalRing.residue R)
  have hpbar : pbar.Monic := hp.map _
  have hroots : ∀ i, pbar.eval (c i) = 0 := by
    intro i
    let P := (Q i).asIdeal
    let : P.IsMaximal := (Q i).isMaximal
    have hunder : P.comap (algebraMap R S) = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal P)
    have hqroot : aeval (Ideal.Quotient.mk P w) p = 0 := by
      simpa only [← aeval_algHom_apply, map_zero, Ideal.Quotient.mkₐ_eq_mk] using
        congrArg (Ideal.Quotient.mkₐ R P) hpw
    have hwQ : Ideal.Quotient.mk P w = algebraMap R (S ⧸ P) (r i) :=
      Ideal.Quotient.eq.mpr (hw i)
    rw [hwQ, aeval_algebraMap_apply_eq_algebraMap_eval] at hqroot
    have hmem : p.eval (r i) ∈ IsLocalRing.maximalIdeal R := by
      rw [← hunder]
      change algebraMap R S (p.eval (r i)) ∈ P
      exact Ideal.Quotient.eq_zero_iff_mem.mp hqroot
    have hres := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    rw [← hr i]
    simpa only [pbar, eval_map, eval₂_at_apply] using hres
  have hcard : (Finset.univ.image c).card ≤ pbar.natDegree := by
    apply card_le_degree_of_subset_roots
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact (mem_roots hpbar.ne_zero).mpr (hroots i)
  have hsize : (Finset.univ.image c).card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hc, Finset.card_univ]
  rw [hsize, hp.natDegree_map] at hcard
  exact hcard.trans hpd

/-- A residue field larger than a degree bound forces at
most that many actual maximal ideals of the integral extension. -/
theorem maximalSpectrum_card_le_integralDegree
    (R S : Type*) [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S]
    {d : ℕ} (hdeg : IntegralDegreeLE R S d)
    (hk : (d : Cardinal) < Cardinal.mk (IsLocalRing.ResidueField R)) :
    Cardinal.mk (MaximalSpectrum S) ≤ d := by
  classical
  by_contra hmany
  have hQ : (d + 1 : ℕ) ≤ Cardinal.mk (MaximalSpectrum S) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Cardinal.natCast_add_one_le_iff.mpr (lt_of_not_ge hmany)
  have hc : (d + 1 : ℕ) ≤ Cardinal.mk (IsLocalRing.ResidueField R) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Cardinal.natCast_add_one_le_iff.mpr hk
  obtain ⟨Qs, hQs⟩ := Cardinal.exists_finset_eq_card hQ
  obtain ⟨cs, hcs⟩ := Cardinal.exists_finset_eq_card hc
  let qe := (Finset.equivFinOfCardEq hQs.symm).symm
  let ce := (Finset.equivFinOfCardEq hcs.symm).symm
  have hbound := card_le_integralDegree_of_distinct_residues R S hdeg
    (fun i : Fin (d+1) => (qe i : MaximalSpectrum S))
    (Subtype.val_injective.comp qe.injective)
    (fun i : Fin (d+1) => (ce i : IsLocalRing.ResidueField R))
    (Subtype.val_injective.comp ce.injective)
  simp only [Fintype.card_fin, Nat.add_one_le_iff, lt_self_iff_false] at hbound

/-- In particular the extension has finitely many branches. -/
theorem finite_maximalSpectrum_of_integralDegree
    (R S : Type*) [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S]
    {d : ℕ} (hdeg : IntegralDegreeLE R S d)
    (hk : (d : Cardinal) < Cardinal.mk (IsLocalRing.ResidueField R)) :
    Finite (MaximalSpectrum S) :=
  Cardinal.mk_lt_aleph0_iff.mp ((maximalSpectrum_card_le_integralDegree R S hdeg hk).trans_lt
    Cardinal.natCast_lt_aleph0)

end HereditaryAtomicity

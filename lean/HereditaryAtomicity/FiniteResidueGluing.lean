import HereditaryAtomicity.BranchResidueEquations
import HereditaryAtomicity.FiniteGluingIteration
import HereditaryAtomicity.ResidueHomogeneous
import HereditaryAtomicity.SparseCutConductor
import Mathlib.Algebra.Polynomial.Lifts

noncomputable section
namespace HereditaryAtomicity
open Polynomial
open scoped NNReal

set_option backward.isDefEq.respectTransparency false in
/-- A lifted irreducible residue polynomial gives one literal source form with
exact simultaneous valuation minima at all normalization branches. -/
theorem finite_residue_binary_gluing
    (R K : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
    [Finite (IsLocalRing.ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
    (B : Subring K) [Algebra R B] [IsScalarTower R B K]
    [IsFractionRing B K] [Ring.KrullDimLE 1 B]
    (hB : IsPrueferDomain B) (hfield : ¬ IsField B)
    (t : B) (ht0 : t ≠ 0) (htJ : t ∈ Ideal.jacobson (⊥ : Ideal B))
    {d : ℕ} (hd : IntegralDegreeLE R B d) :
    ∃ q : R[X], q.Monic ∧ q.natDegree = d+1 ∧ ∀ a b : R, a ≠ 0 → b ≠ 0 →
      a ∈ IsLocalRing.maximalIdeal R → b ∈ IsLocalRing.maximalIdeal R →
      binaryHomogeneousEval q (d+1) a b ≠ 0 ∧
      binaryHomogeneousEval q (d+1) a b ∈ IsLocalRing.maximalIdeal R ∧
      ∀ P : MaximalSpectrum B,
        realValuationOrder (normalizedPrueferValuation B hB hfield t ht0 htJ P)
          (algebraMap R K (binaryHomogeneousEval q (d+1) a b)) =
        (d+1 : ℕ) * min
          (realValuationOrder (normalizedPrueferValuation B hB hfield t ht0 htJ P)
            (algebraMap R K a))
          (realValuationOrder (normalizedPrueferValuation B hB hfield t ht0 htJ P)
            (algebraMap R K b)) := by
  classical
  let : Algebra.IsIntegral R B := ⟨hd.isIntegral⟩
  obtain ⟨f, hf, hirr, hdeg⟩ := finiteField_exists_monic_irreducible_natDegree
    (IsLocalRing.ResidueField R) (d+1) (Nat.succ_pos d)
  obtain ⟨q₀, hq₀⟩ := Polynomial.map_surjective (IsLocalRing.residue R)
    IsLocalRing.residue_surjective f
  obtain ⟨q, hq, hqd, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts f).mpr ⟨q₀, hq₀⟩) hf
  refine ⟨q, hqm, hqd.trans hdeg, fun a b ha hb ham hbm => ?_⟩
  have hbranch : ∀ P : MaximalSpectrum B,
      binaryHomogeneousEval q (d+1) a b ≠ 0 ∧
      realValuationOrder (normalizedPrueferValuation B hB hfield t ht0 htJ P)
        (algebraMap R K (binaryHomogeneousEval q (d+1) a b)) =
      (d+1 : ℕ) * min
        (realValuationOrder (normalizedPrueferValuation B hB hfield t ht0 htJ P)
          (algebraMap R K a))
        (realValuationOrder (normalizedPrueferValuation B hB hfield t ht0 htJ P)
          (algebraMap R K b)) := by
    intro P
    let W := prueferMaximalValuation B hB P
    have hBW : B ≤ W.toSubring := LocalSubring.le_ofPrime B P.asIdeal
    let : Algebra B W := (Subring.inclusion hBW).toAlgebra
    let : IsLocalization P.asIdeal.primeCompl W := by
      change IsLocalization P.asIdeal.primeCompl (LocalSubring.ofPrime B P.asIdeal).toSubring
      infer_instance
    let : Algebra R W := ((algebraMap B W).comp (algebraMap R B)).toAlgebra
    let : IsScalarTower R B W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hcenter : P.asIdeal.comap (algebraMap R B) = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal P.asIdeal)
    let : IsLocalHom (algebraMap R W) := ⟨fun x hx => by
      apply IsLocalRing.notMem_maximalIdeal.mp
      rw [← hcenter]
      exact (IsLocalization.AtPrime.isUnit_to_map_iff W P.asIdeal
        (algebraMap R B x)).mp hx⟩
    have hE := integralDegreeLE_maximal_branch_residue R B W P.asIdeal hd
    have hmap : (q.map (algebraMap R W)).map (IsLocalRing.residue W) =
        f.map (algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField W)) := by
      rw [← hq, map_map, map_map]
      rfl
    have hres : ∀ x y : IsLocalRing.ResidueField W, x ≠ 0 ∨ y ≠ 0 →
        binaryHomogeneousEval ((q.map (algebraMap R W)).map (IsLocalRing.residue W))
          (d+1) x y ≠ 0 := by
      rw [hmap]
      intro x y hxy
      apply binaryHomogeneousEval_ne_zero _ (d+1) (by simpa using hdeg) (hf.map _) _ hxy
      intro z
      simpa only [eval_map_algebraMap] using
        irreducible_aeval_ne_zero_of_integralDegreeLE hE f hf hirr (by omega) z
    have hK : ∀ r : R, ((algebraMap R W r : W) : K) = algebraMap R K r := by
      intro r
      exact (IsScalarTower.algebraMap_apply R B K r).symm
    have haW : algebraMap R W a ≠ 0 := by
      intro h
      apply ha
      apply IsFractionRing.injective R K
      rw [← hK, h, map_zero, ZeroMemClass.coe_zero]
    have hbW : algebraMap R W b ≠ 0 := by
      intro h
      apply hb
      apply IsFractionRing.injective R K
      rw [← hK, h, map_zero, ZeroMemClass.coe_zero]
    have hw : ∀ x : K, x ∈ W ↔
        normalizedPrueferValuation B hB hfield t ht0 htJ P x ≤ 1 := by
      intro x
      rw [normalizedPrueferValuation, normalizeRealValuation_le_one_iff]
      change x ∈ prueferMaximalValuation B hB P ↔ _
      rw [← prueferMaximalRealValuation_valuationSubring B hB hfield P]
      rfl
    obtain ⟨hne, heq⟩ := realValuationOrder_binaryHomogeneousEval W
      (normalizedPrueferValuation B hB hfield t ht0 htJ P) hw
      (q.map (algebraMap R W)) (d+1) hres
      (algebraMap R W a) (algebraMap R W b) haW hbW
    rw [← map_binaryHomogeneousEval] at hne heq
    refine ⟨fun h => hne (by simp [h]), ?_⟩
    simpa only [hK] using heq
  obtain ⟨P⟩ := (inferInstance : Nonempty (MaximalSpectrum B))
  exact ⟨(hbranch P).1, binaryHomogeneousEval_mem_ideal q (d+1) (Nat.succ_pos d)
    (IsLocalRing.maximalIdeal R) ham hbm, fun P => (hbranch P).2⟩

/-- Finite-residue gluing for an arbitrary finite nonempty family of actual
source nonunits. The branch set may be infinite, and the cost is exactly one
factor of `d+1` per additional source input. -/
theorem finite_residue_finset_gluing
    (R K : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
    [Finite (IsLocalRing.ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
    (B : Subring K) [Algebra R B] [IsScalarTower R B K]
    [IsFractionRing B K] [Ring.KrullDimLE 1 B]
    (hB : IsPrueferDomain B) (hfield : ¬ IsField B)
    (t : B) (ht0 : t ≠ 0) (htJ : t ∈ Ideal.jacobson (⊥ : Ideal B))
    {d : ℕ} (hd : IntegralDegreeLE R B d)
    (T : Finset R) (hT : T.Nonempty)
    (hTR : ∀ a ∈ T, a ≠ 0 ∧ a ∈ IsLocalRing.maximalIdeal R) :
    ∃ r : R, r ≠ 0 ∧ r ∈ IsLocalRing.maximalIdeal R ∧
      ∀ (P : MaximalSpectrum B) (a : R), a ∈ T →
        realValuationOrder (normalizedPrueferValuation B hB hfield t ht0 htJ P)
          (algebraMap R K r) ≤
        ((d+1 : ℕ) : ℝ)^(T.card-1) *
          realValuationOrder (normalizedPrueferValuation B hB hfield t ht0 htJ P)
            (algebraMap R K a) := by
  let φ : R → MaximalSpectrum B → ℝ := fun a P =>
    realValuationOrder (normalizedPrueferValuation B hB hfield t ht0 htJ P)
      (algebraMap R K a)
  have hnonneg : ∀ a : R, (a ≠ 0 ∧ a ∈ IsLocalRing.maximalIdeal R) →
      ∀ P : MaximalSpectrum B, 0 ≤ φ a P := by
    intro a ha P
    apply (realValuationOrder_nonneg_iff _ ((map_ne_zero_iff _
      (IsFractionRing.injective R K)).mpr ha.1)).mpr
    rw [normalizedPrueferValuation, normalizeRealValuation_le_one_iff]
    apply (mem_pruefer_iff_realValuations_le_one B hB hfield _).mp _ P
    rw [IsScalarTower.algebraMap_apply R B K]
    exact (algebraMap R B a).property
  obtain ⟨q, _, _, hq⟩ := finite_residue_binary_gluing R K B hB hfield t ht0 htJ hd
  have hpair : ∀ a b : R,
      (a ≠ 0 ∧ a ∈ IsLocalRing.maximalIdeal R) →
      (b ≠ 0 ∧ b ∈ IsLocalRing.maximalIdeal R) →
      ∃ r : R, (r ≠ 0 ∧ r ∈ IsLocalRing.maximalIdeal R) ∧
        ∀ P, φ r P = (d+1 : ℕ) * min (φ a P) (φ b P) := by
    intro a b ha hb
    obtain ⟨hr0, hrm, hprof⟩ := hq a b ha.1 hb.1 ha.2 hb.2
    exact ⟨binaryHomogeneousEval q (d+1) a b, ⟨hr0, hrm⟩, hprof⟩
  obtain ⟨r, hr, hprof⟩ := finite_gluing_of_binary_minimum
    (fun a : R => a ≠ 0 ∧ a ∈ IsLocalRing.maximalIdeal R) φ ((d+1:ℕ):ℝ)
    (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le d)) hnonneg hpair T hT hTR
  exact ⟨r, hr.1, hr.2, hprof⟩

end HereditaryAtomicity

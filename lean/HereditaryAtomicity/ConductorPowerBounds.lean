import HereditaryAtomicity.NonunitLengths
import HereditaryAtomicity.NormalizationPowerConductor

/-!
# Quantitative bounds from one bounded power

The exact finite length is the greatest length of all nonunit decompositions.
The conductor quotient gives a strict bound for each actual nonunit profile;
taking an infimum gives a weak bound. No atomicity is assumed.
-/

noncomputable section
open scoped NNReal
namespace HereditaryAtomicity

variable {K : Type*} [Field K]
    (R : Subring K) [IsLocalRing R] [IsFractionRing R K] [Ring.KrullDimLE 1 R]
    (hfield : ¬ IsField R) (hB : IsPrueferDomain (integralClosure R K))
    (π : R) (hπ0 : π ≠ 0) (hπnu : ¬ IsUnit π)

/-- The chosen anchor's nth power has normalized order n on each actual branch. -/
theorem localNormalizationProfile_anchor_pow (n : ℕ)
    (P : MaximalSpectrum (integralClosure R K)) :
    localNormalizationProfile R K hfield hB π hπ0 hπnu ((π : K)^n) P = (n : ℝ) := by
  change realValuationOrder (localNormalizationValuations R K hfield hB π hπ0 hπnu P)
    ((π : K)^n) = (n : ℝ)
  rw [realValuationOrder_pow]
  change (n : ℝ) * localNormalizationProfile R K hfield hB π hπ0 hπnu (π : K) P = n
  rw [localNormalizationProfile_self R hfield hB π hπ0 hπnu, mul_one]

include hπnu in
omit [IsLocalRing R] [IsFractionRing R K] [Ring.KrullDimLE 1 R] in
/-- Any bound L on a positive anchor power is positive, because the power itself
is a nonunit. The assertion does not rely on atomicity. -/
theorem exact_power_length_pos {t L : ℕ} (ht : 0 < t)
    (hL : IsMaxNonunitFactorizationLength (π^t) L) : 0 < L :=
  hL.pos (fun h => hπnu ((isUnit_pow_iff ht.ne').mp h))

/-- If L is the exact maximum length of π^t, a source nonunit cannot have
profile maximum at most (t-h)/L: π^t/a^L returns through the closed conductor
threshold as one more actual nonunit factor. -/
theorem bounded_power_profile_sup_gt {h t L : ℕ} (hh : 0 < h) (ht : h < t)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R)
    (hL : IsMaxNonunitFactorizationLength (π^t) L)
    (a : R) (ha0 : a ≠ 0) (hanu : ¬ IsUnit a) :
    ((t : ℝ) - h) / L < sSup (Set.range
      (localNormalizationProfile R K hfield hB π hπ0 hπnu (a : K))) := by
  have ht0 : 0 < t := hh.trans ht
  have hL0 : 0 < L := exact_power_length_pos R π hπnu ht0 hL
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL0
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have haK : (a : K) ≠ 0 := Subtype.coe_ne_coe.mpr ha0
  have hπK : (π : K) ≠ 0 := Subtype.coe_ne_coe.mpr hπ0
  obtain ⟨_, Pmax, hmax⟩ := localNormalizationProfile_exists_extrema
    R K hfield hB π hπ0 hπnu haK
  have hbdd : BddAbove (Set.range
      (localNormalizationProfile R K hfield hB π hπ0 hπnu (a : K))) :=
    ⟨_, by rintro _ ⟨P, rfl⟩; exact (hmax P).2⟩
  by_contra! hsmall
  have haP (P) : localNormalizationProfile R K hfield hB π hπ0 hπnu (a : K) P ≤
      ((t : ℝ) - h) / L :=
    (le_csSup hbdd ⟨P, rfl⟩).trans hsmall
  let y : K := (π : K)^t / (a : K)^L
  have hy0 : y ≠ 0 := div_ne_zero (pow_ne_zero t hπK) (pow_ne_zero L haK)
  have hyP (P) : (h : ℝ) ≤ localNormalizationProfile R K hfield hB π hπ0 hπnu y P := by
    change (h : ℝ) ≤ realValuationOrder
      (localNormalizationValuations R K hfield hB π hπ0 hπnu P)
      ((π : K)^t / (a : K)^L)
    rw [realValuationOrder_div _ (pow_ne_zero t hπK) (pow_ne_zero L haK),
      realValuationOrder_pow]
    change (h : ℝ) ≤ (t : ℝ) *
      localNormalizationProfile R K hfield hB π hπ0 hπnu (π : K) P -
      realValuationOrder (localNormalizationValuations R K hfield hB π hπ0 hπnu P)
        ((a : K)^L)
    rw [localNormalizationProfile_self R hfield hB π hπ0 hπnu P, mul_one,
      realValuationOrder_pow]
    have hmul := (le_div_iff₀ hLR).mp (haP P)
    change (h : ℝ) ≤ (t : ℝ) - (L : ℝ) *
      localNormalizationProfile R K hfield hB π hπ0 hπnu (a : K) P
    nlinarith
  have hyR : y ∈ R := localNormalization_closed_conductor_mem R hfield hB π hπ0 hπnu
    hcond hy0 hyP
  let yR : R := ⟨y, hyR⟩
  have hynu : ¬ IsUnit yR := not_isUnit_of_localNormalizationProfile_pos
    R hfield hB π hπ0 hπnu yR Pmax (hhR.trans_le (hyP Pmax))
  let factors : Multiset R := yR ::ₘ Multiset.replicate L a
  have hn : ∀ z ∈ factors, ¬ IsUnit z := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact hynu
    · simpa only [Multiset.eq_of_mem_replicate hz] using hanu
  have hprod : factors.prod = π^t := by
    apply Subtype.val_injective
    simp only [factors, Multiset.prod_cons, Multiset.prod_replicate, Subring.coe_mul,
      Subring.coe_pow]
    change ((π : K)^t / (a : K)^L) * (a : K)^L = (π : K)^t
    exact div_mul_cancel₀ _ (pow_ne_zero L haK)
  have hcard := hL.card_le factors hn (hprod ▸ Associated.refl _)
  simp only [factors, Multiset.card_cons, Multiset.card_replicate] at hcard
  omega

/-- The infimum of actual profile maxima has the weak lower bound (t-h)/L.
The strict inequality for each source element need not survive the infimum. -/
theorem bounded_power_supFloor_lower {h t L : ℕ} (hh : 0 < h) (ht : h < t)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R)
    (hL : IsMaxNonunitFactorizationLength (π^t) L) :
    ((t : ℝ) - h) / L ≤ localNormalizationSupFloor R K hfield hB π hπ0 hπnu := by
  let : Nonempty {a : R // a ≠ 0 ∧ ¬ IsUnit a} := ⟨⟨π, hπ0, hπnu⟩⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨a, rfl⟩
  exact (bounded_power_profile_sup_gt R hfield hB π hπ0 hπnu hh ht hcond hL
    a.val a.property.1 a.property.2).le

/-- One bounded positive power above the conductor forces a positive actual
sup-floor, before any infinite-residue minimum-realization theorem is used. -/
theorem supFloor_pos_of_bounded_power {h t : ℕ} (hh : 0 < h) (ht : h < t)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R)
    (hbound : Factorization.HasBoundedFactorizations (π^t)) :
    0 < localNormalizationSupFloor R K hfield hB π hπ0 hπnu := by
  obtain ⟨L, hL⟩ := hasBoundedFactorizations_iff_exists_max_nonunitFactorizationLength.mp hbound
  have hL0 : (0 : ℝ) < L := by
    exact_mod_cast exact_power_length_pos R π hπnu (hh.trans ht) hL
  have hth : (h : ℝ) < t := by exact_mod_cast ht
  exact (div_pos (sub_pos.mpr hth) hL0).trans_le
    (bounded_power_supFloor_lower R hfield hB π hπ0 hπnu hh ht hcond hL)

/-- Evaluating an attained length-L decomposition at one fixed branch gives
L times that branch's actual floor at most t, even if its floor is zero. -/
theorem exact_power_length_mul_branchFloor_le {t L : ℕ}
    (hL : IsMaxNonunitFactorizationLength (π^t) L)
    (P : MaximalSpectrum (integralClosure R K)) :
    (L : ℝ) * localNormalizationBranchFloor R K hfield hB π hπ0 hπnu P ≤ (t : ℝ) := by
  obtain ⟨factors, hn, hfac, hcard⟩ := hL.attained
  have h := factorization_card_mul_le_valuation_order R.subtype R.subtype_injective
    (localNormalizationValuations R K hfield hB π hπ0 hπnu P)
    (localNormalizationValuations_le_one R K hfield hB π hπ0 hπnu P)
    (localNormalizationBranchFloor R K hfield hB π hπ0 hπnu P)
    (localNormalizationBranchFloor_le R K hfield hB π hπ0 hπnu P)
    (pow_ne_zero t hπ0) factors hn hfac
  rw [hcard] at h
  exact h.trans_eq (localNormalizationProfile_anchor_pow R hfield hB π hπ0 hπnu t P)

/-- The exact finite length yields both numerical floor estimates and the
uniform sharp upper bound for every all-nonunit decomposition of every power.
The branch P is an actual branch attaining the actual sup floor. -/
theorem bounded_power_quantitative_bounds {h t L : ℕ} (hh : 0 < h) (ht : h < t)
    (hcond : ∀ b : integralClosure R K, (π : K)^h * (b : K) ∈ R)
    (hL : IsMaxNonunitFactorizationLength (π^t) L)
    (P : MaximalSpectrum (integralClosure R K))
    (hP : localNormalizationBranchFloor R K hfield hB π hπ0 hπnu P =
      localNormalizationSupFloor R K hfield hB π hπ0 hπnu) :
    ((t : ℝ) - h) / L ≤ localNormalizationSupFloor R K hfield hB π hπ0 hπnu ∧
    localNormalizationSupFloor R K hfield hB π hπ0 hπnu ≤ (t : ℝ) / L ∧
    ∀ (n : ℕ) (factors : Multiset R), (∀ a ∈ factors, ¬ IsUnit a) →
      Associated factors.prod (π^n) →
      (factors.card : ℝ) ≤ (n : ℝ) * L / ((t : ℝ) - h) := by
  have hL0 : (0 : ℝ) < L := by
    exact_mod_cast exact_power_length_pos R π hπnu (hh.trans ht) hL
  have hth : (h : ℝ) < t := by exact_mod_cast ht
  have hδ : 0 < ((t : ℝ) - h) / L := div_pos (sub_pos.mpr hth) hL0
  have hlower := bounded_power_supFloor_lower R hfield hB π hπ0 hπnu hh ht hcond hL
  have hPpos : 0 < localNormalizationBranchFloor R K hfield hB π hπ0 hπnu P :=
    hP.symm ▸ hδ.trans_le hlower
  refine ⟨hlower, ?_, ?_⟩
  · apply (le_div_iff₀ hL0).mpr
    have hu := exact_power_length_mul_branchFloor_le R hfield hB π hπ0 hπnu hL P
    rw [hP] at hu
    nlinarith
  · intro n factors hn hfac
    have hb := factorization_card_le_localNormalizationProfile_div_branchFloor
      R K hfield hB π hπ0 hπnu P hPpos (pow_ne_zero n hπ0) factors hn hfac
    have hp : localNormalizationProfile R K hfield hB π hπ0 hπnu
        (algebraMap R K (π^n)) P = (n : ℝ) :=
      localNormalizationProfile_anchor_pow R hfield hB π hπ0 hπnu n P
    rw [hp, hP] at hb
    calc
      (factors.card : ℝ) ≤ (n : ℝ) /
          localNormalizationSupFloor R K hfield hB π hπ0 hπnu := hb
      _ ≤ (n : ℝ) / (((t : ℝ) - h) / L) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) hδ hlower
      _ = (n : ℝ) * L / ((t : ℝ) - h) := div_div_eq_mul_div _ _ _

end HereditaryAtomicity

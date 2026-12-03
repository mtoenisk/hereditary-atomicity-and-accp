import HereditaryAtomicity.CompactPoleCombination
import Mathlib.RingTheory.Bezout
import HereditaryAtomicity.BranchProfiles

/-! A common positive element makes a patch-compact rank-one intersection Bézout. -/

noncomputable section

namespace HereditaryAtomicity

open Set
open scoped ValuationPatch

variable {K : Type*} [Field K]

/-- A compact rank-one family admits a rational separator between the pole
locus of `t` and its complement. -/
theorem exists_compact_rankOne_separator
    {X : Set (ValuationSubring K)} (hX : IsCompact X) (hne : X.Nonempty)
    (hrank : ∀ V ∈ X, Nonempty V.valuation.RankOne)
    {x : K} (hx : x ≠ 0) (hxsmall : ∀ V ∈ X, V.valuation x < 1) (t : K) :
    ∃ e f : K, e + f = 1 ∧
      (∀ V ∈ X, V.valuation e ≤ 1 ∧ V.valuation f ≤ 1) ∧
      (∀ V ∈ X, 1 < V.valuation t →
        V.valuation e = 1 ∧ V.valuation f < 1) ∧
      (∀ V ∈ X, V.valuation t ≤ 1 →
        V.valuation e < 1 ∧ V.valuation f = 1) := by
  let Y : Set (ValuationSubring K) := X ∩ {V | t ∉ V}
  have hY : IsCompact Y := hX.inter_right (ValuationPatch.isClopen_not_mem t).isClosed
  have hpole : ∀ V ∈ Y, 1 < V.valuation t := by
    intro V hV
    exact lt_of_not_ge (fun h => hV.2 ((V.valuation_le_one_iff t).mp h))
  obtain ⟨n, hn, hdom⟩ := exists_uniform_pole_power hY
    (fun V hV => hrank V hV.1) hpole x⁻¹
  let q := x * t ^ n
  have hlarge : ∀ V ∈ X, 1 < V.valuation t → 1 < V.valuation q := by
    intro V hV ht
    have h := hdom V ⟨hV, fun hm => not_le_of_gt ht ((V.valuation_le_one_iff t).mpr hm)⟩
    rw [map_inv₀] at h
    change 1 < V.valuation (x * t ^ n)
    rw [map_mul]
    exact (inv_lt_iff_one_lt_mul₀' (pos_iff_ne_zero.mpr (V.valuation.ne_zero_iff.mpr hx))).mp h
  have hsmall : ∀ V ∈ X, V.valuation t ≤ 1 → V.valuation q < 1 := by
    intro V hV ht
    change V.valuation (x * t ^ n) < 1
    rw [map_mul, map_pow]
    calc
      V.valuation x * V.valuation t ^ n ≤ V.valuation x * 1 :=
        mul_le_mul le_rfl (pow_le_one₀ zero_le ht) zero_le zero_le
      _ < 1 := by simpa using hxsmall V hV
  have hden : 1 + q ≠ 0 := by
    obtain ⟨V, hV⟩ := hne
    by_cases ht : 1 < V.valuation t
    · have he : V.valuation (1 + q) = V.valuation q :=
        V.valuation.map_add_eq_of_lt_right (by simpa using hlarge V hV ht)
      intro hz
      rw [hz, map_zero] at he
      exact (ne_of_gt (zero_lt_one.trans (hlarge V hV ht))) he.symm
    · have he : V.valuation (1 + q) = 1 := by
        rw [V.valuation.map_add_eq_of_lt_left (by simpa using hsmall V hV (le_of_not_gt ht)), map_one]
      intro hz
      simp [hz] at he
  let e := q / (1 + q)
  let f := 1 / (1 + q)
  have hyes : ∀ V ∈ X, 1 < V.valuation t →
      V.valuation e = 1 ∧ V.valuation f < 1 := by
    intro V hV ht
    have hq := hlarge V hV ht
    have hd : V.valuation (1 + q) = V.valuation q :=
      V.valuation.map_add_eq_of_lt_right (by simpa using hq)
    constructor
    · dsimp [e]
      rw [map_div₀, hd, div_self (ne_of_gt (zero_lt_one.trans hq))]
    · dsimp [f]
      rw [map_div₀, map_one, hd, one_div]
      exact (inv_lt_one₀ (zero_lt_one.trans hq)).mpr hq
  have hno : ∀ V ∈ X, V.valuation t ≤ 1 →
      V.valuation e < 1 ∧ V.valuation f = 1 := by
    intro V hV ht
    have hq := hsmall V hV ht
    have hd : V.valuation (1 + q) = 1 := by
      rw [V.valuation.map_add_eq_of_lt_left (by simpa using hq), map_one]
    constructor
    · dsimp [e]
      simpa only [map_div₀, hd, div_one] using hq
    · simp only [f, map_div₀, hd, map_one, div_one]
  refine ⟨e, f, ?_, ?_, hyes, hno⟩
  · dsimp [e, f]
    rw [← add_div, add_comm q 1, div_self hden]
  · intro V hV
    by_cases ht : 1 < V.valuation t
    · exact ⟨(hyes V hV ht).1.le, (hyes V hV ht).2.le⟩
    · exact ⟨(hno V hV (le_of_not_gt ht)).1.le, (hno V hV (le_of_not_gt ht)).2.le⟩

/-- A pair in the actual intersection has a linear combination whose value
equals the maximum of the two input values at every member of the family. -/
theorem exists_pair_max_valuation_of_compact_rankOne
    {X : Set (ValuationSubring K)} (hX : IsCompact X) (hne : X.Nonempty)
    (hrank : ∀ V ∈ X, Nonempty V.valuation.RankOne)
    {x : K} (hx : x ≠ 0) (hxsmall : ∀ V ∈ X, V.valuation x < 1)
    (C : Subring K) (hC : ∀ z : K, z ∈ C ↔ ∀ V ∈ X, z ∈ V)
    (a b : C) (hb : b ≠ 0) :
    ∃ d : C, d ∈ Ideal.span ({a, b} : Set C) ∧
      ∀ V ∈ X, V.valuation (d : K) = max (V.valuation (a : K)) (V.valuation (b : K)) := by
  have hbK : (b : K) ≠ 0 := fun h => hb (Subtype.ext h)
  obtain ⟨e, f, _, hef, hyes, hno⟩ :=
    exists_compact_rankOne_separator hX hne hrank hx hxsmall ((a : K) / b)
  let eC : C := ⟨e, (hC e).mpr fun V hV => (V.valuation_le_one_iff e).mp (hef V hV).1⟩
  let fC : C := ⟨f, (hC f).mpr fun V hV => (V.valuation_le_one_iff f).mp (hef V hV).2⟩
  refine ⟨eC * a + fC * b, ?_, ?_⟩
  · exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · intro V hV
    have hbpos : 0 < V.valuation (b : K) :=
      pos_iff_ne_zero.mpr (V.valuation.ne_zero_iff.mpr hbK)
    change V.valuation (e * (a : K) + f * (b : K)) = _
    by_cases hab : V.valuation (b : K) < V.valuation (a : K)
    · have ht : 1 < V.valuation ((a : K) / b) := by
        rw [map_div₀]
        exact (one_lt_div₀ hbpos).mpr hab
      obtain ⟨he, hf⟩ := hyes V hV ht
      have hdom : V.valuation (f * (b : K)) < V.valuation (e * (a : K)) := by
        rw [map_mul, map_mul, he, one_mul]
        calc
          V.valuation f * V.valuation (b : K) < 1 * V.valuation (b : K) :=
            mul_lt_mul_of_pos_right hf hbpos
          _ = V.valuation (b : K) := one_mul _
          _ < V.valuation (a : K) := hab
      rw [V.valuation.map_add_eq_of_lt_left hdom, map_mul, he, one_mul, max_eq_left hab.le]
    · have hab' := le_of_not_gt hab
      have ht : V.valuation ((a : K) / b) ≤ 1 := by
        rw [map_div₀]
        exact (div_le_one₀ hbpos).mpr hab'
      obtain ⟨he, hf⟩ := hno V hV ht
      have hdom : V.valuation (e * (a : K)) < V.valuation (f * (b : K)) := by
        rw [map_mul, map_mul, hf, one_mul]
        calc
          V.valuation e * V.valuation (a : K) ≤ V.valuation e * V.valuation (b : K) :=
            mul_le_mul le_rfl hab' zero_le zero_le
          _ < V.valuation (b : K) := by
            simpa using mul_lt_mul_of_pos_right he hbpos
      rw [V.valuation.map_add_eq_of_lt_right hdom, map_mul, hf, one_mul, max_eq_right hab']

/-- The actual intersection of a nonempty patch-compact rank-one family is
Bézout if one nonzero field element is a nonunit at every member. -/
theorem isBezout_of_compact_rankOne_intersection
    {X : Set (ValuationSubring K)} (hX : IsCompact X) (hne : X.Nonempty)
    (hrank : ∀ V ∈ X, Nonempty V.valuation.RankOne)
    {x : K} (hx : x ≠ 0) (hxsmall : ∀ V ∈ X, V.valuation x < 1)
    (C : Subring K) (hC : ∀ z : K, z ∈ C ↔ ∀ V ∈ X, z ∈ V) : IsBezout C := by
  classical
  apply IsBezout.iff_span_pair_isPrincipal.mpr
  intro a b
  by_cases hb : b = 0
  · subst b
    simpa using (inferInstance : (Ideal.span ({a} : Set C)).IsPrincipal)
  obtain ⟨d, hd, hval⟩ :=
    exists_pair_max_valuation_of_compact_rankOne hX hne hrank hx hxsmall C hC a b hb
  have hdK : (d : K) ≠ 0 := by
    obtain ⟨V, hV⟩ := hne
    have hbK : (b : K) ≠ 0 := fun h => hb (Subtype.ext h)
    have hp : 0 < V.valuation (d : K) :=
      (pos_iff_ne_zero.mpr (V.valuation.ne_zero_iff.mpr hbK)).trans_le
        (by rw [hval V hV]; exact le_max_right _ _)
    exact V.valuation.ne_zero_iff.mp (ne_of_gt hp)
  have hdiv : ∀ z : C, (∀ V ∈ X, V.valuation (z : K) ≤ V.valuation (d : K)) → d ∣ z := by
    intro z hz
    have hmem : (z : K) / d ∈ C := (hC _).mpr fun V hV => by
      apply (V.valuation_le_one_iff _).mp
      rw [map_div₀]
      exact (div_le_one₀ (pos_iff_ne_zero.mpr (V.valuation.ne_zero_iff.mpr hdK))).mpr (hz V hV)
    refine ⟨⟨(z : K) / d, hmem⟩, ?_⟩
    apply Subtype.ext
    exact (mul_div_cancel₀ (z : K) hdK).symm
  have ha : d ∣ a := hdiv a fun V hV => by rw [hval V hV]; exact le_max_left _ _
  have hb' : d ∣ b := hdiv b fun V hV => by rw [hval V hV]; exact le_max_right _ _
  refine ⟨⟨d, le_antisymm ?_ ?_⟩⟩
  · apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact Ideal.mem_span_singleton.mpr ha
    · have : z = b := Set.mem_singleton_iff.mp hz
      subst z
      exact Ideal.mem_span_singleton.mpr hb'
  · exact (Ideal.span_singleton_le_iff_mem _).mpr hd

/-- Every maximal ideal of a Bézout intersection of a compact valuation
family is the center of one of the actual family members. -/
theorem exists_center_of_compact_bezout_intersection
    {X : Set (ValuationSubring K)} (hX : IsCompact X) (hne : X.Nonempty)
    (C : Subring K) [IsBezout C]
    (hC : ∀ z : K, z ∈ C ↔ ∀ V ∈ X, z ∈ V)
    (M : Ideal C) [M.IsMaximal] :
    ∃ V ∈ X, ∀ a : C, a ∈ M ↔ V.valuation (a : K) < 1 := by
  classical
  have hCV (V : ValuationSubring K) (hV : V ∈ X) : C ≤ V.toSubring :=
    fun z hz => (hC z).mp hz V hV
  suffices h : ∃ V ∈ X, ∀ a : M, V.valuation (a.1 : K) < 1 by
    obtain ⟨V, hV, hVM⟩ := h
    let f : C →+* V := Subring.inclusion (hCV V hV)
    let P := (IsLocalRing.maximalIdeal V).comap f
    have hMP : M ≤ P := fun a ha => by
      change ¬ IsUnit (f a)
      intro hu
      exact (hVM ⟨a, ha⟩).ne ((V.valuation_eq_one_iff (f a)).mp hu)
    have hP : P ≠ ⊤ := (Ideal.comap_isPrime f _).ne_top
    have heq : M = P := Ideal.IsMaximal.eq_of_le inferInstance hP hMP
    refine ⟨V, hV, fun a => ?_⟩
    rw [heq]
    change ¬ IsUnit (f a) ↔ V.valuation (a : K) < 1
    constructor
    · intro hu
      exact lt_of_le_of_ne (V.valuation_le_one (f a))
        (fun he => hu ((V.valuation_eq_one_iff (f a)).mpr he))
    · intro hv hu
      exact hv.ne ((V.valuation_eq_one_iff (f a)).mp hu)
  by_contra hn
  have hcover : X ⊆ ⋃ a : M, {V : ValuationSubring K | (a.1 : K) ∉ V.nonunits} := by
    intro V hV
    have hnV : ¬ ∀ a : M, V.valuation (a.1 : K) < 1 := fun h => hn ⟨V, hV, h⟩
    obtain ⟨a, ha⟩ := not_forall.mp hnV
    exact Set.mem_iUnion.mpr ⟨a, fun hm => ha (V.mem_nonunits_iff.mp hm)⟩
  obtain ⟨s, hs⟩ := hX.elim_finite_subcover
    (fun a : M => {V : ValuationSubring K | (a.1 : K) ∉ V.nonunits})
    (fun a => (ValuationPatch.isClopen_nonunits (a.1 : K)).compl.isOpen) hcover
  let S : Set C := (fun a : M => a.1) '' (s : Set M)
  let I : Ideal C := Ideal.span S
  have hIM : I ≤ M := Ideal.span_le.mpr (by rintro _ ⟨a, _, rfl⟩; exact a.2)
  let : I.IsPrincipal := IsBezout.isPrincipal_of_FG I
    (Submodule.fg_span (s.finite_toSet.image _))
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal I
  have hdM : d ∈ M := hIM (hd ▸ Ideal.subset_span (Set.mem_singleton d))
  have hdval : ∀ V ∈ X, V.valuation (d : K) = 1 := by
    intro V hV
    obtain ⟨a, ha, hunit⟩ := Set.mem_iUnion₂.mp (hs hV)
    have haI : a.1 ∈ I := Ideal.subset_span ⟨a, ha, rfl⟩
    rw [hd] at haI
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp haI
    have hav : V.valuation (a.1 : K) = 1 :=
      le_antisymm ((V.valuation_le_one_iff _).mpr (hCV V hV a.1.2))
        (not_lt.mp (fun h => hunit (V.mem_nonunits_iff.mpr h)))
    have hdle : V.valuation (d : K) ≤ 1 := (V.valuation_le_one_iff _).mpr (hCV V hV d.2)
    have hcle : V.valuation (c : K) ≤ 1 := (V.valuation_le_one_iff _).mpr (hCV V hV c.2)
    have hmul : V.valuation (a.1 : K) ≤ V.valuation (d : K) := by
      have heq : (a.1 : K) = (d : K) * (c : K) := congrArg Subtype.val hc
      rw [heq, map_mul]
      simpa using mul_le_mul le_rfl hcle zero_le zero_le
    exact le_antisymm hdle (hav ▸ hmul)
  have hd0 : (d : K) ≠ 0 := by
    obtain ⟨V, hV⟩ := hne
    exact V.valuation.ne_zero_iff.mp (by rw [hdval V hV]; exact one_ne_zero)
  have hinv : (d : K)⁻¹ ∈ C := (hC _).mpr fun V hV => by
    apply (V.valuation_le_one_iff _).mp
    rw [map_inv₀, hdval V hV, inv_one]
  have hdu : IsUnit d := isUnit_iff_exists_inv.mpr
    ⟨⟨(d : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hd0)⟩
  exact (show M.IsMaximal from inferInstance).ne_top (Ideal.eq_top_of_isUnit_mem M hdM hdu)

/-- A valuation overring centered at a maximal ideal of a Bézout domain is
the literal localization at that ideal inside the specified fraction field. -/
theorem ofPrime_eq_valuation_of_bezout_center
    (C : Subring K) [IsFractionRing C K] [IsBezout C]
    (M : Ideal C) [M.IsMaximal] (V : ValuationSubring K) (hCV : C ≤ V.toSubring)
    (hcenter : ∀ a : C, a ∈ M ↔ V.valuation (a : K) < 1) :
    (LocalSubring.ofPrime C M).toSubring = V.toSubring := by
  let U := (LocalSubring.ofPrime C M).toSubring
  apply le_antisymm
  · apply ofPrime_le_of_isUnit C V.toSubring M hCV
    intro s hs
    apply (V.valuation_eq_one_iff _).mpr
    exact le_antisymm ((V.valuation_le_one_iff _).mpr (hCV s.2))
      (not_lt.mp (fun h => hs ((hcenter s).mpr h)))
  · intro z hz
    obtain ⟨a, b, hb, hcop, rfl⟩ := exists_coprime_fraction C z
    have hbM : b ∉ M := by
      intro hbM
      have hbval := (hcenter b).mp hbM
      have haval : V.valuation (a : K) < 1 := by
        have he : (a : K) = ((a : K) / b) * b :=
          (div_mul_cancel₀ _ (Subtype.coe_ne_coe.mpr hb)).symm
        rw [he, map_mul]
        exact (mul_le_mul_of_nonneg_right ((V.valuation_le_one_iff _).mpr hz) zero_le).trans_lt
          (by simpa using hbval)
      obtain ⟨r, s, hrs⟩ := hcop
      have haM := (hcenter a).mpr haval
      exact (show M.IsMaximal from inferInstance).ne_top (Ideal.eq_top_of_isUnit_mem M
        (hrs ▸ M.add_mem (M.mul_mem_left r haM) (M.mul_mem_left s hbM)) isUnit_one)
    have hbunit : IsUnit (algebraMap C U b) :=
      IsLocalization.map_units U (⟨b, hbM⟩ : M.primeCompl)
    have hbinv : (b : K)⁻¹ ∈ U := Submonoid.inv_mem_of_isUnit hbunit
    simpa only [div_eq_mul_inv] using U.mul_mem (LocalSubring.le_ofPrime C M a.2) hbinv

/-- A Bézout intersection of a nonempty compact family of valuation rings of
dimension at most one also has dimension at most one. -/
theorem krullDimLE_one_of_compact_bezout_intersection
    {X : Set (ValuationSubring K)} (hX : IsCompact X) (hne : X.Nonempty)
    (hdim : ∀ V ∈ X, Ring.KrullDimLE 1 V)
    (C : Subring K) [IsFractionRing C K] [IsBezout C]
    (hC : ∀ z : K, z ∈ C ↔ ∀ V ∈ X, z ∈ V) : Ring.KrullDimLE 1 C := by
  apply Ring.krullDimLE_of_isLocalization_maximal
    (fun (M : Ideal C) _ => (LocalSubring.ofPrime C M).toSubring)
  intro M hM
  obtain ⟨V, hV, hcenter⟩ := exists_center_of_compact_bezout_intersection hX hne C hC M
  have he := ofPrime_eq_valuation_of_bezout_center C M V
    (fun z hz => (hC z).mp hz V hV) hcenter
  rw [he]
  exact hdim V hV

end HereditaryAtomicity

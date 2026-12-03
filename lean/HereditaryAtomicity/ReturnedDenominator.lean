import HereditaryAtomicity.CompactPoleCombination
import HereditaryAtomicity.GeneratingSubringAtomicity
import HereditaryAtomicity.IntegralPowerReturn
import HereditaryAtomicity.NormalizationCenters
import HereditaryAtomicity.FiniteNormalization
import HereditaryAtomicity.ArithmeticValuations
import Factorization.BFInstances

/-!
# Actual returned denominators for generating subrings

A compact discarded valuation boundary supplies a common pole. A Jacobson unit
then has its inverse in the source normalization with the correct full-fiber
zero pattern. Integral power return supplies a denominator in the source and
the coefficient subring simultaneously.
-/

noncomputable section

namespace HereditaryAtomicity

open scoped ValuationPatch

universe u v w

/-- An embedded unit and its inverse lie in every valuation ring containing
its entire source, so the unit has no positive value there. -/
theorem image_unit_not_mem_nonunits
    {A : Type u} {K : Type v} [CommRing A] [Field K]
    (f : A →+* K) (W : ValuationSubring K)
    (hmap : ∀ a : A, f a ∈ W) (a : Aˣ) : f a ∉ W.nonunits := by
  rw [W.mem_nonunits_iff_or]
  rintro (hz | hi)
  · exact (a.isUnit.map f).ne_zero hz
  · apply hi
    rw [← map_units_inv]
    exact hmap ((a⁻¹ : Aˣ) : A)

/-- A valuation containing the localization source contains the localization
exactly when the away denominator is not positive. -/
theorem contains_localization_away_iff
    {R : Type u} {T : Type v} {K : Type w}
    [CommRing R] [CommRing T] [Field K] [Algebra R T] [Algebra T K]
    [Algebra R K] [IsScalarTower R T K]
    (t : R) [IsLocalization.Away t T] (W : ValuationSubring K)
    (hsource : ∀ r : R, algebraMap R K r ∈ W) :
    (∀ x : T, algebraMap T K x ∈ W) ↔ algebraMap R K t ∉ W.nonunits := by
  constructor
  · intro h
    have ht := IsLocalization.Away.algebraMap_isUnit t (S := T)
    obtain ⟨u, hu⟩ := ht
    have hh := image_unit_not_mem_nonunits (algebraMap T K) W h u
    simpa only [hu, ← IsScalarTower.algebraMap_apply R T K] using hh
  · intro ht x
    have ht0 : algebraMap R K t ≠ 0 := by
      intro hz
      exact ht (hz ▸ W.mem_nonunits_iff_or.mpr (Or.inl rfl))
    have hinv : (algebraMap R K t)⁻¹ ∈ W := by
      by_contra h
      exact ht (W.mem_nonunits_iff_or.mpr (Or.inr h))
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj t x
    have hx : algebraMap T K x = algebraMap R K a / (algebraMap R K t) ^ n := by
      apply (eq_div_iff (pow_ne_zero n ht0)).mpr
      simpa only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply R T K]
        using congrArg (algebraMap T K) ha
    rw [hx, div_eq_mul_inv, ← inv_pow]
    exact W.toSubring.mul_mem (hsource a) (W.toSubring.pow_mem hinv n)

/-- A compact family outside a semilocal nonfield ring is positive on the
inverse of one actual source unit. -/
theorem exists_unit_positive_on_compact
    {A : Type u} {K : Type v} [CommRing A] [IsDomain A]
    [Finite (MaximalSpectrum A)] [Field K] (f : A →+* K)
    (hf : Function.Injective f) (hfield : ¬ IsField A)
    {X : Set (ValuationSubring K)} (hX : IsCompact X)
    (hrank : ∀ W ∈ X, Nonempty W.valuation.RankOne)
    (hout : ∀ W ∈ X, ∃ a : A, f a ∉ W) :
    ∃ u : Aˣ, ∀ W ∈ X, f u ∈ W.nonunits := by
  classical
  obtain ⟨j, hj0, hj⟩ := exists_nonzero_mem_jacobson_of_semilocal_nonfield A hfield
  have hjK : f j ≠ 0 := fun h => hj0 (hf (h.trans f.map_zero.symm))
  have hrange : ∀ W ∈ X, ¬ f.range ≤ W.toSubring := by
    intro W hW hle
    obtain ⟨a, ha⟩ := hout W hW
    exact ha (hle ⟨a, rfl⟩)
  obtain ⟨d, hd⟩ := exists_common_pole_on_compact hX hrank f.range hrange
  obtain ⟨a, ha⟩ := d.property
  have haX : ∀ W ∈ X, 1 < W.valuation (f a) := by
    intro W hW
    rw [ha]
    exact hd W hW
  obtain ⟨n, _, hn⟩ := exists_uniform_pole_power hX hrank haX (f j)⁻¹
  let z := j * a ^ n + 1
  have hz : IsUnit z := (Ideal.mem_jacobson_bot.mp hj) (a ^ n)
  refine ⟨hz.unit⁻¹, ?_⟩
  intro W hW
  have hprod : 1 < W.valuation (f (j * a ^ n)) := by
    have hh : (W.valuation (f j))⁻¹ < W.valuation (f a) ^ n := by
      simpa only [map_inv₀, map_pow] using hn W hW
    have hm := (inv_lt_iff_one_lt_mul₀' (pos_iff_ne_zero.mpr
      (W.valuation.ne_zero_iff.mpr hjK))).mp hh
    simpa only [map_mul, map_pow, mul_comm] using hm
  have hvz : 1 < W.valuation (f z) := by
    change 1 < W.valuation (f (j * a ^ n + 1))
    rw [map_add, map_one, W.valuation.map_add_eq_of_lt_left (by simpa using hprod)]
    exact hprod
  apply W.mem_nonunits_iff.mpr
  rw [map_units_inv, map_inv₀, IsUnit.unit_spec]
  exact (inv_lt_one₀ (zero_lt_one.trans hvz)).mpr hvz

/-- A second unit denominator gives the same away localization when a power
of it is divisible by the original denominator. -/
theorem isLocalization_away_of_dvd_pow
    {R : Type u} {T : Type v} [CommRing R] [CommRing T] [Algebra R T]
    (t s : R) [IsLocalization.Away t T] (hs : IsUnit (algebraMap R T s))
    (hdiv : ∃ k : ℕ, t ∣ s ^ k) : IsLocalization.Away s T := by
  obtain ⟨k, hk⟩ := hdiv
  have hcofinal : ∀ m : ℕ, ∃ n : ℕ, t ^ m ∣ s ^ n := by
    intro m
    exact ⟨k * m, by simpa only [pow_mul] using pow_dvd_pow_of_dvd hk m⟩
  apply IsLocalization.Away.mk s hs
  · intro x
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj t x
    obtain ⟨n, q, hq⟩ := hcofinal m
    refine ⟨n, a * q, ?_⟩
    rw [← map_pow, hq, map_mul, map_pow, ← mul_assoc, ha, map_mul]
  · intro a b hab
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq t hab
    obtain ⟨n, q, hq⟩ := hcofinal m
    refine ⟨n, ?_⟩
    rw [hq, mul_right_comm, hm, mul_right_comm]

/-- The exact returned denominator in the generating-subring criterion, constructed inside the source
and as a unit in the coefficient subring. The fraction-field embedding of the
localization is explicit and injective. -/
theorem exists_returned_denominator_of_generates_localization
    {R : Type u} {T : Type v} [CommRing R] [IsDomain R]
    [Finite (MaximalSpectrum R)] [CommRing T] [IsDomain T] [Algebra R T]
    (hR : Factorization.IsHereditarilyAtomic R) (hfield : ¬ IsField R)
    (M : Submonoid R) [IsLocalization M T]
    (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra T K] [IsScalarTower R T K]
    (hinj : Function.Injective (algebraMap T K)) (C : Subring T)
    (hCfield : ¬ IsField C)
    (hunit : ∀ c : C, IsUnit (c : T) → IsUnit c)
    (hgen : (algebraMap R T).range ⊔ C = ⊤) :
    ∃ s : R, IsLocalization.Away s T ∧ ∃ hs : algebraMap R T s ∈ C,
      IsUnit (⟨algebraMap R T s, hs⟩ : C) := by
  classical
  let : Ring.KrullDimLE 1 R := semilocal_dimensionLE_one hR
  let : Finite (MaximalSpectrum T) :=
    finite_maximalSpectrum_localization_of_dimensionLE_one R M T
  let : Finite (MaximalSpectrum C) :=
    finite_maximalSpectrum_subring_of_unit_reflection C hunit
  obtain ⟨t, _, ht⟩ := exists_isLocalization_away_of_semilocal_dimensionLEOne M (T := T)
  let : IsLocalization.Away t T := ht
  have htK0 : algebraMap R K t ≠ 0 := by
    have hh := (IsLocalization.Away.algebraMap_isUnit t (S := T)).map (algebraMap T K)
    simpa only [← IsScalarTower.algebraMap_apply R T K] using hh.ne_zero
  let X : Set (ValuationSubring K) :=
    {W | (∀ r : R, algebraMap R K r ∈ W) ∧ algebraMap R K t ∈ W.nonunits}
  have hclosed : IsClosed {W : ValuationSubring K | ∀ r : R, algebraMap R K r ∈ W} := by
    have hh := isClosed_iInter (fun r : R =>
      (ValuationPatch.isClopen_mem (algebraMap R K r)).isClosed)
    simpa only [Set.iInter_ofPred] using hh
  have hX : IsCompact X :=
    (hclosed.inter (ValuationPatch.isClopen_nonunits (algebraMap R K t)).isClosed).isCompact
  have hrank : ∀ W ∈ X, Nonempty W.valuation.RankOne := by
    intro W hW
    apply valuationSubring_rankOne_of_semilocal_hereditarilyAtomic hR hfield K W
    intro htop
    rcases W.mem_nonunits_iff_or.mp hW.2 with hz | hi
    · exact htK0 hz
    · exact hi (by rw [htop]; trivial)
  let f : C →+* K := (algebraMap T K).comp C.subtype
  have hf : Function.Injective f := hinj.comp Subtype.val_injective
  have hout : ∀ W ∈ X, ∃ c : C, f c ∉ W := by
    intro W hW
    by_contra hnone
    have hC : ∀ c : C, f c ∈ W := fun c => by
      by_contra hc
      exact hnone ⟨c, hc⟩
    let U := W.toSubring.comap (algebraMap T K)
    have hle : (algebraMap R T).range ⊔ C ≤ U := by
      apply sup_le
      · rintro _ ⟨r, rfl⟩
        change algebraMap T K (algebraMap R T r) ∈ W
        rw [← IsScalarTower.algebraMap_apply R T K]
        exact hW.1 r
      · intro c hc
        exact hC ⟨c, hc⟩
    rw [hgen] at hle
    have hT : ∀ x : T, algebraMap T K x ∈ W := fun x => hle (show x ∈ (⊤ : Subring T) from trivial)
    exact (contains_localization_away_iff (T := T) t W hW.1).mp hT hW.2
  obtain ⟨u, hu⟩ := exists_unit_positive_on_compact f hf hCfield hX hrank hout
  have hu0 : f u ≠ 0 := (u.isUnit.map f).ne_zero
  have hmem : ∀ W : ValuationSubring K,
      (∀ r : R, algebraMap R K r ∈ W) → f u ∈ W := by
    intro W hW
    by_cases htW : algebraMap R K t ∈ W.nonunits
    · exact W.nonunits_subset (hu W ⟨hW, htW⟩)
    · exact (contains_localization_away_iff (T := T) t W hW).mpr htW (u : C)
  have hsupport : ∀ W : ValuationSubring K,
      (∀ r : R, algebraMap R K r ∈ W) →
      (f u ∈ W.nonunits ↔ algebraMap R K t ∈ W.nonunits) := by
    intro W hW
    constructor
    · intro huW
      by_contra htW
      have hT := (contains_localization_away_iff (T := T) t W hW).mpr htW
      exact image_unit_not_mem_nonunits (algebraMap T K) W hT
        (Units.map C.subtype.toMonoidHom u) huW
    · intro htW
      exact hu W ⟨hW, htW⟩
  have huB : f u ∈ integralClosure R K := by
    by_contra hnot
    obtain ⟨W, hBW, huW⟩ :=
      (integralClosure R K).toSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
    exact huW (hmem W (fun r => hBW ((integralClosure R K).algebraMap_mem r)))
  let x : integralClosure R K := ⟨f u, huB⟩
  let : Ring.KrullDimLE 1 (integralClosure R K) := (semilocal_normalization_structure hR K).2
  have hx0 : x ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have htB0 : algebraMap R (integralClosure R K) t ≠ 0 :=
    fun h => htK0 (congrArg Subtype.val h)
  have hpattern : ∀ P : PrimeSpectrum (integralClosure R K),
      x ∈ P.asIdeal ↔ algebraMap R (integralClosure R K) t ∈ P.asIdeal := by
    intro P
    by_cases hP : P.asIdeal = ⊥
    · simp only [hP, Ideal.mem_bot, hx0, htB0]
    · obtain ⟨W, hBW, hcenter⟩ :=
        exists_valuationSubring_centered_at_normalization_prime R K P.asIdeal hP
      have hW : ∀ r : R, algebraMap R K r ∈ W :=
        fun r => hBW ((integralClosure R K).algebraMap_mem r)
      exact (hcenter x).symm.trans ((hsupport W hW).trans
        (hcenter (algebraMap R (integralClosure R K) t)))
  obtain ⟨n, hn, s, hsK⟩ := semilocal_integral_power_return hR hfield K x (by
    intro P Q hPQ
    rw [hpattern P, hpattern Q]
    change t ∈ (PrimeSpectrum.comap (algebraMap R (integralClosure R K)) P).asIdeal ↔
      t ∈ (PrimeSpectrum.comap (algebraMap R (integralClosure R K)) Q).asIdeal
    rw [hPQ])
  have hsT : algebraMap R T s = ((u ^ n : Cˣ) : C) := by
    apply hinj
    change algebraMap T K (algebraMap R T s) = algebraMap T K ((u : C) ^ n : C)
    rw [← IsScalarTower.algebraMap_apply R T K, Subring.coe_pow, map_pow]
    exact hsK
  have hsC : algebraMap R T s ∈ C := hsT ▸ (u ^ n : Cˣ).val.property
  have hsunit : IsUnit (⟨algebraMap R T s, hsC⟩ : C) := by
    convert (u ^ n).isUnit using 1
    exact Subtype.ext hsT
  have hsB : algebraMap R (integralClosure R K) s = x ^ n := Subtype.ext hsK
  have hst : ∀ P : PrimeSpectrum R, s ∈ P.asIdeal ↔ t ∈ P.asIdeal := by
    intro P
    obtain ⟨Q, hQ⟩ := Algebra.IsIntegral.comap_surjective R (integralClosure R K) P
    rw [← hQ]
    change algebraMap R (integralClosure R K) s ∈ Q.asIdeal ↔
      algebraMap R (integralClosure R K) t ∈ Q.asIdeal
    rw [hsB, Q.isPrime.pow_mem_iff_mem n hn, hpattern Q]
  have hsrad : s ∈ (Ideal.span ({t} : Set R)).radical := by
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    rintro P ⟨hle, hP⟩
    exact (hst ⟨P, hP⟩).mpr (hle (Ideal.subset_span (Set.mem_singleton t)))
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hsrad
  refine ⟨s, isLocalization_away_of_dvd_pow t s ?_ ⟨k, Ideal.mem_span_singleton.mp hk⟩,
    hsC, hsunit⟩
  exact hsunit.map C.subtype

/-- A map out of a localization is injective as soon as its composite with
the source map is injective. This discharges faithfulness of the canonical
embedding into the source fraction field. -/
theorem localization_embedding_injective
    {R : Type u} {T : Type v} {K : Type w}
    [CommRing R] [CommRing T] [CommRing K]
    [Algebra R T] [Algebra T K] [Algebra R K] [IsScalarTower R T K]
    (M : Submonoid R) [IsLocalization M T]
    (hinj : Function.Injective (algebraMap R K)) :
    Function.Injective (algebraMap T K) := by
  intro x y hxy
  obtain ⟨a, b, m, ha, hb⟩ := IsLocalization.surj₂ M T x y
  have hab : a = b := by
    apply hinj
    rw [IsScalarTower.algebraMap_apply R T K a,
      IsScalarTower.algebraMap_apply R T K b, ← ha, ← hb, map_mul, map_mul, hxy]
  exact (IsLocalization.map_units T m).mul_left_inj.mp
    (ha.trans ((congrArg (algebraMap R T) hab).trans hb.symm))

/-- Generating-subring criterion: a unit-reflecting subring which
joins the source to generate its localization is atomic. All returned
denominator and arithmetic hypotheses are proved internally. -/
theorem atomic_of_generates_localization
    {R : Type u} {T : Type v} [CommRing R] [IsDomain R]
    [Finite (MaximalSpectrum R)] [CommRing T] [IsDomain T] [Algebra R T]
    (hR : Factorization.IsHereditarilyAtomic R) (hfield : ¬ IsField R)
    (M : Submonoid R) [IsLocalization M T]
    (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra T K] [IsScalarTower R T K]
    (hinj : Function.Injective (algebraMap T K)) (C : Subring T)
    (hunit : ∀ c : C, IsUnit (c : T) → IsUnit c)
    (hgen : (algebraMap R T).range ⊔ C = ⊤) :
    Factorization.IsAtomicDomain C := by
  classical
  by_cases hCfield : IsField C
  · let := hCfield.toField
    exact (Factorization.isBFDomain_of_field C).isAtomicDomain
  · obtain ⟨s, hs, hsC, hsu⟩ := exists_returned_denominator_of_generates_localization
      hR hfield M K hinj C hCfield hunit hgen
    let := hs
    exact isAtomicDomain_of_returned_denominator hR C hunit s hsC hsu

/-- The generating-subring criterion with injectivity of the fraction-field
embedding discharged from the actual localization structure. -/
theorem atomic_of_generates_localization_canonical
    {R : Type u} {T : Type v} [CommRing R] [IsDomain R]
    [Finite (MaximalSpectrum R)] [CommRing T] [IsDomain T] [Algebra R T]
    (hR : Factorization.IsHereditarilyAtomic R) (hfield : ¬ IsField R)
    (M : Submonoid R) [IsLocalization M T]
    (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra T K] [IsScalarTower R T K] (C : Subring T)
    (hunit : ∀ c : C, IsUnit (c : T) → IsUnit c)
    (hgen : (algebraMap R T).range ⊔ C = ⊤) :
    Factorization.IsAtomicDomain C :=
  atomic_of_generates_localization hR hfield M K
    (localization_embedding_injective M (IsFractionRing.injective R K)) C hunit hgen

end HereditaryAtomicity

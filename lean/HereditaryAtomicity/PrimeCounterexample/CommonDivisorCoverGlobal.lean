import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverPlace
import Mathlib.RingTheory.DedekindDomain.Factorization
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFractionField
import HereditaryAtomicity.PrimeCounterexample.MixedNormality
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.Algebra.CharP.Invertible

/-! # The global uniform denominator of a common-divisor cover -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain HereditaryAtomicity.CharP

section Unramified

/-- On the open set where the endpoint is a unit, the two signed equations
annihilate the differentials of both affine coordinates. -/
theorem formallyUnramified_signed_unit {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {p : ℕ} [hp : Fact p.Prime] [CharP R p] {m n : ℕ} (hm : ¬p ∣ m) (hn : p ∣ n)
    {T H : A} (hT : IsUnit T) {x y : R} (hxy : x*y = algebraMap A R T)
    (hs : x^m+y^n = algebraMap A R H) (hgen : Algebra.adjoin A ({x,y} : Set R) = ⊤) :
    Algebra.FormallyUnramified A R := by
  let D := KaehlerDifferential.D A R
  have hx : IsUnit x := ((Commute.all x y).isUnit_mul_iff.mp (show IsUnit (x*y) by rw [hxy]; exact hT.map _)).1
  have hdx : D x = 0 := by
    have h := congrArg D hs
    rw [map_add,D.leibniz_pow,D.leibniz_pow,← Nat.cast_smul_eq_nsmul R,
      ← Nat.cast_smul_eq_nsmul R, (CharP.cast_eq_zero_iff R p n).mpr hn,zero_smul,
      add_zero,D.map_algebraMap] at h
    exact (hx.pow _).smul_eq_zero.mp (((CharP.isUnit_natCast_iff (R := R) hp.out).mpr hm).smul_eq_zero.mp h)
  have hdy : D y = 0 := by
    have h := congrArg D hxy
    rw [D.leibniz,hdx,smul_zero,add_zero,D.map_algebraMap] at h
    exact hx.smul_eq_zero.mp h
  have hD : D = 0 := by
    apply Derivation.ext_of_adjoin_eq_top _ hgen
    rintro z (rfl|hz)
    · exact hdx
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact hdy
  have hbot : (⊤ : Submodule R (KaehlerDifferential A R)) ≤ ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation,Submodule.span_le]
    rintro z ⟨a,rfl⟩
    exact show D a = 0 from DFunLike.congr_fun hD a
  exact ⟨⟨fun a b => (show a = 0 from hbot Submodule.mem_top).trans
    (show b = 0 from hbot Submodule.mem_top).symm⟩⟩

/-- The integral closure of the signed root order is exactly the integral
closure of the old affine ring in the same field. -/
theorem isIntegral_signed_raw_iff {A E : Type*} [CommRing A] [Nontrivial A]
    [CommRing E] [Algebra A E] {T H : A} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {x y : E} (hxy : x*y = algebraMap A E T) (hs : x^m+y^n = algebraMap A E H) (w : E) :
    IsIntegral (Algebra.adjoin A ({x,y} : Set E)) w ↔ IsIntegral A w := by
  have hint {i j : ℕ} (hj : 0 < j) {a b : E} (hab : a*b = algebraMap A E T)
      (hr : a^i+b^j = algebraMap A E H) : IsIntegral A b :=
    ⟨OrdinaryPresentation.ratioEliminant T H 0 i j,
     (OrdinaryPresentation.isMonicOfDegree_ratioEliminant T H 0 (by simpa using hj)).monic,
     OrdinaryPresentation.aeval_ratioEliminant T H 0 hab (by simpa using hr)⟩
  have : Module.Finite A (Algebra.adjoin A ({x,y} : Set E)) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (by simp) <| by
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | hay
      · exact hint hm ((mul_comm ..).trans hxy) ((add_comm ..).trans hs)
      · obtain rfl := Set.mem_singleton_iff.mp hay
        exact hint hn hxy hs
  exact ⟨isIntegral_trans w, fun h => h.tower_top⟩

/-- An affine raw root order is étale and normal wherever the old endpoint
is invertible. Its fraction field is supplied by its two signed generators. -/
theorem integral_mem_raw_of_unit {O K E : Type*} [CommRing O] [IsDedekindDomain O]
    [Field K] [Algebra O K] [IsFractionRing O K] [Field E] [Algebra K E]
    [Algebra O E] [IsScalarTower O K E] {p : ℕ} [Fact p.Prime] [CharP O p]
    {m n : ℕ} (hm₀ : 0 < m) (hn₀ : 0 < n) (hm : ¬p ∣ m) (hn : p ∣ n)
    {T H : O} (hT : IsUnit T) {x y : E} (hxy : x*y = algebraMap O E T)
    (hs : x^m+y^n = algebraMap O E H) (hgen : Algebra.adjoin K ({x,y} : Set E) = ⊤)
    (w : E) (hw : IsIntegral O w) : w ∈ Algebra.adjoin O ({x,y} : Set E) := by
  let R := Algebra.adjoin O ({x,y} : Set E)
  let X : R := ⟨x,Algebra.subset_adjoin (Set.mem_insert ..)⟩
  let Y : R := ⟨y,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have hinj : Function.Injective (algebraMap O E) := by
    rw [IsScalarTower.algebraMap_eq O K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective O K)
  have hinj' : Function.Injective (algebraMap O R) := fun _ _ h => hinj (congrArg R.val h)
  let : CharP R p := charP_of_injective_algebraMap hinj' p
  let : Module.IsTorsionFree O R := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj'
  have hr : Algebra.adjoin O ({X,Y} : Set R) = ⊤ := by
    apply Subalgebra.map_injective (f := R.val) Subtype.val_injective
    rw [AlgHom.map_adjoin,Set.image_insert_eq,Set.image_singleton,Algebra.map_top,Subalgebra.range_val]
    rfl
  let : Algebra.FormallyUnramified O R := formallyUnramified_signed_unit hm hn hT
    (show X*Y = algebraMap O R T from Subtype.ext hxy)
    (show X^m+Y^n = algebraMap O R H from Subtype.ext hs) hr
  let : Algebra.FiniteType O R := Algebra.FiniteType.adjoin_of_finite (by simp)
  let : Algebra.FinitePresentation O R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let : Algebra.Etale O R := Algebra.Etale.of_formallyUnramified_of_flat
  let : IsIntegrallyClosed R := MixedNormality.isIntegrallyClosed_of_etale O R
  have hgen' := cover_generators_surjective_aeval
    (show algebraMap O K T ≠ 0 from (hT.map _).ne_zero) hm₀ hn₀
    (hxy.trans (IsScalarTower.algebraMap_apply O K E _))
    (hs.trans (IsScalarTower.algebraMap_apply O K E _)) hgen
  let : IsFractionRing R E := IdealEndpointGluing.isFractionRing_of_polynomial_generation R X hgen'.1
  obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff E).mp (inferInstance : IsIntegrallyClosed R) hw.tower_top
  exact ha ▸ a.2

end Unramified

/-- Clear a single denominator outside the prime after localizing the coefficient ring
of the affine pair. This works for every localization of the old normalization. -/
theorem denominator_of_mem_localized_raw {A O E : Type*} [CommRing A] [CommRing O] [CommRing E]
    [Algebra A O] [Algebra O E] [Algebra A E] [IsScalarTower A O E]
    (S : Submonoid A) [IsLocalization S O] (x y w : E)
    (hw : w ∈ Algebra.adjoin O ({x,y} : Set E)) :
    ∃ s : S, algebraMap A E s * w ∈ Algebra.adjoin A ({x,y} : Set E) := by
  let R := Algebra.adjoin A ({x,y} : Set E)
  induction hw using Algebra.adjoin_induction with
  | mem a ha => exact ⟨1,by simpa using (Algebra.subset_adjoin ha : a ∈ R)⟩
  | algebraMap a =>
    obtain ⟨⟨c,s⟩,hs⟩ := IsLocalization.surj S a
    refine ⟨s,?_⟩
    have he := congrArg (algebraMap O E) hs
    rw [map_mul,← IsScalarTower.algebraMap_apply A O E,← IsScalarTower.algebraMap_apply A O E] at he
    rw [mul_comm,he]
    exact R.algebraMap_mem c
  | add a b _ _ ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    refine ⟨s*t,?_⟩
    convert R.add_mem (R.mul_mem (R.algebraMap_mem t) hs) (R.mul_mem (R.algebraMap_mem s) ht) using 1
    simp only [Submonoid.coe_mul,map_mul]
    ring
  | mul a b _ _ ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    refine ⟨s*t,?_⟩
    convert R.mul_mem hs ht using 1
    simp only [Submonoid.coe_mul,map_mul]
    ring

open scoped nonZeroDivisors

/-- A fixed power of the seed clears the full affine normalization into the signed
root order. The power and threshold work for every admissible pair of exponents
and every field generated by such a pair, including at critical zeros of the translate. -/
theorem exists_uniform_affine_raw_conductor {k A K : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra k K] [Algebra.EssFiniteType k K] [Algebra k A] [IsScalarTower k A K]
    {p : ℕ} [hp : Fact p.Prime] [CharP k p] [CharP K p]
    (hdim : Algebra.trdeg k K = 1) {g : K} (hg : g ∉ pthPowers K p) {e : ℕ} (he : 0 < e)
    {d : ℕ} (hd : 0 < d) (T H z : A) (hT : T ≠ 0)
    (hbad : ∀ v : HeightOneSpectrum A, T ∈ v.asIdeal → z ∈ v.asIdeal ∧ H-1 ∈ v.asIdeal)
    (htrans : algebraMap A K H = 1+g^(p^e)-g) :
    ∃ b M : ℕ, ∀ m ≥ M, 0 < m → ¬p ∣ m → ∀ N, ¬p ∣ N →
      ∀ {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
        [Algebra A E] [IsScalarTower A K E] (x y : E),
      x*y = algebraMap A E T → x^m + y^(p^d*N) = algebraMap A E H →
      Algebra.adjoin K ({x,y} : Set E) = ⊤ →
      ∀ w : E, IsIntegral A w → algebraMap A E (z^b)*w ∈ Algebra.adjoin A ({x,y} : Set E) := by
  classical
  have hfin : {v : HeightOneSpectrum A | T ∈ v.asIdeal}.Finite := by
    have hi : Ideal.span ({T} : Set A) ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hT
    simpa only [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] using Ideal.finite_factors hi
  let bad := hfin.toFinset
  let J := {v // v ∈ bad}
  have hbad' (j : J) : T ∈ j.1.asIdeal := hfin.mem_toFinset.mp j.2
  choose b M hc using fun j : J => exists_uniform_localized_raw_conductor j.1 hdim hg he
    d T H z (hbad j.1 (hbad' j)).1 (hbad' j) hT (hbad j.1 (hbad' j)).2 htrans
  let B := Finset.univ.sup b
  let M₀ := Finset.univ.sup M
  refine ⟨B,M₀,?_⟩
  intro m hm hm₀ hpm N hN E _ _ _ _ _ _ x y hxy hs hgen w hw
  let R := Algebra.adjoin A ({x,y} : Set E)
  let u := algebraMap A E (z^B)*w
  let I := R.toSubmodule.colon {u}
  suffices hi : I = ⊤ by
    have h1 : (1 : A) ∈ I := hi ▸ Submodule.mem_top
    simpa only [one_smul,Subalgebra.mem_toSubmodule] using Submodule.mem_colon_singleton.mp h1
  by_contra hi
  obtain ⟨P,hP,hIP⟩ := I.exists_le_maximal hi
  have : P.IsMaximal := hP
  suffices hden : ∃ a ∉ P, algebraMap A E a * u ∈ R by
    obtain ⟨a,ha,hu⟩ := hden
    exact ha (hIP (Submodule.mem_colon_singleton.mpr (by change a • u ∈ R; simpa only [Algebra.smul_def] using hu)))
  by_cases hP₀ : P = ⊥
  · obtain ⟨a,ha⟩ := denominator_of_mem_localized_raw (O := K) A⁰ x y u (by simp [hgen])
    exact ⟨a,by simp [hP₀,mem_nonZeroDivisors_iff_ne_zero.mp a.2],ha⟩
  let v : HeightOneSpectrum A := ⟨P,inferInstance,hP₀⟩
  let O := ↥(v.valuationSubringAtPrime K)
  let : IsLocalization v.asIdeal.primeCompl O := Localization.subalgebra.isLocalization_ofField K
    v.asIdeal.primeCompl v.asIdeal.primeCompl_le_nonZeroDivisors
  let : Algebra O E := ((algebraMap K E).comp (algebraMap O K)).toAlgebra
  let : IsScalarTower O K E := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower A O E := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A K E,IsScalarTower.algebraMap_apply O K E,
      ← IsScalarTower.algebraMap_apply A O K]
  let Rv := Algebra.adjoin O ({x,y} : Set E)
  have hxyv := hxy.trans (IsScalarTower.algebraMap_apply A O E T)
  have hsv := hs.trans (IsScalarTower.algebraMap_apply A O E H)
  have hul : u ∈ Rv := by
    by_cases hv : T ∈ v.asIdeal
    · let j : J := ⟨v,hfin.mem_toFinset.mpr hv⟩
      let X : Rv := ⟨x,Algebra.subset_adjoin (Set.mem_insert ..)⟩
      let Y : Rv := ⟨y,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
      have hc' := hc j m ((Finset.le_sup (Finset.mem_univ j)).trans hm) hm₀ hpm N hN Rv X Y
        (Subtype.ext hxyv) (Subtype.ext hsv) hgen w hw.tower_top
      have hle : b j ≤ B := Finset.le_sup (Finset.mem_univ j)
      change algebraMap A E (z^B)*w ∈ Rv
      rw [← pow_sub_mul_pow z hle,map_mul,mul_assoc,IsScalarTower.algebraMap_apply A O E,
        IsScalarTower.algebraMap_apply A O E (z ^ b j)]
      exact Rv.mul_mem (Rv.algebraMap_mem _) (by simpa only [map_pow] using hc')
    · let : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
      let : CharP O p := charP_of_injective_algebraMap
        (IsLocalization.injective O v.asIdeal.primeCompl_le_nonZeroDivisors) p
      have hTO : IsUnit (algebraMap A O T) :=
        IsLocalization.map_units O (⟨T,hv⟩ : v.asIdeal.primeCompl)
      have hN₀ : 0 < N := Nat.pos_of_ne_zero fun h => hN (h ▸ dvd_zero _)
      have hu : IsIntegral A u := isIntegral_algebraMap.mul hw
      exact integral_mem_raw_of_unit hm₀ (Nat.mul_pos (pow_pos hp.out.pos d) hN₀) hpm
        ((dvd_pow_self p hd.ne').trans (dvd_mul_right ..)) hTO hxyv hsv hgen u hu.tower_top
  obtain ⟨a,ha⟩ := denominator_of_mem_localized_raw v.asIdeal.primeCompl x y u hul
  exact ⟨a,a.2,ha⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

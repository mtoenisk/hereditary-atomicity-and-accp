import HereditaryAtomicity.PrimeCounterexample.MixedWeightedExcess
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointLocalNorm
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSheetLocalization
import HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation

/-!
# Ordinary divisor bounds on higher-dimensional affine stages

Localizing at each old height-one prime preserves the two ordinary generators.
A reduced pullback there gives a bound on the order of the global integral norm.
Summing the local inequalities bounds the normalized norm degree of the new divisor.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryExcess

open AffinePerfection MixedHeightOne MixedPrincipalSize MixedAffineFormula
open CharTwoCounterexample.SmallDivisorDescent Polynomial
open scoped Polynomial

noncomputable section

attribute [local instance] FractionRing.liftAlgebra

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]

omit [IsDomain A] in
/-- Generators of an affine stage still generate over the localized base. -/
theorem localized_adjoin (P : HeightOnePoint A) (s : Set B) (hs : Algebra.adjoin A s = ⊤) :
    Algebra.adjoin (Base P) (algebraMap B (Stage P B) '' s) = ⊤ := by
  let H := Algebra.adjoin (Base P) (algebraMap B (Stage P B) '' s)
  let i := IsScalarTower.toAlgHom A B (Stage P B)
  have hpre : Algebra.adjoin A s ≤ (H.restrictScalars A).comap i :=
    Algebra.adjoin_le fun z hz => Algebra.subset_adjoin ⟨z, hz, rfl⟩
  rw [hs] at hpre
  have hspan := span_eq_top_localization_localization (Base P) P.1.asIdeal.primeCompl
    (Stage P B) (Submodule.span_univ (R := A) (M := B))
  apply Algebra.toSubmodule_eq_top.mp
  change H.toSubmodule = ⊤
  refine top_unique ?_
  rw [← hspan]
  exact Submodule.span_le.mpr fun _ ⟨z, _, hz⟩ => hz ▸ hpre (show z ∈ (⊤ : Subalgebra A B) from trivial)

variable [IsNoetherianRing A] [IsIntegrallyClosed A] [IsDomain B] [IsIntegrallyClosed B]
    [Module.Finite A B] [FaithfulSMul A B] [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

/-- At a protected hypersurface, the norm of the evaluated polynomial
satisfies the ordinary degree bound, with the order of its local content. -/
theorem local_norm_bound (P : HeightOnePoint A) (x y : B) (e w : A) (F : A[X]) {m n R : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hgen : Algebra.adjoin A ({x, y} : Set B) = ⊤)
    (hxy : x*y = algebraMap A B e) (heq : x^m + y^n + aeval y F = algebraMap A B w)
    (hrad : (P.1.asIdeal.map (algebraMap A B)).IsRadical) {f : A}
    (hf : f ≠ 0) (hR : affineOrder A P f ≤ R) (q : A[X]) (hc : q.coeff 0 ≠ 0)
    (hd : aeval y q ∣ algebraMap A B f) :
    ∃ t : ℝ, t ≤ affineOrder A P q.leadingCoeff ∧
      (affineOrder A P (Algebra.intNorm A B (aeval y q)) : ℝ) -
        Module.finrank (FractionRing A) (FractionRing B) * t ≤
      q.natDegree * (affineOrder A P f : ℝ) + (m : ℝ) * R * ((affineOrder A P (q.coeff 0) : ℝ) - t) := by
  let a := algebraMap A (Base P)
  let b := algebraMap B (Stage P B)
  have ha := IsLocalization.injective (Base P) P.1.asIdeal.primeCompl_le_nonZeroDivisors
  have hq : q ≠ 0 := fun h => hc (by simp [h])
  have hL : q.coeff q.natDegree ≠ 0 := by simpa only [coeff_natDegree] using leadingCoeff_ne_zero.mpr hq
  have heval (g : A[X]) : aeval (b y) (g.map a) = b (aeval y g) := by
    rw [aeval_map_algebraMap]
    exact aeval_algHom_apply (IsScalarTower.toAlgHom A B (Stage P B)) y g
  have hdiv : aeval (b y) (q.map a) ∣ algebraMap (Base P) (Stage P B) (a f) := by
    rw [heval]
    simpa only [a, b, ← IsScalarTower.algebraMap_apply] using map_dvd b hd
  have hgen' : Algebra.adjoin (Base P) ({b x, b y} : Set (Stage P B)) = ⊤ := by
    simpa only [Set.image_insert_eq, Set.image_singleton] using localized_adjoin P _ hgen
  have hxy' : b x * b y = algebraMap (Base P) (Stage P B) (a e) := by
    rw [← map_mul, hxy]
    simp only [a, b, ← IsScalarTower.algebraMap_apply]
  have heq' : b x ^ m + b y ^ n + aeval (b y) (F.map a) = algebraMap (Base P) (Stage P B) (a w) := by
    rw [heval, ← map_pow, ← map_pow, ← map_add, ← map_add, heq]
    simp only [a, b, ← IsScalarTower.algebraMap_apply]
  let : Module.Free (Base P) (Stage P B) := inferInstance
  obtain ⟨c, _, hmin, hmax⟩ := OrdinaryNormExcess.fibre_excess_le (closedPoint P) (b x) (b y)
    (a e) (a w) (F.map a) hm hn hgen' hxy' heq' (IdealEndpointSheetLocalization.localized_radical P B hrad)
    ((map_ne_zero_iff _ ha).mpr hf) (q.map a) (by rw [coeff_map]; exact (map_ne_zero_iff _ ha).mpr hc) hdiv hR
  have hlead := hmin q.natDegree (by rw [coeff_map]; exact (map_ne_zero_iff _ ha).mpr hL)
  rw [coeff_map, coeff_natDegree] at hlead
  have hz := ne_zero_of_dvd_ne_zero ((map_ne_zero_iff (algebraMap A B)
    (FaithfulSMul.algebraMap_injective A B)).mpr hf) hd
  rw [heval, ← globalNorm_order_eq_fibreOrder P B _ hz, IdealEndpointGap.local_finrank_eq_fraction (B := B) P,
    natDegree_map_eq_of_injective ha, coeff_map] at hmax
  unfold affineOrder
  exact ⟨(ord (closedPoint P) c : ℝ), by exact_mod_cast hlead, by exact_mod_cast hmax⟩

variable {ι k : Type*} [Field k] [Finite ι]
    [Algebra (MixedDivisorDegree.Seed ι k) A] [Module.Finite (MixedDivisorDegree.Seed ι k) A]
    [FaithfulSMul (MixedDivisorDegree.Seed ι k) A] [Algebra (MixedDivisorDegree.Seed ι k) B]
    [IsScalarTower (MixedDivisorDegree.Seed ι k) A B] [Module.Finite (MixedDivisorDegree.Seed ι k) B]
    [FaithfulSMul (MixedDivisorDegree.Seed ι k) B]
    [Algebra.IsSeparable (FractionRing (MixedDivisorDegree.Seed ι k)) (FractionRing A)]

/-- Ordinary norm-degree excess for a finite normal stage over an affine
polynomial seed in any finite dimension. The protection assumptions concern
only the old height-one zeros of the dividend. -/
theorem protected_norm_bound (x y : B) (e w : A) (F : A[X]) {m n R : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hgen : Algebra.adjoin A ({x, y} : Set B) = ⊤)
    (hxy : x*y = algebraMap A B e) (heq : x^m + y^n + aeval y F = algebraMap A B w)
    {f : A} (hf : f ≠ 0)
    (hrad : ∀ P : HeightOnePoint A, f ∈ P.1.asIdeal → (P.1.asIdeal.map (algebraMap A B)).IsRadical)
    (hR : ∀ P : HeightOnePoint A, f ∈ P.1.asIdeal → affineOrder A P f ≤ R)
    (q : A[X]) (hc : q.coeff 0 ≠ 0) (hd : aeval y q ∣ algebraMap A B f) :
    ∃ t : ℝ, t ≤ size (ι := ι) (k := k) A q.leadingCoeff ∧
      (Module.finrank (FractionRing A) (FractionRing B) : ℝ) * (size (ι := ι) (k := k) B (aeval y q) - t) ≤
      q.natDegree * size (ι := ι) (k := k) A f + (m : ℝ) * R * (size (ι := ι) (k := k) A (q.coeff 0) - t) := by
  refine MixedWeightedExcess.protected_excess_with_error A B f q.leadingCoeff _ _ hf
    (leadingCoeff_ne_zero.mpr (fun h => hc (by simp [h]))) hc hd q.natDegree ((m : ℝ) * R) (by positivity) ?_
  intro P hP
  exact local_norm_bound P x y e w F hm hn hgen hxy heq (hrad P hP) hf (hR P hP) q hc hd

end
end HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryExcess

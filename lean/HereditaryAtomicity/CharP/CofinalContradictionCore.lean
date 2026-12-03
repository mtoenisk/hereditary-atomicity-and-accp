import HereditaryAtomicity.CharP.CofinalContradictionAlgebra
import HereditaryAtomicity.CharP.CofinalAlgebraUnion
import HereditaryAtomicity.CharP.CofinalComponents
import HereditaryAtomicity.CharP.CofinalLogDerivative
import HereditaryAtomicity.CharP.CofinalLocalDivision

/-!
# The fixed-top contradiction for actual cofinal stages

The ring and component family here are literal source constructions. The
derivation hypotheses are intermediate algebraic interfaces, discharged by
the Euler derivation in the final original-data construction. No condition on
the cardinality of the cofinal family is imposed.
-/

noncomputable section
open scoped BigOperators Topology
namespace HereditaryAtomicity.CharP.Cofinal
open HereditaryAtomicity.DVRBase

universe u
variable {R : Type u} [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R]
    (p : ℕ) [Fact p.Prime] [CharP R p]
    {a : R} (ha : a ≠ 0) {Q : MaximalSpectrum R} {H : ℕ}

namespace ComponentSystem

/-- The fixed top has no atomic factorization in the actual directed union.
Only the explicitly supplied stage action of the actual derivation remains
to be discharged by the canonical Euler construction. -/
theorem top_not_hasAtomicFactorization_of_derivation
    (C : ComponentSystem R a ha Q H) (hH : 0 < H) (haQ : a ∈ Q.asIdeal)
    (hNI : (𝓝[≠] (⟨Q, haQ⟩ : MaximalFiber a)).NeBot)
    (π : R) (hπ : π ≠ 0)
    (δ : Derivation ℤ (sourceRing R p π (C.y C.top) C.y) (FractionRing R))
    (hδcoeff : ∀ c : sourceRing R p π (C.y C.top) C.y,
      (c : R) ∈ coefficientRing R p → δ c = 0)
    (hδstage : ∀ i (b : sourceRing R p π (C.y C.top) C.y),
      (b : R) ∈ stage R p (generator R p π (C.y C.top) (C.y i)) →
      ∃ r : R, δ b = algebraMap R (FractionRing R)
        (generator R p π (C.y C.top) (C.y i) * r))
    (hδtop : δ ⟨generator R p π (C.y C.top) (C.y C.top),
        generator_mem_sourceRing R p π (C.y C.top) C.y C.top⟩ =
      algebraMap R (FractionRing R) (generator R p π (C.y C.top) (C.y C.top))) :
    ¬ Factorization.HasAtomicFactorization
      (⟨generator R p π (C.y C.top) (C.y C.top),
        generator_mem_sourceRing R p π (C.y C.top) C.y C.top⟩ :
        sourceRing R p π (C.y C.top) C.y) := by
  classical
  let K := FractionRing R
  let S := sourceRing R p π (C.y C.top) C.y
  let t : C.Index → R := fun i => generator R p π (C.y C.top) (C.y i)
  let t₀ : S := ⟨t C.top, generator_mem_sourceRing R p π (C.y C.top) C.y C.top⟩
  let : Nonempty C.Index := ⟨C.top⟩
  have hdir := C.directed_divisibility ha hH
  have ht0 : t C.top ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hπ (pow_ne_zero _ (C.y_ne_zero C.top)))
      (pow_ne_zero _ (C.y_ne_zero C.top))
  have htK : algebraMap S K t₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ht0
  have hδbound : ∀ b : S, ∃ r : R, δ b = algebraMap R K (C.y C.top * r) := by
    intro b
    obtain ⟨i, hi⟩ := (mem_sourceRing R p π (C.y C.top) C.y hdir).mp b.property
    obtain ⟨r, hr⟩ := hδstage i b hi
    have hydiv : C.y C.top ∣ t i :=
      dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self _ (Fact.out : p.Prime).ne_zero) π) _
    obtain ⟨v, hv⟩ := hydiv
    refine ⟨v * r, ?_⟩
    rw [hr]
    change algebraMap R K (t i * r) = _
    rw [hv, mul_assoc]
  intro hatomic
  obtain ⟨κ, hκ, f, hprod, hfac⟩ :=
    exists_exact_factorization_of_hasAtomicFactorization hatomic
  let := hκ
  have hprodK : (∏ i, algebraMap S K (f i)) = algebraMap S K t₀ := by
    simpa only [map_prod] using congrArg (algebraMap S K) hprod
  have hf0 : ∀ i, algebraMap S K (f i) ≠ 0 := by
    apply fun h i => (Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ i)
    rwa [hprodK]
  obtain ⟨L, hL⟩ := finite_family_capture R p π (C.y C.top) C.y hdir f
  choose r hr using fun i => hδstage L (f i) (hL i)
  let q := C.ratio ha hH C.top L (C.below_top L)
  have hq : q ∉ Q.asIdeal :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q.asIdeal)
      Q.asIdeal q).mp (C.ratio_isUnit_at_center ha hH C.top L (C.below_top L))
  have htq : t C.top = q ^ p * t L := by
    have hy := (C.ratio_spec ha hH C.top L (C.below_top L)).2.1
    change C.y C.top = C.y L * q at hy
    change generator R p π (C.y C.top) (C.y C.top) = _
    conv_lhs => arg 5; rw [hy]
    simp only [t, generator, mul_pow]
    ring
  let z : κ → K := fun i => logDerivative δ (f i)
  have hzQ : ∀ i, z i ∈ maximalStalk R K Q := by
    intro i
    apply mem_maximalStalk_of_scaled_return Q q
      (r i * ∏ j ∈ Finset.univ.erase i, (f j : R)) p (z i) hq
    simp only [map_pow, map_mul, map_prod]
    apply scaled_log_eq_prod_erase
      (fun j => algebraMap S K (f j)) (fun j => δ (f j))
      (fun j => algebraMap R K (r j)) (algebraMap R K q) (algebraMap R K (t L)) p i
      (hf0 i)
    · rw [hprodK]
      change algebraMap R K (t C.top) = _
      rw [htq, map_mul, map_pow]
    · simpa only [map_mul] using hr i
  have hsum : ∑ i, z i = 1 :=
    sum_logDerivative_eq_one_of_prod δ Finset.univ f t₀ hprod hδtop htK
  obtain ⟨i, _, s, hs, hlocal⟩ := exists_log_unit_neighborhood R K Q Finset.univ z
    (fun i _ => hzQ i) hsum
  obtain ⟨V, Z, e, F, r₀, _, _, hann, _, hF0, hFnu, hyL, hyV, _, _, hsupp, havoid, _⟩ :=
    C.exists_annulus_factor ha hH haQ hNI L s hs
  have htref : t L = F ^ p * (e ^ p * t Z) :=
    generator_refinement R p π (C.y C.top)
      (hyL.trans (mul_comm _ _)) (hyV.trans (mul_comm _ _))
  have hdivderiv : F ^ p ∣ t L * r i := by
    rw [htref, mul_assoc]
    exact dvd_mul_right _ _
  have hmul : algebraMap R K (t L * r i) = z i * algebraMap R K (f i : R) := by
    change algebraMap R K (t L * r i) =
      δ (f i) / algebraMap S K (f i) * algebraMap S K (f i)
    rw [div_mul_cancel₀ _ (hf0 i), hr i]
  have hdiv := pow_dvd_of_maximalStalk_unit_multiplier R K (f i : R) F (t L * r i) p
    (z i) hmul hdivderiv (fun M hFM => by
      obtain ⟨zM, hzM, huM, _⟩ := hlocal M (havoid M hFM).1
      exact ⟨zM, hzM, huM⟩)
  obtain ⟨w, hw⟩ := hdiv
  have hwS : w ∈ S := sourceRing_division R p π (C.y C.top) C.y hF0
    (hyL.trans (mul_comm _ _)) (hyV.trans (mul_comm _ _)) (hL i) hw
  let wS : S := ⟨w, hwS⟩
  let FpS : S := ⟨F ^ p, coefficient_mem_sourceRing R p π (C.y C.top) C.y
    (pow_mem_coefficientRing R p F)⟩
  have hsplit : f i = FpS * wS := Subtype.ext hw
  have hFpnu : ¬ IsUnit FpS := by
    intro hu
    exact hFnu ((isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp (hu.map S.subtype))
  have hwNu : ¬ IsUnit wS := by
    intro huw
    have hFpK : algebraMap S K FpS ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero _ hF0)
    have hlog : z i = δ wS / algebraMap S K wS := by
      change δ (f i) / algebraMap S K (f i) = _
      rw [hsplit]
      exact log_mul_constant δ FpS wS
        (hδcoeff FpS (pow_mem_coefficientRing R p F)) hFpK
    obtain ⟨c, hc⟩ := unit_log_mem_source_principal (R := R) (K := FractionRing R)
      S δ (C.y C.top) hδbound wS huw
    obtain ⟨M, hM⟩ := hann
    have hFM := (hsupp M).mpr hM
    obtain ⟨zM, hzM, huM, _⟩ := hlocal M (havoid M hFM).1
    apply not_isUnit_maximalStalk_of_eq_mul R K M (C.y C.top) c
      (havoid M hFM).2 zM _ huM
    rw [hzM, hlog, ← map_mul]
    exact hc
  rcases hfac i with hu | hi
  · rw [hsplit] at hu
    exact hFpnu (isUnit_of_mul_isUnit_left hu)
  · exact (hi.isUnit_or_isUnit hsplit).elim hFpnu hwNu

end ComponentSystem
end HereditaryAtomicity.CharP.Cofinal

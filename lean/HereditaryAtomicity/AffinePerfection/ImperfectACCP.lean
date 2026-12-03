import HereditaryAtomicity.AffinePerfection.ChartUnitLog
import HereditaryAtomicity.AffinePerfection.LocalizationCoordinates
import HereditaryAtomicity.AffinePerfection.LogProduct
import HereditaryAtomicity.AffinePerfection.SourcePowers
import HereditaryAtomicity.CharP.CofinalDerivationSource

/-!
# ACCP for imperfect fraction fields in affine perfections

The logarithmic derivative obstruction applies inside one coordinate
field. The factors from every retopping are units in one fixed principal
localization. Finite rank of its unit coordinates therefore supplies one
finite set of logarithmic derivatives for all retoppings.
-/

namespace HereditaryAtomicity.AffinePerfection

variable {D : Type*} [CommRing D] [IsDomain D]
variable (k : Type*) [Field k] [Algebra k (FractionRing D)]

/-- Products of two nonzero members of a fixed finite set of fractions
cannot occur in every positive power ideal of a nonunit. -/
private theorem false_of_finite_pairs_in_power_ideals
    (hHA : Factorization.IsHereditarilyAtomic D)
    (htr : 1 < Algebra.trdeg k (FractionRing D)) {a : D} (ha : ¬ IsUnit a)
    (s : Finset (FractionRing D))
    (hpairs : ∀ m : ℕ, ∃ u ∈ s, ∃ v ∈ s, u ≠ 0 ∧ v ≠ 0 ∧
      ∃ w : D, u * v = algebraMap D (FractionRing D) (a ^ (m + 1) * w)) : False := by
  classical
  let t := ((s ×ˢ s).image fun z => z.1 * z.2).erase 0
  obtain ⟨N, hN⟩ := finite_set_eventually_avoids_power_ideals k hHA htr ha t (by simp [t])
  obtain ⟨u, hu, v, hv, hu0, hv0, w, hw⟩ := hpairs N
  have huv : u * v ∈ t := Finset.mem_erase.mpr ⟨mul_ne_zero hu0 hv0,
    Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩⟩
  exact hN (N + 1) (Nat.le_succ N) (u * v) huv w hw.symm

/-- Application to the original top of a strict source. -/
private theorem false_of_finite_pairs_of_strictSource
    (hHA : Factorization.IsHereditarilyAtomic D)
    (htr : 1 < Algebra.trdeg k (FractionRing D))
    (x b : ℕ → D) (hb : ∀ n, ¬ IsUnit (b n)) (hxb : ∀ n, x n = x (n+1) * b n)
    (s : Finset (FractionRing D))
    (hpairs : ∀ m : ℕ, ∃ u ∈ s, ∃ v ∈ s, u ≠ 0 ∧ v ≠ 0 ∧
      ∃ w : D, u * v = algebraMap D (FractionRing D) ((x 0) ^ (m + 1) * w)) : False := by
  apply false_of_finite_pairs_in_power_ideals k hHA htr (a := x 0) _ s hpairs
  exact fun hu => hb 0 (isUnit_of_dvd_unit (sourceChain_ratio_dvd_top x b hxb 0) hu)

open HereditaryAtomicity.CharP HereditaryAtomicity.CharP.Cofinal

variable (p : ℕ) [Fact p.Prime] [CharP D p]

local instance logFractionChar : CharP (FractionRing D) p :=
  IsFractionRing.charP_of_isFractionRing D p

local instance logPrimeAlgebra (A : Type*) [CommRing A] [CharP A p] :
    Algebra (ZMod p) A := ZMod.algebra A p

/-- Logarithmic derivative obstruction in degree greater than one: finite rational coordinates on
each fixed localization, with p-th powers in their common kernel, exclude
every strict principal-ideal chain in a domain with imperfect fraction field. -/
theorem wfDvdMonoid_of_imperfect_of_away_coordinates
    (hHA : Factorization.IsHereditarilyAtomic D)
    (htr : 1 < Algebra.trdeg (ZMod p) (FractionRing D))
    (himp : ¬ Function.Surjective (fun z : FractionRing D => z ^ p))
    (hcoord : ∀ (a : D) (ha : a ≠ 0),
      ∃ (n : ℕ) (C : Additive (Localization.Away a)ˣ →+ (Fin n → ℚ)),
        ∀ u : (Localization.Away a)ˣ, C (.ofMul u) = 0 →
          awayToFractionRing a ha (u : Localization.Away a) ∈ pthPowers (FractionRing D) p) :
    WfDvdMonoid D := by
  classical
  by_contra hfail
  obtain ⟨x, b, hx, hb, hxb⟩ := Factorization.not_wfDvdMonoid_iff_exists_nonunit_chain.mp hfail
  let K := FractionRing D
  let j := algebraMap D K
  obtain ⟨d, hd0, _, hd⟩ := exists_nonzero_dvd_not_mem_pthPowers p (1 : D) one_ne_zero himp
  let h := d * x 0
  have hh : h ≠ 0 := mul_ne_zero hd0 (hx 0)
  let R := Localization.Away h
  let ρ := awayToFractionRing h hh
  let E := coordinateField K p (j d)
  obtain ⟨n, C, hC⟩ := hcoord h hh
  let H := chartUnitLog p (j d) hd ρ
  have hfin : (Set.range H).Finite := finite_range_chartUnitLog_of_coordinates p (j d) hd ρ C hC
  apply false_of_finite_pairs_of_strictSource (ZMod p) hHA htr x b hb hxb hfin.toFinset
  intro m
  let y (i : ℕ) := x 0 ^ m * x i
  have hy (i) : y i ≠ 0 := mul_ne_zero (pow_ne_zero _ (hx 0)) (hx i)
  have hyb (i) : y i = y (i+1) * b i := by
    simpa only [y, mul_assoc] using congrArg (x 0 ^ m * ·) (hxb i)
  have hy0 : y 0 = x 0 ^ (m + 1) := (pow_succ _ _).symm
  obtain ⟨u, v, hu, hv, huE, hvE, hlu, hlv, w, hw⟩ :=
    exists_logDerivative_pair_of_strictSource D p hHA d hd y b hy hb hyb
  have hunitD : IsUnit (algebraMap D R d) :=
    IsLocalization.Away.isUnit_of_dvd h (dvd_mul_right ..)
  have hunitX : IsUnit (algebraMap D R (x 0)) :=
    IsLocalization.Away.isUnit_of_dvd h (dvd_mul_left ..)
  have hunitT : IsUnit (algebraMap D R (d * y 0 ^ (3 * p))) := by
    rw [map_mul, map_pow, hy0, map_pow]
    exact hunitD.mul ((hunitX.pow _).pow _)
  have hmem (a : D) (ha : a ∣ d * y 0 ^ (3*p)) (haE : j a ∈ E) :
      ((eulerDerivation K p (j d) hd ⟨j a, haE⟩ : E) : K) / j a ∈ hfin.toFinset := by
    apply hfin.mem_toFinset.mpr
    obtain ⟨z, hz⟩ := isUnit_of_dvd_unit (map_dvd (algebraMap D R) ha) hunitT
    have hz' : ρ (z : R) = j a := by rw [hz]; exact awayToFractionRing_algebraMap h hh a
    exact eulerLog_mem_range p (j d) hd ρ ⟨j a, haE⟩ z hz'
  refine ⟨_, hmem u hu huE, _, hmem v hv hvE, hlu, hlv, w, ?_⟩
  simpa only [hy0, map_mul] using hw

end HereditaryAtomicity.AffinePerfection

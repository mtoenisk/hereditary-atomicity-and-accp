import HereditaryAtomicity.CharP.SeparableLevels
import HereditaryAtomicity.CharP.FunctionFieldPoleExistence
import HereditaryAtomicity.PrimeCounterexample.ReturnConsequences
import HereditaryAtomicity.PrimeCounterexample.RootDepth
import Factorization.WeakACCP

/-!
# Normal subrings of the one-dimensional towers

In an imperfect function field of transcendence degree one, every purely
inseparable subfield over which elements return by Frobenius is the image
of a single iterate of Frobenius. A primitive coordinate separates the
function field over the prime field. Normality then identifies the corresponding
subring inside the domain. This gives the classification of integrally closed subrings.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open HereditaryAtomicity.CharP
open scoped WithZero

/-- An imperfect one-variable field admits only the usual Frobenius levels
as purely inseparable subfields. The least return exponent of any primitive
coordinate determines the level, even for an infinite algebraic tower. -/
theorem subfield_eq_frobenius_range_of_curve_return (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    (htr : Algebra.trdeg (ZMod p) K = 1) (himp : ∃ t : K, t ∉ pthPowers K p)
    (L : Subfield K) (hreturn : ∀ x : K, ∃ n : ℕ, x ^ (p ^ n) ∈ L) :
    ∃ b : ℕ, L = (iterateFrobenius K p b).fieldRange := by
  classical
  let P (n : ℕ) := ∃ t : K, t ∉ pthPowers K p ∧ t ^ (p ^ n) ∈ L
  have existsLevel : ∃ n, P n := by
    obtain ⟨t, ht⟩ := himp
    obtain ⟨n, hn⟩ := hreturn t
    exact ⟨n, t, ht, hn⟩
  let b := Nat.find existsLevel
  obtain ⟨t, ht, htL⟩ := Nat.find_spec existsLevel
  refine ⟨b, le_antisymm ?_ ?_⟩
  · intro x hx
    have roots (s : ℕ) (hs : s ≤ b) : ∃ y : K, y ^ (p ^ s) = x := by
      induction s with
      | zero => exact ⟨x, by simp⟩
      | succ s ih =>
        obtain ⟨y, hy⟩ := ih (Nat.le_of_succ_le hs)
        have hyP : y ∈ pthPowers K p := by
          by_contra h
          exact Nat.find_min existsLevel (Nat.lt_of_succ_le hs) ⟨y, h, hy ▸ hx⟩
        obtain ⟨w, hw⟩ := (mem_pthPowers K p y).mp hyP
        exact ⟨w, by rw [pow_succ', pow_mul, hw, hy]⟩
    exact roots b le_rfl
  · let U := L.comap (iterateFrobenius K p b)
    let W := IntermediateField.adjoin (ZMod p) ({t} : Set K)
    have hWU : W.toSubfield ≤ U := by
      apply IntermediateField.adjoin_le_subfield
      · rintro _ ⟨c, rfl⟩
        rw [← ZMod.natCast_zmod_val c, map_natCast]
        exact natCast_mem U _
      · rintro x (rfl : x = t)
        exact htL
    let : Algebra W U := (Subsemiring.inclusion hWU).toAlgebra
    let : IsScalarTower W U K := IsScalarTower.of_algebraMap_eq (congrFun rfl)
    let : Algebra.IsSeparable W K :=
      isSeparable_adjoin_of_trdeg_one (ZMod p) K p Fact.out htr ht
    let : Algebra.IsSeparable U K := Algebra.isSeparable_tower_top_of_isSeparable W U K
    let : IsPurelyInseparable U K := by
      apply (isPurelyInseparable_iff_pow_mem U p).mpr
      intro x
      obtain ⟨n, hn⟩ := hreturn x
      exact ⟨n, ⟨_, L.pow_mem hn (p ^ b)⟩, rfl⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable U K x
    exact hu ▸ u.property

/-- Every nonconstant on a finite curve stage has a maximal p-height in the
whole separable tower. A pole bounds its stage height, and separability
forces every later purely inseparable root back into the same stage. -/
theorem finite_pheight_of_transcendental_at_separable_stage (p : ℕ) [hp : Fact p.Prime]
    {k F K : Type*} [Field k] [PerfectField k] [Field F] [Field K]
    [Algebra k F] [Algebra.EssFiniteType k F] [CharP F p] [Algebra F K] [Algebra.IsSeparable F K]
    (htr : Algebra.trdeg k F = 1) {z : F} (hz : Transcendental k z) :
    ∃ (r : ℕ) (w : K), w ^ (p ^ r) = algebraMap F K z ∧ (∀ y : K, y ^ p ≠ w) ∧
      ∀ (s : ℕ) (y : K), y ^ (p ^ s) = algebraMap F K z → s ≤ r := by
  obtain ⟨P, hP⟩ := FunctionField.exists_place_pole_of_transcendental k F htr hz
  have hlog : 0 < WithZero.log (P.valuation z) :=
    WithZero.lt_log_of_exp_lt (by simpa using hP)
  obtain ⟨r, u, hu, hn, hmax⟩ := exists_maximal_power_root p hp.out.one_lt P.valuation z hlog
  refine ⟨r, algebraMap F K u, (map_pow _ _ _).symm.trans (congrArg (algebraMap F K) hu),
    primitive_algebraMap_of_isSeparable p F K hn, ?_⟩
  intro s y hy
  have hmem : y ∈ perfectClosure F K :=
    (mem_perfectClosure_iff_pow_mem p).mpr ⟨s, z, hy.symm⟩
  rw [perfectClosure.eq_bot_of_isSeparable, IntermediateField.mem_bot] at hmem
  obtain ⟨a, rfl⟩ := hmem
  exact hmax s a ((algebraMap F K).injective (by simpa only [map_pow] using hy))

/-- A single finite-stage pole supplies a primitive coordinate even after an
infinite separable field extension. -/
theorem exists_primitive_of_separable_stage_pole (p : ℕ) [hp : Fact p.Prime]
    {F K : Type*} [Field F] [Field K] [CharP F p] [CharP K p]
    [Algebra F K] [Algebra.IsSeparable F K] (v : Valuation F ℤᵐ⁰) (z : F)
    (hz : 0 < WithZero.log (v z)) : ∃ w : K, w ∉ pthPowers K p := by
  obtain ⟨_, x, _, hx, _⟩ := exists_maximal_power_root p hp.out.one_lt v z hz
  refine ⟨algebraMap F K x, ?_⟩
  rintro ⟨y, hy⟩
  exact primitive_algebraMap_of_isSeparable p F K hx y hy

section Domains

variable {D : Type*} [CommRing D] [IsDomain D]

attribute [local instance] FractionRing.liftAlgebra

/-- Normality pulls the fraction field of a returning subring back to the
subring itself. -/
theorem mem_normal_subring_iff_mem_fraction_image (p : ℕ) [hp : Fact p.Prime]
    (T : Subring D) [IsIntegrallyClosed T] (hreturn : ∀ x : D, ∃ n : ℕ, x ^ (p ^ n) ∈ T)
    (x : D) : x ∈ T ↔ algebraMap D (FractionRing D) x ∈
      (algebraMap (FractionRing T) (FractionRing D)).fieldRange := by
  let K := FractionRing D
  let E := FractionRing T
  let j := algebraMap E K
  constructor
  · intro hx
    exact ⟨algebraMap T E ⟨x, hx⟩, (IsScalarTower.algebraMap_apply T E K _).symm⟩
  · rintro ⟨v, hv⟩
    obtain ⟨n, hn⟩ := hreturn x
    let a : T := ⟨x ^ (p ^ n), hn⟩
    have hpow : v ^ (p ^ n) = algebraMap T E a := j.injective (by
      rw [map_pow, ← IsScalarTower.algebraMap_apply T E K]
      change (algebraMap E K v) ^ (p ^ n) = algebraMap D K (x ^ (p ^ n))
      rw [hv, map_pow])
    have hi : IsIntegral T (v ^ (p ^ n)) := hpow ▸ isIntegral_algebraMap
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
      (pow_pos hp.out.pos n) hi
    have hcx : (c : D) = x := (IsFractionRing.injective D K) (calc
      algebraMap D K (c : D) = j (algebraMap T E c) := IsScalarTower.algebraMap_apply T E K c
      _ = algebraMap D K x := (congrArg j hc).trans hv)
    exact hcx ▸ c.property

/-- A field-level Frobenius root of an element of a normal domain lies in
that domain. -/
theorem mem_frobenius_range_iff_mem_fraction_range (p : ℕ) [hp : Fact p.Prime]
    [CharP D p] [IsIntegrallyClosed D] (b : ℕ) (x : D) :
    x ∈ (iterateFrobenius D p b).range ↔ algebraMap D (FractionRing D) x ∈
      (iterateFrobenius (FractionRing D) p b).fieldRange := by
  let K := FractionRing D
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨algebraMap D K y, (map_pow _ _ _).symm⟩
  · rintro ⟨v, hv⟩
    have hpow : v ^ (p ^ b) = algebraMap D K x := hv
    have hi : IsIntegral D (v ^ (p ^ b)) := hpow ▸ isIntegral_algebraMap
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
      (pow_pos hp.out.pos b) hi
    refine ⟨c, (IsFractionRing.injective D K) ?_⟩
    change algebraMap D K (c ^ (p ^ b)) = _
    rw [map_pow, hc, hpow]

/-- Classification of normal subrings with elementwise Frobenius return. -/
theorem normal_subring_eq_frobenius_range (p : ℕ) [Fact p.Prime] [CharP D p]
    [IsIntegrallyClosed D] [Algebra (ZMod p) (FractionRing D)]
    (htr : Algebra.trdeg (ZMod p) (FractionRing D) = 1)
    (himp : ∃ t : FractionRing D, t ∉ pthPowers (FractionRing D) p)
    (T : Subring D) [IsIntegrallyClosed T] (hreturn : ∀ x : D, ∃ n : ℕ, x ^ (p ^ n) ∈ T) :
    ∃ b : ℕ, T = (iterateFrobenius D p b).range := by
  let K := FractionRing D
  let E := FractionRing T
  let L := (algebraMap E K).fieldRange
  have : IsPurelyInseparable E K := isPurelyInseparable_fractionRing_of_elementwise_return T hreturn
  let : CharP T p := T.subtype.charP Subtype.val_injective p
  let : CharP E p := IsFractionRing.charP_of_isFractionRing T p
  obtain ⟨b, hb⟩ := subfield_eq_frobenius_range_of_curve_return p htr himp L
    ((isPurelyInseparable_iff_pow_mem E p).mp inferInstance)
  refine ⟨b, Subring.ext fun x => ?_⟩
  rw [mem_normal_subring_iff_mem_fraction_image p T hreturn x,
    mem_frobenius_range_iff_mem_fraction_range p b x]
  exact SetLike.ext_iff.mp hb _

/-- Every normal subring is weak-ACCP once the one-endpoint tower is weak-ACCP
and its non-ACCP subrings have elementwise Frobenius return. -/
theorem normal_subring_weakACCP_of_curve_return (p : ℕ) [Fact p.Prime] [CharP D p]
    [IsIntegrallyClosed D] [Algebra (ZMod p) (FractionRing D)]
    (htr : Algebra.trdeg (ZMod p) (FractionRing D) = 1)
    (himp : ∃ t : FractionRing D, t ∉ pthPowers (FractionRing D) p)
    (hweak : Factorization.IsWeakACCP D)
    (hreturn : ∀ T : Subring D, ¬ WfDvdMonoid T → ∀ x : D, ∃ n : ℕ, x ^ (p ^ n) ∈ T)
    (T : Subring D) [IsIntegrallyClosed T] : Factorization.IsWeakACCP T := by
  by_cases hacc : WfDvdMonoid T
  · exact Factorization.isWeakACCP_of_wfDvdMonoid hacc
  · obtain ⟨b, hb⟩ := normal_subring_eq_frobenius_range p htr himp T (hreturn T hacc)
    subst T
    let f := iterateFrobenius D p b
    exact hweak.of_ringEquiv (RingEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ he => (iterateFrobenius_inj D p b) (congrArg Subtype.val he),
        f.rangeRestrict_surjective⟩).symm

/-- Classification of integrally closed subrings for a tower with fraction field separably algebraic
over the rational seed. The rational point at infinity supplies the primitive
coordinate, and the seed supplies transcendence degree one. -/
theorem normal_subrings_of_separable_rational_tower (p : ℕ) [Fact p.Prime] [CharP D p]
    [IsIntegrallyClosed D] [Algebra (ZMod p) (FractionRing D)]
    [Algebra (RatFunc (ZMod p)) (FractionRing D)]
    [Algebra.IsSeparable (RatFunc (ZMod p)) (FractionRing D)]
    (hweak : Factorization.IsWeakACCP D)
    (hreturn : ∀ T : Subring D, ¬ WfDvdMonoid T → ∀ x : D, ∃ n : ℕ, x ^ (p ^ n) ∈ T)
    (T : Subring D) [IsIntegrallyClosed T] :
    Factorization.IsWeakACCP T ∧ (¬ WfDvdMonoid T →
      ∃ b : ℕ, T = (iterateFrobenius D p b).range) := by
  classical
  let k := ZMod p
  let S := Polynomial k
  let E := RatFunc k
  let K := FractionRing D
  let : Algebra S K := ((algebraMap E K).comp (algebraMap S E)).toAlgebra
  let : IsScalarTower S E K := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  let : IsScalarTower k S K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let : Algebra.IsAlgebraic S K := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic E K)
  let : FaithfulSMul S K := (faithfulSMul_iff_algebraMap_injective S K).mpr
    ((algebraMap E K).injective.comp (IsFractionRing.injective S E))
  have htr : Algebra.trdeg k K = 1 := by
    have hb := (IsTranscendenceBasis.polynomial Unit k).algebraMap_comp (A := K)
    simpa using hb.lift_cardinalMk_eq_trdeg.symm
  have himp : ∃ t : K, t ∉ pthPowers K p := by
    apply exists_primitive_of_separable_stage_pole p (F := E) (RatFunc.inftyValuation k) RatFunc.X
    rw [RatFunc.inftyValuation.X, WithZero.log_exp]
    decide
  exact ⟨normal_subring_weakACCP_of_curve_return p htr himp hweak hreturn T,
    fun hbad => normal_subring_eq_frobenius_range p htr himp T (hreturn T hbad)⟩

end Domains

end HereditaryAtomicity.PrimeCounterexample

import HereditaryAtomicity.PrimeCounterexample.StrictChainPair
import HereditaryAtomicity.AffinePerfection.PerfectRatioField
import HereditaryAtomicity.AffinePerfection.RatioCountability
import HereditaryAtomicity.DVRBase.SemilocalTheorem
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PowerBasis

/-!
# Non-ACCP subrings in proper fraction subfields

The proper-subfield argument applies the strict-chain pair construction over any non-ACCP
subring whose fraction field is a proper subfield of the ambient fraction
field. A transcendental coordinate or a denominator-scaled algebraic
coordinate provides the required coefficient functional.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample
open Polynomial

section ScaledCoordinate

variable {A D F K : Type*} [CommRing A] [IsDomain A] [CommRing D]
  [Field F] [Field K] [Algebra A D] [Algebra D K] [Algebra A F] [Algebra F K] [Algebra A K]
  [IsFractionRing A F] [IsFractionRing D K] [IsScalarTower A F K] [IsScalarTower A D K]

/-- Scaling an algebraic element by a common denominator gives a monic
relation over the source of the original field degree. Its lower powers are
independent over the source, even for a nonnormal source domain. -/
theorem exists_scaled_monic_coordinate (x : D) (hx : IsIntegral F (algebraMap D K x))
    (hout : algebraMap D K x ∉ (algebraMap F K).range) :
    ∃ s : A, s ≠ 0 ∧ ∃ f : A[X], f.Monic ∧
      f.map (algebraMap A F) = minpoly F (algebraMap D K (s • x)) ∧
      f.natDegree = (minpoly F (algebraMap D K x)).natDegree ∧
      1 < f.natDegree ∧ aeval (s • x) f = 0 ∧
      algebraMap D K (s • x) ∉ (algebraMap F K).range ∧
      LinearIndependent A (fun i : Fin f.natDegree => (s • x) ^ (i : ℕ)) := by
  let q := minpoly F (algebraMap D K x)
  have hq : q.Monic := minpoly.monic hx
  let s := IsLocalization.commonDenom (nonZeroDivisors A) q.support q.coeff
  have hs : (s : A) ≠ 0 := nonZeroDivisors.ne_zero s.property
  have hsF : algebraMap A F (s : A) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A F)).2 hs
  have hscaled : algebraMap D K ((s : A) • x) =
      algebraMap A F (s : A) • algebraMap D K x := by
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply A D K,
      ← IsScalarTower.algebraMap_apply A F K]
  have hcoeff : q.leadingCoeff ∈ (algebraMap A F).range := hq.leadingCoeff ▸ one_mem _
  obtain ⟨f, hf, hdeg, hm⟩ := lifts_and_natDegree_eq_and_monic
    (IsLocalization.scaleRoots_commonDenom_mem_lifts (nonZeroDivisors A) q hcoeff)
    ((monic_scaleRoots_iff _).mpr hq)
  have hmin : f.map (algebraMap A F) = minpoly F (algebraMap D K ((s : A) • x)) := by
    rw [hscaled, IsIntegrallyClosed.minpoly_smul hsF hx]
    exact hf
  have hdeg' : f.natDegree = q.natDegree := hdeg.trans (natDegree_scaleRoots _ _)
  have hn : 1 < f.natDegree := hdeg' ▸ (minpoly.two_le_natDegree_iff hx).mpr hout
  have ht : IsIntegral F (algebraMap D K ((s : A) • x)) := hscaled ▸ hx.smul _
  have hdeg_t : (minpoly F (algebraMap D K ((s : A) • x))).natDegree = f.natDegree := by
    rw [← hmin, hm.natDegree_map]
  refine ⟨s, hs, f, hm, hmin, hdeg', hn, ?_, ?_, ?_⟩
  · apply IsFractionRing.injective D K
    have he := minpoly.aeval F (algebraMap D K ((s : A) • x))
    rw [← hmin, aeval_map_algebraMap] at he
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact he
  · apply (minpoly.two_le_natDegree_iff ht).mp
    rwa [hdeg_t]
  · have hlin := linearIndependent_pow (K := F) (algebraMap D K ((s : A) • x))
    rw [hdeg_t] at hlin
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hh : ∑ j : Fin f.natDegree, algebraMap A F (c j) •
        algebraMap D K ((s : A) • x) ^ (j : ℕ) = 0 := by
      simpa only [Algebra.smul_def, map_sum, map_mul, map_pow, map_zero,
        ← IsScalarTower.algebraMap_apply A D K, ← IsScalarTower.algebraMap_apply A F K]
        using congrArg (algebraMap D K) hc
    exact (IsFractionRing.injective A F)
      ((Fintype.linearIndependent_iff.mp hlin (fun j => algebraMap A F (c j)) hh i).trans
        (map_zero _).symm)

end ScaledCoordinate

open Factorization

section Coordinate

variable {D : Type*} [CommRing D] [IsDomain D] (A : Subring D)

omit [IsDomain D] in
/-- On a transcendental coordinate, the linear coefficient of the unique
polynomial representative gives the coefficient functional. -/
theorem exists_linearCoefficient_of_transcendental (t : D) (ht : Transcendental A t) :
    ∃ coeff : (Algebra.adjoin A ({t} : Set D)) →ₗ[A] A, coeff 1 = 0 ∧
      coeff ⟨t, Algebra.self_mem_adjoin_singleton A t⟩ = 1 := by
  let eqv := Polynomial.algEquivOfTranscendental A t ht
  refine ⟨(Polynomial.lcoeff A 1).comp eqv.symm.toLinearMap, ?_, ?_⟩
  · simp [eqv, Polynomial.coeff_one]
  · simp [eqv]

/-- One independent linear coordinate outside a non-ACCP subring suffices
to construct a bad pair in the ambient domain. -/
theorem exists_bad_subring_of_linearCoefficient (hchain : ¬ WfDvdMonoid A)
    (t : D) (coeff : (Algebra.adjoin A ({t} : Set D)) →ₗ[A] A)
    (h1 : coeff 1 = 0) (ht : coeff ⟨t, Algebra.self_mem_adjoin_singleton A t⟩ = 1) :
    ∃ (S : Subring D) (x y : S), BadResidualPair x y := by
  classical
  obtain ⟨a, b, ha, hb, hstep⟩ := not_wfDvdMonoid_iff_exists_nonunit_chain.mp hchain
  let C := Algebra.adjoin A ({t} : Set D)
  let tC : C := ⟨t, Algebra.self_mem_adjoin_singleton A t⟩
  have ht0 : tC ≠ 0 := by
    intro h
    have hv : coeff tC = 1 := ht
    exact zero_ne_one (by simpa only [h, map_zero] using hv : (0 : A) = 1)
  have hd (i : ℕ) : a (i+1) ∣ a i := ⟨b i, hstep i⟩
  have ha0 : algebraMap A C (a 0) ≠ 0 := fun h =>
    ha 0 (Subtype.ext (congrArg (fun c : C => (c : D)) h))
  have hnu (i : ℕ) : ¬ IsUnit (algebraMap A C (b i)) := by
    intro hunit
    obtain ⟨v, hv⟩ := hunit.exists_right_inv
    have heq : b i • (v * tC) = tC := by rw [Algebra.smul_def, ← mul_assoc, hv, one_mul]
    have hcoeff := congrArg coeff heq
    rw [map_smul, ht] at hcoeff
    exact hb i (.of_mul_eq_one (coeff (v * tC)) hcoeff)
  obtain ⟨x, y, _, _, hbad⟩ := exists_bad_pair_of_mul_detects_endpoint (hd := hd)
    b hstep ha0 hnu tC ht0 (fun _ => exists_endpoint_dvd_of_mul_mem coeff h1 ht)
  let S := strictChainSubring (C := C) a hd
  let eqv := S.equivMapOfInjective C.val.toRingHom Subtype.val_injective
  exact ⟨_, eqv x, eqv y, hbad.map_equiv eqv⟩

end Coordinate

section ProperSubfield

variable {D F K : Type*} [CommRing D] [IsDomain D] (A : Subring D) [Field F] [Field K]
    [Algebra D K] [IsFractionRing D K] [Algebra A F] [IsFractionRing A F]
    [Algebra F K] [Algebra A K] [IsScalarTower A F K] [IsScalarTower A D K]

/-- A non-ACCP subring with a proper fraction
subfield gives a further subring of the ambient domain with a bad pair. -/
theorem exists_bad_subring_of_proper_fraction (hproper : ¬ Function.Surjective (algebraMap F K))
    (hchain : ¬ WfDvdMonoid A) : ∃ (S : Subring D) (x y : S), BadResidualPair x y := by
  obtain ⟨x, hx⟩ : ∃ x : D, algebraMap D K x ∉ (algebraMap F K).range := by
    by_contra! hall
    apply hproper
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective D z
    obtain ⟨u, hu⟩ := hall a
    obtain ⟨v, hv⟩ := hall b
    exact ⟨u/v, by rw [map_div₀, hu, hv]⟩
  by_cases h : IsIntegral F (algebraMap D K x)
  · obtain ⟨s, _, f, hf, _, _, hn, heq, _, hlin⟩ :=
      exists_scaled_monic_coordinate (A := A) x h hx
    obtain ⟨coeff, h1, ht⟩ := exists_linearCoefficient_of_monic (s • x) f hf hn heq hlin
    exact exists_bad_subring_of_linearCoefficient A hchain (s • x) coeff h1 ht
  · have hxtrans : Transcendental A x := by
      intro hxalg
      apply h
      have hx' : IsAlgebraic A (algebraMap D K x) :=
        hxalg.algHom (IsScalarTower.toAlgHom A D K)
      exact (hx'.extendScalars (IsFractionRing.injective A F)).isIntegral
    obtain ⟨coeff, h1, ht⟩ := exists_linearCoefficient_of_transcendental A x hxtrans
    exact exists_bad_subring_of_linearCoefficient A hchain x coeff h1 ht

end ProperSubfield

section FractionObstruction

variable {D K : Type*} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
attribute [local instance] FractionRing.liftAlgebra

/-- The ambient fraction field is a fraction ring of every non-ACCP subring
of a hereditarily strongly atomic domain. -/
theorem isFractionRing_of_nonACCP
    (hD : IsHereditarilyStronglyAtomic D) (A : Subring D) (hA : ¬ WfDvdMonoid A) :
    IsFractionRing A K := by
  have hsurj : Function.Surjective (algebraMap (FractionRing A) K) := by
    by_contra hprop
    obtain ⟨S, x, y, hbad⟩ := exists_bad_subring_of_proper_fraction A hprop hA
    exact hbad.not_stronglyAtomic (hD S)
  let f := IsScalarTower.toAlgHom A (FractionRing A) K
  exact IsFractionRing.of_algEquiv (AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩)

/-- In characteristic p, an imperfect ambient fraction field forces hereditary
ACCP under hereditary strong atomicity. -/
theorem isHereditarilyACCP_of_imperfect {p : ℕ} [Fact p.Prime] [CharP D p] [CharP K p]
    (hD : IsHereditarilyStronglyAtomic D) (hK : ¬ PerfectRing K p) :
    IsHereditarilyACCP D := by
  intro A
  by_contra hA
  let : IsFractionRing A K := isFractionRing_of_nonACCP hD A hA
  let : CharP A p := A.subtype.charP Subtype.val_injective p
  obtain ⟨a, b, ha, hb, hstep⟩ := not_wfDvdMonoid_iff_exists_nonunit_chain.mp hA
  obtain ⟨_, S, x, y, _, _, _, hbad⟩ := exists_bad_pair_of_imperfect_chain hK a b ha hb hstep
  let e := S.equivMapOfInjective A.subtype Subtype.val_injective
  exact (hbad.map_equiv e).not_stronglyAtomic (hD (S.map A.subtype))

omit [Field K] [Algebra D K] [IsFractionRing D K] in
/-- Specialization to the canonical fraction field, with its localization
algebra structure over a subring. -/
theorem canonicalFractionRing_of_nonACCP (hD : IsHereditarilyStronglyAtomic D)
    (A : Subring D) (hA : ¬ WfDvdMonoid A) : IsFractionRing A (FractionRing D) := by
  have h := isFractionRing_of_nonACCP (K := FractionRing D) hD A hA
  have e : (Algebra.ofSubsemiring (A := FractionRing D) A) =
      (inferInstance : Algebra A (FractionRing D)) := Algebra.algebra_ext _ _ fun _ => rfl
  rwa [e] at h

end FractionObstruction

section RatioFields
open AffinePerfection


variable {D : Type*} [CommRing D] [IsDomain D]

/-- A top algebraic over the ratio field divides a nonzero element of its intersection
with the source. This permits retopping over the prime ring in every characteristic. -/
theorem exists_retop_in_ratioSubring (b : ℕ → D) {x : D} (hx : x ≠ 0)
    (halg : IsAlgebraic (ratioField b) (algebraMap D (FractionRing D) x)) :
    ∃ c : D, c ≠ 0 ∧ c * x ∈ ratioSubring b := by
  let A := ratioSubring b
  let L := ratioField b
  let : Algebra A L := (ratioSubringMap b).toAlgebra
  let : IsFractionRing A L := IsFractionRing.of_algEquiv
    { __ := ratioSubringFractionEquiv b
      commutes' := ratioSubringFractionEquiv_algebraMap b }
  let : IsScalarTower A L (FractionRing D) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hxA : IsAlgebraic A x :=
    (isAlgebraic_algebraMap_iff (R := A) (IsFractionRing.injective D (FractionRing D))).mp
      ((IsFractionRing.isAlgebraic_iff A L (FractionRing D)).mpr halg)
  obtain ⟨a, ha, c, h⟩ := hxA.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hx)
  change (a : D) = x * c at h
  refine ⟨c, ?_, ?_⟩
  · rintro rfl
    exact ha (Subtype.ext (by simpa using h))
  · rw [mul_comm, ← h]
    exact a.property

/-- Every strict source in a hereditary atomic domain has a strict source in the
intersection with its ratio field, in arbitrary characteristic. -/
theorem not_wfDvdMonoid_ratioSubring (hHA : IsHereditarilyAtomic D)
    (x b : ℕ → D) (hx : ∀ n, x n ≠ 0) (hb : ∀ n, ¬ IsUnit (b n))
    (hxb : ∀ n, x n = x (n + 1) * b n) : ¬ WfDvdMonoid (ratioSubring b) := by
  let K := FractionRing D
  let j := algebraMap D K
  have ht := isAlgebraic_endpoint_of_strictSource D (ratioField b) x b hHA hx hb hxb
    (ratio_mem_ratioField b)
  obtain ⟨c, hc, htop⟩ := exists_retop_in_ratioSubring b (hx 0) ht
  have hy (n : ℕ) : c * x n ∈ ratioSubring b := by
    induction n with
    | zero => exact htop
    | succ n ih =>
      have hbn : b n ≠ 0 := fun h => hx n (by rw [hxb n, h, mul_zero])
      have hjbn : j (b n) ≠ 0 := fun h =>
        hbn ((IsFractionRing.injective D K) (h.trans j.map_zero.symm))
      change j (c * x (n + 1)) ∈ ratioField b
      have heq : j (c * x (n + 1)) = j (c * x n) / j (b n) := by
        apply (eq_div_iff hjbn).mpr
        rw [← map_mul, mul_assoc, ← hxb]
      rw [heq]
      exact (ratioField b).div_mem ih (ratio_mem_ratioField b n)
  let y (n : ℕ) : ratioSubring b := ⟨c * x n, hy n⟩
  let r (n : ℕ) : ratioSubring b := ⟨b n, ratio_mem_ratioField b n⟩
  apply not_wfDvdMonoid_iff_exists_nonunit_chain.mpr
  refine ⟨y, r, fun n heq => mul_ne_zero hc (hx n) (congrArg Subtype.val heq),
    fun n hu => hb n (hu.map (ratioSubring b).subtype), fun n => Subtype.ext ?_⟩
  change c * x n = c * x (n + 1) * b n
  rw [hxb n, mul_assoc]

/-- The ratios at any infinite set of indices generate the
whole fraction field in a hereditarily strongly atomic domain. -/
theorem ratioField_eq_top_of_infinite_set (hD : IsHereditarilyStronglyAtomic D)
    (x b : ℕ → D) (hx : ∀ n, x n ≠ 0) (hb : ∀ n, ¬ IsUnit (b n))
    (hxb : ∀ n, x n = x (n + 1) * b n) (I : Set ℕ) (hI : I.Infinite) :
    Subfield.closure ((fun n => algebraMap D (FractionRing D) (b n)) '' I) = ⊤ := by
  classical
  let f := Nat.nth (· ∈ I)
  let r := b ∘ f
  obtain ⟨y, _, hy, hyr⟩ := exists_sourceChain_ratio_subsequence x b hx hxb f
    (Nat.nth_strictMono hI)
  have hHA : IsHereditarilyAtomic D := fun A => (hD A).1
  have hn := not_wfDvdMonoid_ratioSubring hHA y r hy (fun n => hb (f n)) hyr
  have : IsFractionRing (ratioSubring r) (FractionRing D) :=
    canonicalFractionRing_of_nonACCP hD _ hn
  have hfield : ratioField r =
      Subfield.closure ((fun n => algebraMap D (FractionRing D) (b n)) '' I) := by
    unfold ratioField
    congr 1
    change Set.range ((fun n => algebraMap D (FractionRing D) (b n)) ∘ f) = _
    rw [Set.range_comp, show Set.range f = I from Nat.range_nth_of_infinite hI]
  rw [← hfield, eq_top_iff]
  intro z _
  obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (ratioSubring r) z
  exact (ratioField r).div_mem u.property v.property

end RatioFields

/-- A non-ACCP subring would have both a countable fraction field (by HA)
and the full fraction field of the uncountable ambient domain. -/
theorem isHereditarilyACCP_of_uncountable {D : Type*} [CommRing D] [IsDomain D] [Uncountable D]
    (hD : IsHereditarilyStronglyAtomic D) :
    IsHereditarilyACCP D := by
  intro A
  by_contra hn
  have hHA : IsHereditarilyAtomic D := fun T => (hD T).1
  let : Countable (FractionRing A) :=
    countable_fractionRing_of_hereditarilyAtomic_not_wfDvdMonoid (hHA.subring A) hn
  let : IsFractionRing A (FractionRing D) :=
    canonicalFractionRing_of_nonACCP hD A hn
  let e := IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) (FractionRing D)
  let : Countable (FractionRing D) := e.surjective.countable
  exact not_countable (IsFractionRing.injective D (FractionRing D)).countable

/-- Surjectivity of an exponent greater than one makes every irreducible
impossible; in an atomic domain the only remaining nonzero elements are units. -/
theorem isField_of_atomic_of_surjective_pow {D : Type*} [CommRing D] [IsDomain D]
    (hD : IsAtomicDomain D) {p : ℕ} (hp : p ≠ 1) (hpow : Function.Surjective (fun x : D => x ^ p)) :
    IsField D := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  intro a ha
  obtain ⟨s, hs, hprod⟩ := hD a ha
  have hzero : s = 0 := Multiset.eq_zero_of_forall_notMem fun b hb => by
    obtain ⟨z, hz⟩ := hpow b
    change z ^ p = b at hz
    exact (not_irreducible_pow hp) (hz.symm ▸ hs b hb)
  exact (hprod.isUnit_iff.mp (by simp [hzero])).exists_right_inv

/-- Root closure in the fraction field suffices for the positive-characteristic
hereditary ACCP conclusion, including when the fraction field is perfect. -/
theorem isHereditarilyACCP_of_pRootClosed {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hD : IsHereditarilyStronglyAtomic D)
    (hroot : ∀ z : K, z ^ p ∈ (algebraMap D K).range → z ∈ (algebraMap D K).range) :
    IsHereditarilyACCP D := by
  by_cases hK : PerfectRing K p
  · let := hK
    have hHA : IsHereditarilyAtomic D := fun A => (hD A).1
    have hfield := isField_of_atomic_of_surjective_pow hHA.isAtomicDomain (Fact.out : p.Prime).ne_one
      (fun d => by
        obtain ⟨z, hz⟩ := surjective_frobenius K p (algebraMap D K d)
        obtain ⟨x, hxeq⟩ := hroot z ⟨d, hz.symm⟩
        exact ⟨x, (IsFractionRing.injective D K) ((map_pow _ _ _).trans (hxeq ▸ hz))⟩)
    let := hfield.toField
    exact DVRBase.semilocal_ha_hereditarilyACCP hHA
  · let : CharP D p := (algebraMap D K).charP (IsFractionRing.injective D K) p
    exact isHereditarilyACCP_of_imperfect hD hK

end HereditaryAtomicity.PrimeCounterexample

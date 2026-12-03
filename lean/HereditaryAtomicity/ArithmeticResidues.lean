import HereditaryAtomicity.ArithmeticPruefer
import HereditaryAtomicity.IntegralDimension
import HereditaryAtomicity.SemilocalArithmetic
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Algebra

/-!
# Finite arithmetic quotients

Finite-type subrings of arithmetic fields have finite nonzero-ideal quotients.
Passing to finite-type subrings gives elementwise finite quotient subrings even
when the arithmetic field extension and normalization are infinite.
-/

noncomputable section

namespace HereditaryAtomicity

open scoped IntermediateField.algebraAdjoinAdjoin

/-- Every subalgebra containing a PID arithmetic base has dimension at most one.
No hereditary atomicity or finite generation of the subalgebra is needed. -/
theorem arithmetic_subalgebra_dimensionLE_one
    (A F K : Type*) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [Field F] [Field K] [Algebra A F] [IsFractionRing A F]
    [Algebra A K] [Algebra F K] [IsScalarTower A F K]
    [Algebra.IsAlgebraic F K] (R : Subalgebra A K) : Ring.KrullDimLE 1 R := by
  have hA : Function.Injective (algebraMap A K) := by
    intro a b hab
    apply IsFractionRing.injective A F
    apply (algebraMap F K).injective
    simpa only [← IsScalarTower.algebraMap_apply A F K] using hab
  let : Algebra.IsAlgebraic A K := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic F K)
  let : Algebra.IsAlgebraic R K := Algebra.IsAlgebraic.extendScalars
    (show Function.Injective (algebraMap A R) from fun _ _ h => hA (congrArg Subtype.val h))
  let : IsFractionRing (integralClosure R K).toSubring K :=
    integralClosure.isFractionRing_of_algebraic
      (fun x hx => Subtype.val_injective (by simpa using hx))
  let : IsIntegrallyClosed (integralClosure R K).toSubring :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mpr inferInstance
  let : Ring.KrullDimLE 1 (integralClosure R K) :=
    integrallyClosed_overring_dimensionLEOne_of_arithmetic A F K
      (integralClosure R K).toSubring (fun a => by
        change algebraMap A K a ∈ integralClosure R K
        rw [IsScalarTower.algebraMap_apply A R K]
        exact (integralClosure R K).algebraMap_mem (algebraMap A R a))
  exact krullDimLE_one_of_integralClosure R K Subtype.val_injective

/-- A nonzero-ideal quotient of a dimension-at-most-one domain is zero-dimensional. -/
theorem quotient_krullDimLE_zero_of_nonzero
    {R : Type*} [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R]
    (I : Ideal R) (hI : I ≠ ⊥) : Ring.KrullDimLE 0 (R ⧸ I) := by
  apply Ring.KrullDimLE.mk₀
  intro P hP
  let : P.IsPrime := hP
  let Q := P.comap (Ideal.Quotient.mk I)
  have hIQ : I ≤ Q := by
    intro x hx
    change Ideal.Quotient.mk I x ∈ P
    simpa only [Ideal.Quotient.eq_zero_iff_mem.mpr hx] using P.zero_mem
  have hQ0 : Q ≠ ⊥ := fun heq => hI (le_bot_iff.mp (heq ▸ hIQ))
  let : Q.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot Q hQ0
  have hm := Ideal.IsMaximal.map_of_surjective_of_ker_le
    (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (m := Q) (by simpa only [Ideal.mk_ker] using hIQ)
  simpa only [Q, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] using hm

/-- Finite-type arithmetic subalgebras have genuinely finite nonzero quotients. -/
theorem finite_quotient_of_finiteType_arithmetic
    (A F K : Type*) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [Ring.HasFiniteQuotients A]
    [Field F] [Field K] [Algebra A F] [IsFractionRing A F]
    [Algebra A K] [Algebra F K] [IsScalarTower A F K]
    [Algebra.IsAlgebraic F K] (R : Subalgebra A K) [Algebra.FiniteType A R]
    (I : Ideal R) (hI : I ≠ ⊥) : Finite (R ⧸ I) := by
  let : Ring.KrullDimLE 1 R := arithmetic_subalgebra_dimensionLE_one A F K R
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing A R
  let : Ring.KrullDimLE 0 (R ⧸ I) := quotient_krullDimLE_zero_of_nonzero I hI
  let : IsArtinianRing (R ⧸ I) :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, inferInstance⟩
  let : Algebra.IsAlgebraic A K := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic F K)
  let : Algebra.IsAlgebraic A R := Algebra.IsAlgebraic.of_injective R.val Subtype.val_injective
  have hIA : I.under A ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨a, ha0, y, hay⟩ :=
      (Algebra.IsAlgebraic.isAlgebraic (R := A) x).exists_nonzero_dvd
        (mem_nonZeroDivisors_of_ne_zero hx0)
    intro hz
    apply ha0
    have haI : a ∈ I.under A := by
      change algebraMap A R a ∈ I
      rw [hay]
      exact I.mul_mem_right y hxI
    simpa only [hz, Ideal.mem_bot] using haI
  let : Finite (A ⧸ I.under A) := Ring.HasFiniteQuotients.finiteQuotient hIA
  let : Algebra.FiniteType (A ⧸ I.under A) (R ⧸ I) :=
    Algebra.FiniteType.of_restrictScalars_finiteType A _ _
  let : Module.Finite (A ⧸ I.under A) (R ⧸ I) :=
    Module.finite_of_isArtinianRing (A ⧸ I.under A) (R ⧸ I)
  exact Module.finite_of_finite (A ⧸ I.under A)

/-- Polynomial rings over finite fields have finite nonzero quotients. -/
theorem polynomial_hasFiniteQuotients (k : Type*) [Field k] [Finite k] :
    Ring.HasFiniteQuotients (Polynomial k) := by
  constructor
  intro I hI
  obtain ⟨p, rfl⟩ := Submodule.IsPrincipal.principal I
  have hp : p ≠ 0 := by simpa using hI
  let : Module.Finite k (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  change Finite (AdjoinRoot p)
  exact Module.finite_of_finite k

/-- An individual arithmetic quotient element lies in a finite actual subring. -/
theorem exists_finite_subring_quotient_arithmetic
    (A F K : Type*) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [Ring.HasFiniteQuotients A]
    [Field F] [Field K] [Algebra A F] [IsFractionRing A F]
    [Algebra A K] [Algebra F K] [IsScalarTower A F K]
    [Algebra.IsAlgebraic F K] (R : Subalgebra A K)
    (I : Ideal R) (hI : I ≠ ⊥) (x : R) :
    ∃ S : Subring (R ⧸ I), Finite S ∧ Ideal.Quotient.mk I x ∈ S := by
  obtain ⟨h, hhI, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let R₀ := Algebra.adjoin A ({(h : K), (x : K)} : Set K)
  have hR₀ : R₀ ≤ R := Algebra.adjoin_le (by
    intro z hz
    rcases hz with rfl | rfl
    · exact h.property
    · exact x.property)
  let f : R₀ →+* R := (Subalgebra.inclusion hR₀).toRingHom
  let I₀ := I.comap f
  have hhR₀ : (h : K) ∈ R₀ := Algebra.subset_adjoin (by simp)
  have hxR₀ : (x : K) ∈ R₀ := Algebra.subset_adjoin (by simp)
  have hI₀ : I₀ ≠ ⊥ := by
    intro heq
    have hh : (⟨(h : K), hhR₀⟩ : R₀) ∈ I₀ := hhI
    have hz : (⟨(h : K), hhR₀⟩ : R₀) = 0 := by simpa [heq] using hh
    apply hh0
    apply Subtype.val_injective
    exact congrArg (fun z : R₀ => (z : K)) hz
  let : Algebra.FiniteType A R₀ := Algebra.FiniteType.adjoin_of_finite (by simp)
  let : Finite (R₀ ⧸ I₀) := finite_quotient_of_finiteType_arithmetic A F K R₀ I₀ hI₀
  let g : R₀ ⧸ I₀ →+* R ⧸ I := Ideal.quotientMap I f le_rfl
  refine ⟨g.range, Finite.of_surjective g.rangeRestrict g.rangeRestrict_surjective, ?_⟩
  exact ⟨Ideal.Quotient.mk I₀ ⟨(x : K), hxR₀⟩, rfl⟩

/-- Every element of a finite monoid has an idempotent positive power. -/
theorem exists_positive_idempotent_power_of_finite
    {M : Type*} [Monoid M] [Finite M] (x : M) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (x ^ n) := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => x ^ n)
  have hpair : ∃ i j : ℕ, i < j ∧ x ^ i = x ^ j := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨i, j, hij, heq⟩
    · exact ⟨j, i, hji, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hpair
  let d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have hstep : ∀ m, i ≤ m → x ^ (m + d) = x ^ m := by
    intro m hm
    have h := congrArg (fun z : M => z * x ^ (m - i)) heq.symm
    simpa only [← pow_add, show j + (m - i) = m + d by dsimp [d]; omega,
      Nat.add_sub_of_le hm] using h
  have hsteps : ∀ m, i ≤ m → ∀ k, x ^ (m + d * k) = x ^ m := by
    intro m hm k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, hstep _ (by omega), ih]
  let n := d * (i + 1)
  have hn : 0 < n := Nat.mul_pos hd (Nat.zero_lt_succ _)
  have hin : i ≤ n := (Nat.le_succ i).trans (Nat.le_mul_of_pos_left _ hd)
  refine ⟨n, hn, ?_⟩
  change x ^ n * x ^ n = x ^ n
  rw [← pow_add]
  exact hsteps n hin (i + 1)

/-- Nonzero arithmetic quotients have idempotent powers elementwise. -/
theorem quotient_exists_positive_idempotent_power_arithmetic
    (A F K : Type*) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [Ring.HasFiniteQuotients A]
    [Field F] [Field K] [Algebra A F] [IsFractionRing A F]
    [Algebra A K] [Algebra F K] [IsScalarTower A F K]
    [Algebra.IsAlgebraic F K] (R : Subalgebra A K)
    (I : Ideal R) (hI : I ≠ ⊥) (x : R) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem ((Ideal.Quotient.mk I x) ^ n) := by
  obtain ⟨S, hS, hx⟩ := exists_finite_subring_quotient_arithmetic A F K R I hI x
  let : Finite S := hS
  obtain ⟨n, hn, he⟩ := exists_positive_idempotent_power_of_finite (⟨_, hx⟩ : S)
  exact ⟨n, hn, congrArg Subtype.val he⟩

/-- Finite quotients pass along surjective ring maps. -/
theorem hasFiniteQuotients_of_surjective
    {A B : Type*} [CommRing A] [CommRing B] [Ring.HasFiniteQuotients A]
    (f : A →+* B) (hf : Function.Surjective f) : Ring.HasFiniteQuotients B := by
  constructor
  intro I hI
  have hc : I.comap f ≠ ⊥ := by
    intro heq
    apply hI
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨a, rfl⟩ := hf x
    have ha : a ∈ I.comap f := hx
    have hz : a = 0 := by simpa [heq] using ha
    simp [hz]
  let : Finite (A ⧸ I.comap f) := Ring.HasFiniteQuotients.finiteQuotient hc
  exact Finite.of_surjective (Ideal.quotientMap I f le_rfl)
    (Ideal.quotientMap_surjective hf)

/-- In any overring of a semilocal nonfield HA domain, nonzero-ideal quotients
contain each individual element in a finite actual subring. The overring itself need not be HA or finite. -/
theorem exists_finite_subring_quotient_of_semilocal_ha
    {D : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    (hD : Factorization.IsHereditarilyAtomic D) (hfield : ¬ IsField D)
    (K : Type*) [Field K] [Algebra D K] [IsFractionRing D K]
    (E : Subring K) (hDE : ∀ d : D, algebraMap D K d ∈ E)
    (I : Ideal E) (hI : I ≠ ⊥) (x : E) :
    ∃ S : Subring (E ⧸ I), Finite S ∧ Ideal.Quotient.mk I x ∈ S := by
  rcases CharP.char_is_prime_or_zero D (ringChar D) with hp | hp
  · let : Fact (Nat.Prime (ringChar D)) := ⟨hp⟩
    let : CharP K (ringChar D) := IsFractionRing.charP_of_isFractionRing D (ringChar D)
    let : Algebra (ZMod (ringChar D)) D := ZMod.algebra D (ringChar D)
    let : Algebra (ZMod (ringChar D)) K := ZMod.algebra K (ringChar D)
    let k := ZMod (ringChar D)
    obtain ⟨c, hc0, hc⟩ := exists_nonzero_mem_jacobson_of_semilocal_nonfield D hfield
    let A := Algebra.adjoin k {algebraMap D K c}
    let F := IntermediateField.adjoin k {algebraMap D K c}
    have ht : Transcendental k (algebraMap D K c) :=
      transcendental_fractionField_jacobson k K hc0 hc
    let e : Polynomial k ≃ₐ[k] A := Polynomial.algEquivOfTranscendental k _ ht
    let : IsPrincipalIdealRing A := adjoin_transcendental_isPrincipalIdealRing k _ ht
    let : Ring.HasFiniteQuotients (Polynomial k) := polynomial_hasFiniteQuotients k
    let : Ring.HasFiniteQuotients A := hasFiniteQuotients_of_surjective e.toRingHom e.surjective
    let : IsFractionRing A F :=
      IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin
        k {algebraMap D K c}
    let : Algebra.IsAlgebraic F K := fractionField_isAlgebraic_adjoin_jacobson k hD K hc0 hc
    let B : Subalgebra k K := { E with
      algebraMap_mem' := fun a => by
        rw [IsScalarTower.algebraMap_apply k D K]
        exact hDE (algebraMap k D a) }
    have hAE : A ≤ B := Algebra.adjoin_le (by
      intro z hz
      rcases hz with rfl
      exact hDE c)
    let Eₐ : Subalgebra A K := { E with algebraMap_mem' := fun a => hAE a.property }
    exact exists_finite_subring_quotient_arithmetic A F K Eₐ I hI x
  · let : CharP D 0 := hp ▸ inferInstance
    let : CharZero D := CharP.charP_to_charZero D
    let : CharZero K := IsFractionRing.charZero_of_isFractionRing D
    let : Algebra.IsAlgebraic ℚ K := semilocal_fractionField_isAlgebraic_rat hD K
    exact exists_finite_subring_quotient_arithmetic ℤ ℚ K
      (subalgebraOfSubring E) I hI x

/-- Arithmetic overring quotients have idempotent positive powers elementwise. -/
theorem quotient_exists_positive_idempotent_power_of_semilocal_ha
    {D : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    (hD : Factorization.IsHereditarilyAtomic D) (hfield : ¬ IsField D)
    (K : Type*) [Field K] [Algebra D K] [IsFractionRing D K]
    (E : Subring K) (hDE : ∀ d : D, algebraMap D K d ∈ E)
    (I : Ideal E) (hI : I ≠ ⊥) (x : E) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem ((Ideal.Quotient.mk I x) ^ n) := by
  obtain ⟨S, hS, hx⟩ := exists_finite_subring_quotient_of_semilocal_ha hD hfield K E hDE I hI x
  let : Finite S := hS
  obtain ⟨n, hn, he⟩ := exists_positive_idempotent_power_of_finite (⟨_, hx⟩ : S)
  exact ⟨n, hn, congrArg Subtype.val he⟩

/-- The quotient-power conclusion for any faithfully embedded overring algebra,
using its actual image in the specified fraction field. -/
theorem quotient_exists_positive_idempotent_power_of_semilocal_ha_algebra
    {D T : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    [CommRing T] [Algebra D T]
    (hD : Factorization.IsHereditarilyAtomic D) (hfield : ¬ IsField D)
    (K : Type*) [Field K] [Algebra D K] [IsFractionRing D K]
    [Algebra T K] [IsScalarTower D T K]
    (hinj : Function.Injective (algebraMap T K))
    (I : Ideal T) (hI : I ≠ ⊥) (x : T) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem ((Ideal.Quotient.mk I x) ^ n) := by
  let E := (algebraMap T K).range
  let e : T ≃+* E := RingEquiv.ofBijective (algebraMap T K).rangeRestrict
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), (algebraMap T K).rangeRestrict_surjective⟩
  let J := I.map e.toRingHom
  have hJ : J ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective e.injective).not.mpr hI
  have hDE : ∀ d : D, algebraMap D K d ∈ E := by
    intro d
    exact ⟨algebraMap D T d, (IsScalarTower.algebraMap_apply D T K d).symm⟩
  obtain ⟨n, hn, he⟩ := quotient_exists_positive_idempotent_power_of_semilocal_ha
    hD hfield K E hDE J hJ (e x)
  let eqv := Ideal.quotientEquiv I J e rfl
  refine ⟨n, hn, ?_⟩
  change (Ideal.Quotient.mk I x) ^ n * (Ideal.Quotient.mk I x) ^ n =
    (Ideal.Quotient.mk I x) ^ n
  apply eqv.injective
  have hxmap : eqv (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (e x) := rfl
  simpa only [map_mul, map_pow, hxmap, IsIdempotentElem] using he

end HereditaryAtomicity

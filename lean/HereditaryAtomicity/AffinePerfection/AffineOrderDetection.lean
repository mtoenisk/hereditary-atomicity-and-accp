import HereditaryAtomicity.AffinePerfection.FixedTopSupport
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Affine order detection for a normal Noetherian ring

Choose a maximal proper denominator ideal among the multiples of an outside
fraction. The determinant trick gives an element of the prime denominator
ideal whose product by the fraction is outside that ideal. Consequently the
prime is minimal over this single nonzero element and has height one.
-/

noncomputable section

namespace HereditaryAtomicity.AffinePerfection

section Denominators

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]

private def fractionDenom (x : F) : Ideal R where
  carrier := {s | ∃ r : R, algebraMap R F r = algebraMap R F s * x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨r+s, by rw [map_add, hr, hs, map_add, add_mul]⟩
  smul_mem' := by
    rintro a b ⟨r,hr⟩
    exact ⟨a*r, by rw [map_mul, hr]; simp [smul_eq_mul, mul_assoc]⟩

omit [IsDomain R] [IsFractionRing R F] in
private theorem fractionDenom_mono (x : F) (m : R) :
    fractionDenom (R := R) x ≤ fractionDenom (algebraMap R F m * x) := by
  rintro a ⟨r,hr⟩
  exact ⟨m*r, by rw [map_mul, hr]; ac_rfl⟩

/-- Every fraction outside a normal Noetherian domain is excluded by the
localization at an actual height-one point. The statement uses denominators,
so it is independent of a choice of localization model. -/
theorem exists_heightOne_excluding_denominators [IsNoetherianRing R] [IsIntegrallyClosed R]
    (x : F) (hx : x ∉ (algebraMap R F).range) :
    ∃ p : HeightOnePoint R, ∀ s : R, s ∉ p.1.asIdeal → algebraMap R F s * x ∉ (algebraMap R F).range := by
  classical
  let A := algebraMap R F
  let S : Set (Ideal R) := {J | ∃ m : R, A m * x ∉ A.range ∧ J = fractionDenom (A m * x)}
  have hs : S.Nonempty := ⟨fractionDenom (A 1 * x), 1, by simpa [A] using hx, rfl⟩
  obtain ⟨J, hJ, hmax⟩ := wellFounded_gt.has_min S hs
  obtain ⟨m, hm, rfl⟩ := hJ
  let y := A m * x
  let J := fractionDenom (R := R) y
  have hy : y ∉ A.range := hm
  have hJ0 : J ≠ ⊤ := by
    intro h
    obtain ⟨a, ha⟩ := (show (1 : R) ∈ J from h ▸ trivial)
    exact hy ⟨a, by simpa [A] using ha⟩
  have prime : J.IsPrime := by
    refine ⟨hJ0, fun {a b} hab => or_iff_not_imp_left.mpr (fun ha => ?_)⟩
    have houtside : A a * y ∉ A.range := ha
    have hspec : fractionDenom (A a * y) ∈ S := by
      refine ⟨a * m, ?_, ?_⟩
      · simpa only [map_mul, mul_assoc, y] using houtside
      · simp only [map_mul, mul_assoc, y]
    have hEq : fractionDenom (A a * y) = J :=
      (eq_of_le_of_not_lt (fractionDenom_mono y a) (hmax _ hspec)).symm
    rw [← hEq]
    obtain ⟨r,hr⟩ := hab
    exact ⟨r, by rw [hr, map_mul]; dsimp [A]; ac_rfl⟩
  let M := Submodule.map (Algebra.linearMap R F) J
  obtain ⟨num, den, hden, hrep⟩ := IsFractionRing.div_surjective R y
  have hden0 : A den ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors A (IsFractionRing.injective R F) hden
  have hdenJ : den ∈ J := ⟨num, by rw [← hrep, mul_div_cancel₀ _ hden0]⟩
  have hMne : M ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨A den, ⟨den,hdenJ,rfl⟩,hden0⟩
  have hout : ∃ a ∈ J, ∃ s : R, A s = A a * y ∧ s ∉ J := by
    by_contra! h
    have hstable : ∀ z ∈ M, y * z ∈ M := by
      rintro z ⟨a,ha,rfl⟩
      obtain ⟨s,hs⟩ := ha
      have haJ : a ∈ J := ⟨s,hs⟩
      exact ⟨s,h a haJ s hs,hs.trans (mul_comm _ _)⟩
    have hi := isIntegral_of_smul_mem_submodule M hMne ((IsNoetherian.noetherian J).map _) y hstable
    exact hy (IsIntegrallyClosed.algebraMap_eq_of_integral hi)
  obtain ⟨a, ha, s, hs, hsJ⟩ := hout
  have ha0 : a ≠ 0 := by
    intro he
    have hs0 : s = 0 := (IsFractionRing.injective R F) (by simpa [A,he] using hs)
    exact hsJ (hs0 ▸ J.zero_mem)
  have hminimal : J ∈ (Ideal.span ({a} : Set R)).minimalPrimes := by
    refine ⟨⟨prime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)⟩, fun P ⟨hP, hPa⟩ hPJ b hb => ?_⟩
    obtain ⟨r,hr⟩ := hb
    have he : s*b = a*r := (IsFractionRing.injective R F) (by
      simp only [A] at hs
      rw [map_mul, map_mul, hs, hr]; ring)
    have har : a*r ∈ P := P.mul_mem_right _ (hPa (Ideal.subset_span (Set.mem_singleton a)))
    exact (hP.mem_or_mem (he.symm ▸ har)).resolve_left (fun h => hsJ (hPJ h))
  have height : J.height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hminimal)
    ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr ha0)).trans (Ideal.height_mono hminimal.le))
  refine ⟨⟨⟨J,prime⟩, height⟩, fun b hb h => hb (fractionDenom_mono x m h)⟩

end Denominators

section Orders

open scoped WithZero nonZeroDivisors
variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

/-- The ordinary affine localization furnishing a height-one order is a DVR. -/
theorem heightOneLocalization_isDiscreteValuationRing (q : HeightOnePoint R) :
    IsDiscreteValuationRing (Localization.AtPrime q.1.asIdeal) := by
  let P := q.1.asIdeal
  let S := Localization.AtPrime P
  let : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization S P.primeCompl P.primeCompl_le_nonZeroDivisors
  have hdim : ringKrullDim S = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P S, show P.height = 1 from q.property]
    rfl
  let : Ring.KrullDimLE 1 S := Ring.krullDimLE_iff.mpr hdim.le
  have hnf : ¬ IsField S := fun h => one_ne_zero (hdim.symm.trans (ringKrullDim_eq_zero_of_isField h))
  apply ((IsDiscreteValuationRing.TFAE S hnf).out 1 4).mpr
  refine ⟨inferInstance, IsLocalRing.maximalIdeal S,
    ⟨IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnf, inferInstance⟩, ?_⟩
  exact fun I hI => IsLocalRing.eq_maximalIdeal (hI.2.isMaximal_of_ne_bot hI.1)

private theorem mem_range_of_zero_heightOne_orders (u : (FractionRing R)ˣ)
    (h : ∀ q : HeightOnePoint R, heightOneFractionOrd q u = 1) :
    (u : FractionRing R) ∈ (algebraMap R (FractionRing R)).range := by
  classical
  by_contra hu
  obtain ⟨q, hq⟩ := exists_heightOne_excluding_denominators _ hu
  let P := q.1.asIdeal
  let S := Localization.AtPrime P
  let K := FractionRing R
  let : IsDiscreteValuationRing S := heightOneLocalization_isDiscreteValuationRing q
  have he : Ring.ordFrac S (u : K) = 1 := by
    have hh := congrArg (fun t : Multiplicative ℤ => (t : ℤᵐ⁰)) (h q)
    change ((WithZero.unitsWithZeroEquiv ((Units.map (Ring.ordFrac S).toMonoidHom) u) : Multiplicative ℤ) : ℤᵐ⁰) = 1 at hh
    rwa [WithZero.coe_unitsWithZeroEquiv_eq_units_val] at hh
  have hm : (u : K) ∈ (IsUnit.submonoid S).map (algebraMap S K) := by
    rw [← Ring.mker_ordFrac_eq_isUnitSubmonoid]
    exact he
  obtain ⟨a, _, ha⟩ := hm
  obtain ⟨⟨b,s⟩, hbs⟩ := IsLocalization.surj P.primeCompl a
  apply hq s s.property
  refine ⟨b, ?_⟩
  change algebraMap S K a = (u : K) at ha
  rw [← ha]
  have heq := congrArg (algebraMap S K) hbs
  rw [map_mul, ← IsScalarTower.algebraMap_apply R S K, ← IsScalarTower.algebraMap_apply R S K] at heq
  exact heq.symm.trans (mul_comm _ _)

/-- The common zero-order kernel on the fraction field is the actual ordinary
affine unit group, in every dimension. -/
theorem mem_affine_units_iff_heightOne_orders (u : (FractionRing R)ˣ) :
    u ∈ (Units.map (algebraMap R (FractionRing R)).toMonoidHom).range ↔
      ∀ q : HeightOnePoint R, heightOneFractionOrd q u = 1 := by
  constructor
  · rintro ⟨a,rfl⟩ q
    let c : R⁰ := ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr a.ne_zero⟩
    have he : Units.map (algebraMap R (FractionRing R)).toMonoidHom a = Units.mk0
      (algebraMap R (FractionRing R) c) (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R _) c.property) :=
      Units.ext rfl
    rw [he, heightOneFractionOrd_of_algebraMap, heightOneOrd_eq_one_of_notMem q c
      (q.1.asIdeal.ne_top_iff_one.mp q.1.isPrime.ne_top |> fun h1 ha =>
        h1 ((Ideal.eq_top_of_isUnit_mem _ ha a.isUnit) ▸ trivial))]
    rfl
  · intro h
    obtain ⟨a, ha⟩ := mem_range_of_zero_heightOne_orders u h
    obtain ⟨b, hb⟩ := mem_range_of_zero_heightOne_orders u⁻¹ (fun q => by rw [map_inv, h q, inv_one])
    have hab : a * b = 1 := (IsFractionRing.injective R (FractionRing R)) (by rw [map_mul, ha, hb, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])
    exact ⟨⟨a,b,hab,(mul_comm _ _).trans hab⟩, Units.ext ha⟩

end Orders

section Perfection

open scoped nonZeroDivisors

variable {R L : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field L] [Algebra R L] [Algebra (FractionRing R) L] [IsScalarTower R (FractionRing R) L]
    (p : ℕ) [Fact p.Prime] [CharP (FractionRing R) p] [CharP L p] [IsPurelyInseparable (FractionRing R) L]

/-- The actual affine field order of any regular element in the perfection
is nonnegative, and only finitely many of these orders can be nonzero. -/
theorem perfected_affine_regular_orders (x : Lˣ) (hx : (x : L) ∈ Subalgebra.perfectClosure R L p) :
    (∀ q : HeightOnePoint R, 0 ≤ (perfectedFieldOrder p (FractionRing R) L (heightOneFractionOrd q) x).toAdd) ∧
    Set.Finite {q : HeightOnePoint R | (perfectedFieldOrder p (FractionRing R) L (heightOneFractionOrd q) x).toAdd ≠ 0} := by
  obtain ⟨n,a,ha⟩ := Subalgebra.mem_perfectClosure_iff.mp hx
  have ha0 : a ≠ 0 := fun he => (pow_ne_zero _ x.ne_zero) (ha.symm.trans (by simp [he]))
  let c : R⁰ := ⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr ha0⟩
  let b : (FractionRing R)ˣ := Units.mk0 (algebraMap R (FractionRing R) c)
    (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R _) c.property)
  have heq : Units.map (algebraMap (FractionRing R) L).toMonoidHom b = x ^ p ^ n := by
    apply Units.ext
    change algebraMap (FractionRing R) L (algebraMap R (FractionRing R) a) = (x : L) ^ p ^ n
    rwa [← IsScalarTower.algebraMap_apply R (FractionRing R) L]
  have hval (q : HeightOnePoint R) : (perfectedFieldOrder p (FractionRing R) L (heightOneFractionOrd q) x).toAdd =
      ((heightOneOrd q c).toAdd : ℚ) / (p : ℚ) ^ n := by
    rw [perfectedFieldOrder_of_pow p (FractionRing R) L _ heq, show heightOneFractionOrd q b =
      Multiplicative.ofAdd ((heightOneOrd q c).toAdd : ℤ) from heightOneFractionOrd_of_algebraMap q c]
    simp
  refine ⟨fun q => (hval q).symm ▸ div_nonneg (Nat.cast_nonneg _) (by positivity),
    (finite_support_heightOneOrd c).subset ?_⟩
  intro q hq he
  exact hq (by rw [hval, he]; simp)

variable [IsIntegrallyClosed R]

/-- Vanishing of all perfected affine orders detects precisely the units
of the affine perfection, even for a quotient of elements of the ring. -/
theorem mem_perfected_affine_units_iff_heightOne_orders (x : Lˣ) :
    x ∈ (Units.map (Subalgebra.perfectClosure R L p).val.toMonoidHom).range ↔
      ∀ q : HeightOnePoint R, (perfectedFieldOrder p (FractionRing R) L (heightOneFractionOrd q) x).toAdd = 0 := by
  let B := Subalgebra.perfectClosure R L p
  constructor
  · rintro ⟨b, rfl⟩ q
    let j := Units.map B.val.toMonoidHom
    let w := perfectedFieldOrder p (FractionRing R) L (heightOneFractionOrd q)
    have h := (perfected_affine_regular_orders p (j b) (b : B).property).1 q
    have hi := (perfected_affine_regular_orders p (j b⁻¹) (b⁻¹ : Bˣ).val.property).1 q
    change 0 ≤ (w (j b⁻¹)).toAdd at hi
    rw [map_inv, map_inv, toAdd_inv, Left.nonneg_neg_iff] at hi
    exact le_antisymm hi h
  · intro h
    let K := FractionRing R
    obtain ⟨n,a,ha⟩ := exists_ordinary_unit_power p K L x
    have hz (q : HeightOnePoint R) : heightOneFractionOrd q a = 1 := by
      have hh := h q
      rw [perfectedFieldOrder_of_pow p K L _ ha] at hh
      have hn := (div_eq_zero_iff.mp hh).resolve_right (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
      change (heightOneFractionOrd q a).toAdd = 0
      exact Int.cast_eq_zero.mp hn
    obtain ⟨b,hb⟩ := (mem_affine_units_iff_heightOne_orders a).mpr hz
    have hx : Units.map (algebraMap R L).toMonoidHom b = x ^ p ^ n := by
      rw [← ha, ← hb]
      apply Units.ext
      exact IsScalarTower.algebraMap_apply R K L (b : R)
    have hx' : (x : L) ∈ B := Subalgebra.mem_perfectClosure_iff.mpr ⟨n,(b : R),congrArg Units.val hx⟩
    have hxi : ((x⁻¹ : Lˣ) : L) ∈ B := by
      apply Subalgebra.mem_perfectClosure_iff.mpr
      refine ⟨n, (b⁻¹ : Rˣ).val, ?_⟩
      have he : Units.map (algebraMap R L).toMonoidHom b⁻¹ = x⁻¹ ^ p ^ n := by
        rw [map_inv, hx, inv_pow]
      exact congrArg Units.val he
    let u : Bˣ := ⟨⟨_,hx'⟩, ⟨_,hxi⟩, Subtype.ext x.mul_inv, Subtype.ext x.inv_mul⟩
    exact ⟨u, Units.ext rfl⟩

/-- For two actual divisors of one nonzero affine top, failure of their
quotient to be an affine unit is witnessed by a nonzero order bounded
in absolute value by a single constant depending only on that top. -/
theorem exists_uniform_affine_order_witness_for_divisor_quotients
    (a : Lˣ) (ha : (a : L) ∈ Subalgebra.perfectClosure R L p) :
    ∃ Q : ℚ, 0 ≤ Q ∧ ∀ x y : Lˣ,
      (x : L) ∈ Subalgebra.perfectClosure R L p → ((a / x : Lˣ) : L) ∈ Subalgebra.perfectClosure R L p →
      (y : L) ∈ Subalgebra.perfectClosure R L p → ((a / y : Lˣ) : L) ∈ Subalgebra.perfectClosure R L p →
      x / y ∉ (Units.map (Subalgebra.perfectClosure R L p).val.toMonoidHom).range →
      ∃ q : HeightOnePoint R, let t := (perfectedFieldOrder p (FractionRing R) L (heightOneFractionOrd q) (x/y)).toAdd
        0 < |t| ∧ |t| ≤ Q := by
  classical
  let w (q : HeightOnePoint R) := perfectedFieldOrder p (FractionRing R) L (heightOneFractionOrd q)
  obtain ⟨hwn,hs⟩ := perfected_affine_regular_orders p a ha
  obtain ⟨M,hM⟩ := (hs.image (fun q => (w q a).toAdd)).bddAbove
  have hbound (q : HeightOnePoint R) : (w q a).toAdd ≤ max 0 M := by
    by_cases he : (w q a).toAdd = 0
    · rw [he]; exact le_max_left _ _
    · exact (hM ⟨q,he,rfl⟩).trans (le_max_right _ _)
  refine ⟨max 0 M, le_max_left _ _, fun x y hx hax hy hay hnu => ?_⟩
  rw [mem_perfected_affine_units_iff_heightOne_orders] at hnu
  push Not at hnu
  obtain ⟨q, hq⟩ := hnu
  refine ⟨q, abs_pos.mpr hq, ?_⟩
  have ordBounds (b : Lˣ) (hb : (b : L) ∈ Subalgebra.perfectClosure R L p)
      (hab : ((a/b : Lˣ) : L) ∈ Subalgebra.perfectClosure R L p) :
      0 ≤ (w q b).toAdd ∧ (w q b).toAdd ≤ (w q a).toAdd := by
    have hh := (perfected_affine_regular_orders p (a/b) hab).1 q
    change 0 ≤ (w q (a/b)).toAdd at hh
    rw [map_div, toAdd_div, sub_nonneg] at hh
    exact ⟨(perfected_affine_regular_orders p b hb).1 q,hh⟩
  obtain ⟨hx0,hx1⟩ := ordBounds x hx hax
  obtain ⟨hy0,hy1⟩ := ordBounds y hy hay
  change |(w q (x/y)).toAdd| ≤ _
  rw [map_div, toAdd_div, abs_le]
  constructor <;> linarith [hbound q]

end Perfection

end HereditaryAtomicity.AffinePerfection

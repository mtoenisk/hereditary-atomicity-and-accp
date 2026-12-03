import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.Algebra.Ring.Action.Rat
import Mathlib.Tactic.Linarith

/-!
# Extending rational orders by Frobenius roots

In particular, an integer order on an ordinary function field gives an order
with denominators powers of p in its perfection. The underlying power argument
also works for the nonzero elements of an embedded affine algebra.
-/

noncomputable section

namespace HereditaryAtomicity.AffinePerfection

section OrderExtension

variable {M N : Type*} [CommMonoid M] [CommMonoid N]
variable (p : ℕ) (hp : p ≠ 0) (i : M →* N) (hi : Function.Injective i)
variable (roots : ∀ x : N, ∃ n : ℕ, ∃ a : M, i a = x ^ p ^ n)
variable (v : M →* Multiplicative ℚ)

include hp hi in
private theorem normalizedOrd_eq_of_levels {x : N} {a b : M} {n m : ℕ}
    (ha : i a = x ^ p ^ n) (hb : i b = x ^ p ^ m) :
    (v a).toAdd / (p : ℚ) ^ n = (v b).toAdd / (p : ℚ) ^ m := by
  have heq : a ^ p ^ m = b ^ p ^ n := hi (by
    rw [map_pow, map_pow, ha, hb, ← pow_mul, ← pow_mul, Nat.mul_comm])
  have h := congrArg (fun c => (v c).toAdd) heq
  simp only [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow] at h
  apply (div_eq_div_iff (pow_ne_zero n (Nat.cast_ne_zero.mpr hp))
    (pow_ne_zero m (Nat.cast_ne_zero.mpr hp))).mpr
  simpa only [mul_comm] using h

private def normalizedOrdValue (x : N) : ℚ :=
  (v (roots x).choose_spec.choose).toAdd / (p : ℚ) ^ (roots x).choose

include hp hi in
private theorem normalizedOrdValue_eq {x : N} {a : M} {n : ℕ}
    (ha : i a = x ^ p ^ n) :
    normalizedOrdValue p i roots v x = (v a).toAdd / (p : ℚ) ^ n :=
  normalizedOrd_eq_of_levels p hp i hi v (roots x).choose_spec.choose_spec ha

/-- The extension of an ordinary additive order to elements with a Frobenius
power in the original monoid, written multiplicatively as a monoid map. -/
def extendFrobeniusOrder : N →* Multiplicative ℚ where
  toFun x := Multiplicative.ofAdd (normalizedOrdValue p i roots v x)
  map_one' := by
    change normalizedOrdValue p i roots v 1 = 0
    rw [normalizedOrdValue_eq p hp i hi roots v (a := 1) (n := 0) (by simp)]
    simp
  map_mul' x y := by
    change normalizedOrdValue p i roots v (x * y) =
      normalizedOrdValue p i roots v x + normalizedOrdValue p i roots v y
    obtain ⟨n, a, ha⟩ := roots x
    obtain ⟨m, b, hb⟩ := roots y
    have hx : i (a ^ p ^ m) = x ^ p ^ (n + m) := by rw [map_pow, ha, ← pow_mul, pow_add]
    have hy : i (b ^ p ^ n) = y ^ p ^ (n + m) := by
      rw [map_pow, hb, ← pow_mul, pow_add, Nat.mul_comm (p ^ m)]
    have hxy : i (a ^ p ^ m * b ^ p ^ n) = (x * y) ^ p ^ (n + m) := by
      rw [map_mul, hx, hy, mul_pow]
    rw [normalizedOrdValue_eq p hp i hi roots v hxy, normalizedOrdValue_eq p hp i hi roots v hx,
      normalizedOrdValue_eq p hp i hi roots v hy, map_mul, toAdd_mul, add_div]

/-- Compute the order using *any* level at which an element becomes ordinary. -/
theorem extendFrobeniusOrder_apply {x : N} {a : M} {n : ℕ} (ha : i a = x ^ p ^ n) :
    (extendFrobeniusOrder p hp i hi roots v x).toAdd = (v a).toAdd / (p : ℚ) ^ n :=
  normalizedOrdValue_eq p hp i hi roots v ha

/-- All divisors of one fixed top have zero order outside one finite set.
The exceptional indices allow poles on the projective boundary. -/
theorem exists_finite_order_support_of_dvd {ι : Type*}
    (w : ι → M →* Multiplicative ℚ) (hfinite : ∀ a : M, {q | (w q a).toAdd ≠ 0}.Finite)
    (boundary : Set ι) (hb : boundary.Finite)
    (hpos : ∀ q ∉ boundary, ∀ a : M, 0 ≤ (w q a).toAdd) (z : N) :
    ∃ J : Set ι, J.Finite ∧ ∀ b : N, b ∣ z → ∀ q ∉ J,
      (extendFrobeniusOrder p hp i hi roots (w q) b).toAdd = 0 := by
  obtain ⟨n, a, ha⟩ := roots z
  refine ⟨boundary ∪ {q | (w q a).toAdd ≠ 0}, hb.union (hfinite a), ?_⟩
  rintro b ⟨c, rfl⟩ q hq
  have hzero : (w q a).toAdd = 0 := by
    by_contra h
    exact hq (Or.inr h)
  let u := extendFrobeniusOrder p hp i hi roots (w q)
  have hsum : (u b).toAdd + (u c).toAdd = 0 := by
    rw [← toAdd_mul, ← map_mul]
    rw [extendFrobeniusOrder_apply p hp i hi roots (w q) ha, hzero, zero_div]
  have hn (x : N) : 0 ≤ (u x).toAdd := by
    obtain ⟨m, d, hd⟩ := roots x
    rw [extendFrobeniusOrder_apply p hp i hi roots (w q) hd]
    exact div_nonneg (hpos q (fun h => hq (Or.inl h)) d) (pow_nonneg (Nat.cast_nonneg _) _)
  exact le_antisymm (by linarith [hn c]) (hn b)

end OrderExtension

section Fields

variable (p : ℕ) [Fact p.Prime] (E L : Type*) [Field E] [Field L] [Algebra E L]
variable [CharP E p] [IsPurelyInseparable E L]

/-- Multiplicative form of Frobenius-power descent in a purely inseparable
field extension. -/
theorem exists_ordinary_unit_power (x : Lˣ) : ∃ n : ℕ, ∃ a : Eˣ,
    Units.map (algebraMap E L).toMonoidHom a = x ^ p ^ n := by
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem E p (x : L)
  have ha' : a ≠ 0 := fun h => (pow_ne_zero _ x.ne_zero) (ha.symm.trans (by simp [h]))
  exact ⟨n, Units.mk0 a ha', Units.ext ha⟩

/-- The signed order of a nonzero perfected function, normalized to agree
with the integer order on the ordinary field. -/
def perfectedFieldOrder (v : Eˣ →* Multiplicative ℤ) : Lˣ →* Multiplicative ℚ :=
  extendFrobeniusOrder p (Fact.out : p.Prime).ne_zero _ (Units.map_injective (algebraMap E L).injective)
    (exists_ordinary_unit_power p E L) ((Int.castAddHom ℚ).toMultiplicative.comp v)

/-- Evaluate at a specified ordinary Frobenius power. -/
theorem perfectedFieldOrder_of_pow (v : Eˣ →* Multiplicative ℤ)
    {x : Lˣ} {a : Eˣ} {n : ℕ} (h : Units.map (algebraMap E L).toMonoidHom a = x ^ p ^ n) :
    (perfectedFieldOrder p E L v x).toAdd = ((v a).toAdd : ℚ) / (p : ℚ) ^ n :=
  extendFrobeniusOrder_apply _ _ _ _ _ _ h

/-- One ordinary representative and one exponent compute *every* normalized
order of a given nonzero rational function. This exhibits the coordinates in
the image of ℤ[1/p] in ℚ, including at boundary places where orders may be negative. -/
theorem exists_common_level_perfectedFieldOrder (x : Lˣ) :
    ∃ n : ℕ, ∃ a : Eˣ, Units.map (algebraMap E L).toMonoidHom a = x ^ p ^ n ∧
      ∀ v : Eˣ →* Multiplicative ℤ, (perfectedFieldOrder p E L v x).toAdd =
        ((v a).toAdd : ℚ) / (p : ℚ) ^ n := by
  obtain ⟨n, a, ha⟩ := exists_ordinary_unit_power p E L x
  exact ⟨n, a, ha, fun v => perfectedFieldOrder_of_pow p E L v ha⟩

end Fields

section Embedded

open scoped nonZeroDivisors

variable {A Ω : Type*} [CommRing A] [IsDomain A] [Field Ω] [Algebra A Ω]
variable (p : ℕ) [ExpChar Ω p] (hinj : Function.Injective (algebraMap A Ω))

/-- The ordinary nonzero elements embedded in the affine perfection. -/
def ordinaryNonzeroToPerfection : A⁰ →* (Subalgebra.perfectClosure A Ω p)⁰ :=
  let f := algebraMap A (Subalgebra.perfectClosure A Ω p)
  (f.toMonoidHom.comp A⁰.subtype).codRestrict _ fun a =>
    map_mem_nonZeroDivisors f (fun _ _ he => hinj (congrArg Subtype.val he)) a.property

theorem ordinaryNonzeroToPerfection_injective :
    Function.Injective (ordinaryNonzeroToPerfection p hinj) := by
  intro a b h
  exact Subtype.ext (hinj (congrArg (fun x : (Subalgebra.perfectClosure A Ω p)⁰ => (x.val : Ω)) h))

/-- Each nonzero element becomes an ordinary nonzero element at its own
Frobenius level. -/
theorem exists_ordinary_nonzero_power (x : (Subalgebra.perfectClosure A Ω p)⁰) :
    ∃ n : ℕ, ∃ a : A⁰, ordinaryNonzeroToPerfection p hinj a = x ^ p ^ n := by
  obtain ⟨n, a, ha⟩ := Subalgebra.mem_perfectClosure_iff.mp x.val.property
  have hx : (x.val : Ω) ≠ 0 :=
    fun h => mem_nonZeroDivisors_iff_ne_zero.mp x.property (Subtype.ext h)
  have ha' : a ≠ 0 := fun h => (pow_ne_zero _ hx) (ha.symm.trans (by simp [h]))
  exact ⟨n, ⟨a, mem_nonZeroDivisors_of_ne_zero ha'⟩, Subtype.ext (Subtype.ext ha)⟩

end Embedded

end HereditaryAtomicity.AffinePerfection

import HereditaryAtomicity.PrimeCounterexample.OrdinaryInfinity
import HereditaryAtomicity.PrimeCounterexample.OrdinaryDivisor
import Mathlib.Data.ZMod.Coprime

/-!
# Pole sizes of the signed ordinary basis

In the normalization of a totally ramified place the old functions have
pole order divisible by the stage degree. The two coordinates have opposite
pole classes, and the ratio has primitive class. No two occupied basis
terms can therefore cancel at the boundary.
-/

open Polynomial IsDedekindDomain
open scoped Polynomial WithZero

namespace HereditaryAtomicity.PrimeCounterexample.OrdinaryBasisSize

open OrdinaryPresentation

/-- The residue of the signed exponent of a monomial in the ordinary basis.
The two summands index `1,y,…,y^n` and `x,…,x^(m-1)`. -/
private def signedSlot {m n : ℕ} (hm : 0 < m) : Fin (n+1) ⊕ Fin (m-1) → Fin (m+n)
  | .inl i => ⟨i.val, by have := i.isLt; omega⟩
  | .inr j => ⟨m+n-(j.val+1), by have := j.isLt; omega⟩

private theorem signedSlot_injective {m n : ℕ} (hm : 0 < m) :
    Function.Injective (signedSlot (n := n) hm) := by
  intro a b h
  have hv := congrArg Fin.val h
  rcases a with i | j <;> rcases b with k | l
  · exact congrArg Sum.inl (Fin.ext hv)
  · simp only [signedSlot] at hv
    have := i.isLt
    have := l.isLt
    omega
  · simp only [signedSlot] at hv
    have := j.isLt
    have := k.isLt
    omega
  · apply congrArg Sum.inr
    apply Fin.ext
    simp only [signedSlot] at hv
    have := j.isLt
    have := l.isLt
    omega

private theorem signedSlot_inr_zmod {m n : ℕ} (hm : 0 < m) (j : Fin (m-1))
    {xPole yPole : ZMod (m+n)} (hxy : xPole + yPole = 0) :
    ((signedSlot (n := n) hm (.inr j)).val : ZMod (m+n)) * yPole =
      ((j.val : ZMod (m+n))+1) * xPole := by
  have hle : j.val+1 ≤ m+n := by have := j.isLt; omega
  simp only [signedSlot, Nat.cast_sub hle]
  rw [ZMod.natCast_self, Nat.cast_add, Nat.cast_one]
  rw [eq_neg_of_add_eq_zero_left hxy]
  ring

private theorem signedSlot_class_injective {m n : ℕ} (hm : 0 < m)
    {yPole : ZMod (m+n)} (hy : IsUnit yPole) :
    Function.Injective (fun i => ((signedSlot (n := n) hm i).val : ZMod (m+n)) * yPole) := by
  intro i j h
  apply signedSlot_injective hm
  apply Fin.ext
  have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mp (hy.mul_right_cancel h)
  exact h'.eq_of_lt_of_lt (signedSlot hm i).isLt (signedSlot hm j).isLt


section Basis

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- The pole information needed to distinguish the signed powers. With a
valuation on a quotient ring, nonvanishing is required only on the old
coefficients and the two coordinates. -/
structure PoleClasses (v : Valuation B ℤᵐ⁰) (x y : B) (m n : ℕ) : Prop where
  old_ne : ∀ a : A, a ≠ 0 → v (algebraMap A B a) ≠ 0
  old_class : ∀ a : A, a ≠ 0 → ((v (algebraMap A B a)).log : ZMod (m+n)) = 0
  x_ne : v x ≠ 0
  y_ne : v y ≠ 0
  opposite : ((v x).log : ZMod (m+n)) + ((v y).log : ZMod (m+n)) = 0
  primitive : IsUnit ((v y).log : ZMod (m+n))

variable {v : Valuation B ℤᵐ⁰} {x y : B} {m n : ℕ}

private theorem power_ne (h : PoleClasses (A := A) v x y m n) (i : Fin (n+1) ⊕ Fin (m-1)) :
    v (signedPowers x y m n i) ≠ 0 := by
  cases i with
  | inl a => exact (v.map_pow ..) ▸ pow_ne_zero _ h.y_ne
  | inr a => exact (v.map_pow ..) ▸ pow_ne_zero _ h.x_ne

private theorem signedTerm_class (hm : 0 < m) (h : PoleClasses (A := A) v x y m n)
    (i : Fin (n+1) ⊕ Fin (m-1)) {c : A} (hc : c ≠ 0) :
    ((v (algebraMap A B c * signedPowers x y m n i)).log : ZMod (m+n)) =
      ((signedSlot hm i).val : ZMod (m+n)) * ((v y).log : ZMod (m+n)) := by
  rw [v.map_mul, WithZero.log_mul (h.old_ne _ hc) (power_ne h i), Int.cast_add,
    h.old_class _ hc, zero_add]
  cases i with
  | inl i => simp [signedPowers, signedSlot, WithZero.log_pow]
  | inr j =>
    simpa only [signedPowers, map_pow, WithZero.log_pow, Int.nsmul_eq_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_one, Nat.cast_add, Nat.cast_one] using
      (signedSlot_inr_zmod hm j h.opposite).symm

/-- The value of any occupied signed-basis sum equals that of its unique
largest term. The result concerns the valuation of the actual sum. -/
theorem signed_sum_maximum (hm : 0 < m) (h : PoleClasses (A := A) v x y m n)
    (c : Fin (n+1) ⊕ Fin (m-1) → A) (hc : ∃ i, c i ≠ 0) :
    ∃ k, c k ≠ 0 ∧
      v (∑ i, algebraMap A B (c i) * signedPowers x y m n i) =
        v (algebraMap A B (c k) * signedPowers x y m n k) ∧
      ∀ i, i ≠ k → v (algebraMap A B (c i) * signedPowers x y m n i) <
        v (algebraMap A B (c k) * signedPowers x y m n k) := by
  classical
  let term (i : Fin (n+1) ⊕ Fin (m-1)) := algebraMap A B (c i) * signedPowers x y m n i
  have hne (i) (hi : c i ≠ 0) : v (term i) ≠ 0 := by
    simp only [term, v.map_mul]
    exact mul_ne_zero (h.old_ne _ hi) (power_ne h i)
  have hz (i) (hi : c i = 0) : v (term i) = 0 := by simp [term, hi]
  obtain ⟨j, hj⟩ := hc
  obtain ⟨k, _, hmax⟩ := Finset.univ.exists_max_image (fun i => v (term i)) ⟨j, Finset.mem_univ j⟩
  have hpos : 0 < v (term k) := (pos_iff_ne_zero.mpr (hne j hj)).trans_le (hmax j (Finset.mem_univ j))
  have hck : c k ≠ 0 := fun hk => hpos.ne' (hz k hk)
  have hstrict (i) (hi : i ≠ k) : v (term i) < v (term k) := by
    by_cases hci : c i = 0
    · rwa [hz _ hci]
    apply lt_of_le_of_ne (hmax i (Finset.mem_univ i))
    intro heq
    apply hi
    apply signedSlot_class_injective hm h.primitive
    exact (signedTerm_class hm h i hci).symm.trans
      ((congrArg (fun z : ℤᵐ⁰ => (z.log : ZMod (m+n))) heq).trans (signedTerm_class hm h k hck))
  refine ⟨k, hck, v.map_sum_eq_of_lt (Finset.mem_univ k) ?_, hstrict⟩
  intro i hi
  exact hstrict i (fun hik => (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr hik))

/-- Every occupied term has pole order at most that of the sum. -/
theorem term_pole_le_signed_sum (hm : 0 < m) (h : PoleClasses (A := A) v x y m n)
    (c : Fin (n+1) ⊕ Fin (m-1) → A) {j} (hc : c j ≠ 0) :
    (v (algebraMap A B (c j))).log + (v (signedPowers x y m n j)).log ≤
      (v (∑ i, algebraMap A B (c i) * signedPowers x y m n i)).log := by
  obtain ⟨k, hk, hsum, hlt⟩ := signed_sum_maximum hm h c ⟨j,hc⟩
  have hnonzero (i) (hi : c i ≠ 0) : v (algebraMap A B (c i) * signedPowers x y m n i) ≠ 0 := by
    rw [v.map_mul]
    exact mul_ne_zero (h.old_ne _ hi) (power_ne h i)
  rw [hsum, ← WithZero.log_mul (h.old_ne _ hc) (power_ne h j), ← v.map_mul]
  apply (WithZero.log_le_log (hnonzero _ hc) (hnonzero _ hk)).mpr
  by_cases hj : j = k
  · exact hj ▸ le_rfl
  · exact (hlt j hj).le

/-- Pull the pole classes on a field of fractions back to the affine
presentation by its coordinate map. -/
theorem PoleClasses.comap {L : Type*} [CommRing L] [Algebra A L] (φ : B →ₐ[A] L)
    (u : Valuation L ℤᵐ⁰) (h : PoleClasses (A := A) u (φ x) (φ y) m n) :
    PoleClasses (A := A) (u.comap φ.toRingHom) x y m n where
  old_ne a ha := by simpa only [Valuation.comap_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.commutes] using h.old_ne a ha
  old_class a ha := by simpa only [Valuation.comap_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.commutes] using h.old_class a ha
  x_ne := h.x_ne
  y_ne := h.y_ne
  opposite := h.opposite
  primitive := h.primitive

end Basis


section Ramification

variable {A K L : Type*} [CommRing A] [Field K] [Field L]
  [Algebra A K] [FaithfulSMul A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]

/-- Full ramification supplies the pole classes from the weak coefficient
inequalities of the ordinary Newton side. -/
theorem poleClasses_of_ramification (v : Valuation K ℤᵐ⁰) (u : Valuation L ℤᵐ⁰)
    {m n : ℕ} (hprime : (m+n).Prime)
    (hbase : ∀ a : K, u (algebraMap K L a) = v a ^ (m+n))
    {e w : K} {F : K[X]} (hm : 0 < m) (hF : F.natDegree < n) (he : e ≠ 0)
    (hcop : (m+n).Coprime (v (e^m)).log.natAbs)
    (hside : OrdinaryInfinity.CoefficientSide v e w F m n)
    {x y : L} (hxy : x*y = algebraMap K L e)
    (hrel : x^m + y^n + F.aeval y = algebraMap K L w) :
    PoleClasses (A := A) u x y m n := by
  have hprod : x*y ≠ 0 := hxy ▸ (map_ne_zero (algebraMap K L)).mpr he
  have hx : u x ≠ 0 := u.ne_zero_iff.mpr (left_ne_zero_of_mul hprod)
  have hy : u y ≠ 0 := u.ne_zero_iff.mpr (right_ne_zero_of_mul hprod)
  have horder := (OrdinaryInfinity.coordinate_values v u hprime.pos hbase hm hF he hcop hside
    hxy hrel).1
  rw [hbase, pow_right_comm] at horder
  have hlogs := congrArg WithZero.log horder
  simp only [WithZero.log_pow, Int.nsmul_eq_mul] at hlogs
  have hmn : ((m+n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  have hylog : (u y).log = (v (e^m)).log := by
    rw [v.map_pow, WithZero.log_pow, Int.nsmul_eq_mul]
    exact mul_left_cancel₀ hmn hlogs
  have hxylog := congrArg (fun z => (u z).log) hxy
  simp only [map_mul, WithZero.log_mul hx hy, hbase, WithZero.log_pow, Int.nsmul_eq_mul] at hxylog
  refine ⟨?_, ?_, hx, hy, ?_, ?_⟩
  · intro a ha
    rw [IsScalarTower.algebraMap_apply A K L, hbase]
    exact pow_ne_zero _ (v.ne_zero_iff.mpr ((map_ne_zero_iff (algebraMap A K)
      (FaithfulSMul.algebraMap_injective A K)).mpr ha))
  · intro a _
    rw [IsScalarTower.algebraMap_apply A K L, hbase, WithZero.log_pow, Int.nsmul_eq_mul,
      Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  · rw [← Int.cast_add, hxylog, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  · let : Fact (m+n).Prime := ⟨hprime⟩
    apply isUnit_iff_ne_zero.mpr
    apply ZMod.ne_zero_of_gcd_eq_one hprime
    rw [hylog, Int.gcd_def, Int.natAbs_natCast]
    exact hcop.symm

/-- The restriction equality used above follows from the actual ramification
index at a prime of the integral closure of the original place chart. -/
theorem valuation_restricts_of_ramificationIdx {V W : Type*}
    [CommRing V] [IsDedekindDomain V] [CommRing W] [IsDedekindDomain W]
    [Algebra V W] [Module.IsTorsionFree V W] [Algebra V K] [IsFractionRing V K]
    [Algebra V L] [Algebra W L] [IsFractionRing W L] [IsScalarTower V K L] [IsScalarTower V W L]
    (v : HeightOneSpectrum V) (u : HeightOneSpectrum W) [u.asIdeal.LiesOver v.asIdeal]
    {M : ℕ} (hr : u.asIdeal.ramificationIdx V = M) (a : K) :
    u.valuation L (algebraMap K L a) = v.valuation K a ^ M := by
  rw [← v.valuation_liesOver L u a,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal u.asIdeal v.ne_bot, hr]

/-- A solution in the generic ordinary field induces a boundary valuation
on the actual affine two-generator presentation. This supplies the hypotheses
of the signed-basis maximum rule and the discrete pole orders of both
coordinates in the new place's own units. -/
theorem exists_presentation_pole_classes (v : Valuation K ℤᵐ⁰) (u : Valuation L ℤᵐ⁰)
    (e w : A) (F : A[X]) {m n : ℕ} (hprime : (m+n).Prime)
    (hbase : ∀ a : K, u (algebraMap K L a) = v a ^ (m+n)) (hm : 0 < m)
    (hF : F.natDegree < n) (he : e ≠ 0)
    (hcop : (m+n).Coprime (v ((algebraMap A K e)^m)).log.natAbs)
    (hside : OrdinaryInfinity.CoefficientSide v (algebraMap A K e) (algebraMap A K w)
      (F.map (algebraMap A K)) m n)
    {x y : L} (hxy : x*y = algebraMap K L (algebraMap A K e))
    (hrel : x^m + y^n + (F.map (algebraMap A K)).aeval y = algebraMap K L (algebraMap A K w)) :
    ∃ u' : Valuation (Ring e w F m n) ℤᵐ⁰,
      PoleClasses (A := A) u' (endpoint e w F m n) (ratio e w F m n) m n ∧
      (∀ a : A, u' (algebraMap A _ a) = v (algebraMap A K a) ^ (m+n)) ∧
      (u' (ratio e w F m n)).log = m * (v (algebraMap A K e)).log ∧
      (u' (endpoint e w F m n)).log = n * (v (algebraMap A K e)).log := by
  have hFK : (F.map (algebraMap A K)).natDegree < n := natDegree_map_le.trans_lt hF
  have heK := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A K)).mpr he
  have hxyA : x*y = algebraMap A L e := by rwa [IsScalarTower.algebraMap_apply A K L]
  have hrelA : x^m + y^n + F.aeval y = algebraMap A L w := by
    rwa [IsScalarTower.algebraMap_apply A K L, ← aeval_map_algebraMap K y F]
  let φ := lift e w F m n x y hxyA hrelA
  have hclasses := poleClasses_of_ramification (A := A) v u hprime hbase hm hFK heK hcop hside hxy hrel
  obtain ⟨hy, hx⟩ := OrdinaryInfinity.coordinate_values v u hprime.pos hbase hm hFK heK hcop hside hxy hrel
  have hlog (z : L) (r : ℕ) (hz : u z ^ (m+n) = u (algebraMap K L (algebraMap A K e)) ^ r) :
      (u z).log = r * (v (algebraMap A K e)).log := by
    rw [hbase, pow_right_comm] at hz
    have hl := congrArg WithZero.log hz
    simp only [WithZero.log_pow, Int.nsmul_eq_mul] at hl
    exact mul_left_cancel₀ (show ((m+n : ℕ) : ℤ) ≠ 0 by exact_mod_cast hprime.ne_zero) hl
  refine ⟨u.comap φ.toRingHom, PoleClasses.comap φ u (by simpa [φ] using hclasses), ?_, ?_, ?_⟩
  · intro a
    change u (φ (algebraMap A _ a)) = _
    rw [φ.commutes, IsScalarTower.algebraMap_apply A K L, hbase]
  · change (u (φ (ratio e w F m n))).log = _
    simpa only [φ, lift_ratio] using hlog y m hy
  · change (u (φ (endpoint e w F m n))).log = _
    simpa only [φ, lift_endpoint] using hlog x n hx

end Ramification

/-- Starting with the old place and its coefficient bounds, produce the
valuation on the affine ordinary presentation. Its two coordinates have
the exact discrete pole orders and primitive signed pole classes. -/
theorem exists_affine_boundary {A V K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [FaithfulSMul A K] [CommRing V] [IsDedekindDomain V]
    [Algebra V K] [IsFractionRing V K] {p : ℕ} [CharP K p] (hp : p.Prime)
    (v : HeightOneSpectrum V) (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m)
    (hF : F.natDegree < n) (he : e ≠ 0) (hpole : 0 < (v.valuation K (algebraMap A K e)).log.natAbs)
    (hprime : (m+n).Prime) (hne : p ≠ m+n)
    (hbound : m * (v.valuation K (algebraMap A K e)).log.natAbs < m+n)
    (hside : OrdinaryInfinity.CoefficientSide (v.valuation K) (algebraMap A K e)
      (algebraMap A K w) (F.map (algebraMap A K)) m n) :
    ∃ u : Valuation (Ring e w F m n) ℤᵐ⁰,
      PoleClasses (A := A) u (endpoint e w F m n) (ratio e w F m n) m n ∧
      (∀ a : A, u (algebraMap A _ a) = v.valuation K (algebraMap A K a) ^ (m+n)) ∧
      (u (ratio e w F m n)).log = m * (v.valuation K (algebraMap A K e)).log ∧
      (u (endpoint e w F m n)).log = n * (v.valuation K (algebraMap A K e)).log := by
  let a := algebraMap A K e
  let b := algebraMap A K w
  let G := F.map (algebraMap A K)
  let P := ratioEliminant a b G m n
  let L := AdjoinRoot P
  have ha : a ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A K)).mpr he
  have hG : G.natDegree < n := natDegree_map_le.trans_lt hF
  have hcop := OrdinaryInfinity.coprime_constant_pole_of_prime (v.valuation K) hprime hm hpole hbound
  have hirr : Irreducible P := OrdinaryInfinity.irreducible_ratioEliminant (v.valuation K)
    hm hG ha hcop hside
  let : Fact (Irreducible P) := ⟨hirr⟩
  let hdeg := isMonicOfDegree_ratioEliminant a b G (m := m) hG
  let : FiniteDimensional K L := hdeg.monic.finite_adjoinRoot
  obtain ⟨hsep, _, q, hram, _, _⟩ :=
    OrdinaryInfinity.generic_field_at_infinity hp v hm hG ha hpole hprime hne hbound hside
  let : Algebra.IsSeparable K L := hsep
  let W := ↥(integralClosure V L)
  let : IsDedekindDomain W := integralClosure.isDedekindDomain V K L
  let : IsFractionRing W L := IsIntegralClosure.isFractionRing_of_finite_extension V K L W
  let : Module.Finite V W := IsIntegralClosure.finite V K L W
  let : Module.IsTorsionFree V L := Module.IsTorsionFree.trans_faithfulSMul V K L
  let : Module.IsTorsionFree V W := IsIntegralClosure.isTorsionFree V L
  let Q : HeightOneSpectrum W := ⟨q.1, q.property.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q.1⟩
  let : Q.asIdeal.LiesOver v.asIdeal := q.property.2
  obtain ⟨x, hxy, hrel, _, _⟩ := exists_comparison_endpoint a b G m n ha hm hG
  exact exists_presentation_pole_classes (v.valuation K) (Q.valuation L) e w F hprime
    (valuation_restricts_of_ramificationIdx v Q hram) hm hF he hcop hside hxy hrel

/-- Write an actual element of the ordinary affine algebra in its signed basis.
The coefficients of the positive endpoint powers are extended by zero past
their last slot, for use with natural-number-indexed pole inequalities. -/
theorem exists_signed_ratio_expansion {A : Type*} [CommRing A] [IsDomain A]
    (e w : A) (F : A[X]) {m n : ℕ} (he : e ≠ 0) (hm : 0 < m)
    (hF : F.natDegree < n) (g : Ring e w F m n) :
    let basis := signedBasis e w F he hm hF
    ∃ (p : A[X]) (c : ℕ → A), p.natDegree ≤ n ∧
      (∀ i : Fin (n + 1), p.coeff i = basis.repr g (Sum.inl i)) ∧
      (∀ j : Fin (m - 1), c j = basis.repr g (Sum.inr j)) ∧
      (∀ j, m - 1 ≤ j → c j = 0) ∧
      g = aeval (ratio e w F m n) p +
        ∑ j ∈ Finset.range (m - 1), algebraMap A _ (c j) * (endpoint e w F m n) ^ (j + 1) := by
  classical
  let basis := signedBasis e w F he hm hF
  let p : A[X] := ∑ i : Fin (n + 1), monomial (i : ℕ) (basis.repr g (.inl i))
  let c (j : ℕ) : A := if h : j < m - 1 then basis.repr g (.inr ⟨j,h⟩) else 0
  refine ⟨p, c, Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)), ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [p, finsetSum_coeff, coeff_monomial]
    simpa only [Fin.val_inj, Finset.mem_univ, ite_true, basis] using Finset.sum_ite_eq' (s := Finset.univ) (a := i)
      (fun j : Fin (n + 1) => basis.repr g (.inl j))
  · intro j
    simp [c, j.isLt, basis]
  · intro j hj
    simp [c, Nat.not_lt.mpr hj]
  · have h := (basis.sum_repr g).symm
    rw [Fintype.sum_sum_type] at h
    have hneg : (∑ j : Fin (m - 1), algebraMap A (Ring e w F m n) (basis.repr g (.inr j)) *
        endpoint e w F m n ^ (j.val + 1)) =
        ∑ j ∈ Finset.range (m - 1), algebraMap A _ (c j) * endpoint e w F m n ^ (j + 1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [c, Fin.is_lt]
    rw [← hneg]
    have hsmul (a : A) (z : Ring e w F m n) : a • z = algebraMap A _ a * z := Algebra.smul_def a z
    simp only [hsmul] at h
    simpa only [p, map_sum, aeval_monomial, basis, signedBasis, Module.Basis.coe_mk, signedPowers] using h


/-- A small nonzero element of the actual ordinary presentation has a ratio
polynomial after removing its lowest ratio power. The cutoff is the pole
of the endpoint. The remaining degree plus the extracted exponent is at
most `n`, with no residue-degree assumption. -/
theorem exists_ratio_polynomial_of_small_pole {A : Type*} [CommRing A] [IsDomain A]
    (e w : A) (F : A[X]) {m n : ℕ} (he : e ≠ 0) (hm : 0 < m) (hF : F.natDegree < n)
    (v : Valuation (Ring e w F m n) ℤᵐ⁰)
    (h : PoleClasses (A := A) v (endpoint e w F m n) (ratio e w F m n) m n)
    (hold : ∀ a : A, a ≠ 0 → 0 ≤ (v (algebraMap A _ a)).log)
    (hx : 0 ≤ (v (endpoint e w F m n)).log)
    {g : Ring e w F m n} (hg : g ≠ 0) (hcut : (v g).log < (v (endpoint e w F m n)).log) :
    ∃ (a : ℕ) (q : A[X]), q.coeff 0 ≠ 0 ∧ a + q.natDegree ≤ n ∧
      g = (ratio e w F m n)^a * aeval (ratio e w F m n) q := by
  classical
  let basis := signedBasis e w F he hm hF
  let x := endpoint e w F m n
  let y := ratio e w F m n
  obtain ⟨p, c, hd, _, hc, _, hex⟩ := exists_signed_ratio_expansion e w F he hm hF g
  have hsmul (a : A) (z : Ring e w F m n) : a • z = algebraMap A _ a * z := Algebra.smul_def a z
  have hsum : (∑ i, algebraMap A _ (basis.repr g i) * signedPowers x y m n i) = g := by
    simpa only [hsmul, basis, signedBasis, Module.Basis.coe_mk, x, y] using basis.sum_repr g
  have hterms (j : ℕ) (hj : j ∈ Finset.range (m-1)) (hcj : c j ≠ 0) :
      ((v (algebraMap A _ (c j))).log : ℝ) + (j+1 : ℕ) * ((v x).log : ℝ) ≤ (v g).log := by
    let i : Fin (m-1) := ⟨j, Finset.mem_range.mp hj⟩
    have hjc : c j = basis.repr g (.inr i) := hc i
    rw [hjc] at hcj ⊢
    have ht := term_pole_le_signed_sum hm h (basis.repr g) hcj
    rw [hsum] at ht
    simp only [signedPowers, map_pow, WithZero.log_pow, Int.nsmul_eq_mul] at ht
    exact_mod_cast ht
  obtain ⟨a, q, hq, hdegree, hfactor⟩ := exists_ratio_polynomial_of_small hg p
    (Finset.range (m-1)) c (fun a => ((v (algebraMap A _ a)).log : ℝ))
    (by exact_mod_cast hx : (0 : ℝ) ≤ (v x).log)
    (by exact_mod_cast hcut : ((v g).log : ℝ) < (v x).log)
    (fun a ha => by exact_mod_cast hold a ha) hterms hex
  exact ⟨a, q, hq, hdegree.trans_le hd, hfactor⟩

end HereditaryAtomicity.PrimeCounterexample.OrdinaryBasisSize

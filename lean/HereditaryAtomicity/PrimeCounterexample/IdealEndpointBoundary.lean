import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed
import HereditaryAtomicity.AffinePerfection.DegreeInfinity
import HereditaryAtomicity.ValuationProlongation
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The infinity valuation of the invertible-ideal seed

The base hyperplane degree counts t and all transverse variables equally.
After raising a term value to the ℓth power its weight is an integer.
The weights in the monic s-basis are distinct modulo ℓ.
-/

noncomputable section

open Polynomial
open scoped Polynomial WithZero
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed

variable (σ k : Type*) [Field k]

abbrev Parameters := MvPolynomial σ k
abbrev Coordinates (ℓ b : ℕ) := Seed (Parameters σ k) ℓ b

def coefficientDegree (q : (Parameters σ k)[X]) : ℕ :=
  ((MvPolynomial.optionEquivLeft k σ).symm q).totalDegree

variable {σ k} {ℓ b : ℕ}

structure IsBoundary {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation (Coordinates σ k ℓ b) Γ) : Prop where
  outside : 1 < v (t (Parameters σ k) ℓ b)
  coefficient : ∀ q : (Parameters σ k)[X], q ≠ 0 →
    v (AdjoinRoot.of _ q) = v (t (Parameters σ k) ℓ b) ^ coefficientDegree σ k q

/-- Prolong the hyperplane valuation to a field containing the actual seed.
The field can in particular be its fraction field. -/
theorem exists_boundary {L : Type*} [Field L] (hℓ : 0 < ℓ)
    (ι : Coordinates σ k ℓ b →+* L) (hι : Function.Injective ι) :
    ∃ W : ValuationSubring L, IsBoundary (W.valuation.comap ι) := by
  let E := MvPolynomial.optionEquivLeft k σ
  let P := MvPolynomial (Option σ) k
  let K := FractionRing P
  let T : P := MvPolynomial.X none
  let F := equation (Parameters σ k) ℓ b
  let φ : P →+* L := (ι.comp (AdjoinRoot.of F)).comp E.toRingEquiv.toRingHom
  have hdeg : 0 < F.degree := by
    rw [show F = equation (Parameters σ k) ℓ b from rfl, equation, degree_X_pow_sub_C hℓ]
    exact_mod_cast hℓ
  have hφ : Function.Injective φ := hι.comp
    ((AdjoinRoot.of.injective_of_monic_of_degree_pos (equation_monic _ hℓ) hdeg).comp E.injective)
  let j : K →+* L := IsFractionRing.lift hφ
  let v := AffinePerfection.degreeInfinity (Option σ) k (K := K)
  obtain ⟨W, hW⟩ := ValuationProlongation.exists_prolongation j v.valuationSubring
  have hequiv : v.IsEquiv (W.valuation.comap j) := by
    apply Valuation.isEquiv_of_val_le_one
    intro a
    change a ∈ v.valuationSubring ↔ j a ∈ W.valuation.valuationSubring
    rw [W.valuationSubring_valuation, ← hW]
    rfl
  let u := algebraMap P K
  have hpoly (q : P) (hq : q ≠ 0) :
      v (u q) = WithZero.exp (q.totalDegree : ℤ) := by
    exact (Valuation.extendToLocalization_apply_map_apply ..).trans
      (AffinePerfection.polynomialDegreeValuation_apply_of_ne_zero _ _ hq)
  have hT : v (u T) = WithZero.exp 1 := by
    rw [hpoly T (MvPolynomial.X_ne_zero none), MvPolynomial.totalDegree_X]; rfl
  have hju (q : P) : j (u q) = φ q := IsFractionRing.lift_algebraMap ..
  have hφT : φ T = ι (t _ ℓ b) := by
    change ι (AdjoinRoot.of F (E (MvPolynomial.X none))) = _
    rw [MvPolynomial.optionEquivLeft_X_none]; rfl
  refine ⟨W, ?_, ?_⟩
  · have h : 1 < v (u T) := by rw [hT, WithZero.one_lt_exp_iff]; decide
    have hh := hequiv.one_lt_iff_one_lt.mp h
    change 1 < W.valuation (j (u T)) at hh
    rwa [hju, hφT] at hh
  · intro q hq
    let c := E.symm q
    have hc : c ≠ 0 := (map_ne_zero_iff _ E.symm.injective).mpr hq
    have he : v (u c) = v ((u T) ^ c.totalDegree) := by
      rw [hpoly c hc, map_pow, hT, ← WithZero.exp_nsmul]
      congr 1
      simp
    have hh := hequiv.eq_iff.mp he
    change W.valuation (j (u c)) = W.valuation (j ((u T)^c.totalDegree)) at hh
    rw [map_pow, map_pow, hju, hju, hφT] at hh
    have hφc : φ c = ι (AdjoinRoot.of F q) := by
      change ι (AdjoinRoot.of F (E (E.symm q))) = _
      rw [E.apply_symm_apply]
    rwa [hφc] at hh

def normalForm (hℓ : 0 < ℓ) (z : Coordinates σ k ℓ b) : ((Parameters σ k)[X])[X] :=
  AdjoinRoot.modByMonicHom (equation_monic _ hℓ) z

def termWeight (q : ((Parameters σ k)[X])[X]) (j : ℕ) (ℓ b : ℕ) : ℕ :=
  coefficientDegree σ k (q.coeff j) * ℓ + j * b

def poleOrder (hℓ : 0 < ℓ) (z : Coordinates σ k ℓ b) : ℕ :=
  (normalForm hℓ z).support.sup (fun j => termWeight (normalForm hℓ z) j ℓ b)

private theorem normalForm_degree {z : Coordinates σ k ℓ b} (hℓ : 0 < ℓ) :
    (normalForm hℓ z).natDegree < ℓ := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [normalForm, AdjoinRoot.modByMonicHom_mk]
  have h := degree_modByMonic_lt f (equation_monic (Parameters σ k) (b := b) hℓ)
  rw [equation, degree_X_pow_sub_C hℓ] at h
  by_cases hr : f %ₘ equation (Parameters σ k) ℓ b = 0
  · simpa [hr] using hℓ
  · exact (Polynomial.natDegree_lt_iff_degree_lt hr).mpr h

private theorem normalForm_mk (hℓ : 0 < ℓ) (z : Coordinates σ k ℓ b) :
    AdjoinRoot.mk _ (normalForm hℓ z) = z :=
  AdjoinRoot.mk_leftInverse (equation_monic _ hℓ) z

private theorem weight_injective {q : ((Parameters σ k)[X])[X]} (hcop : b.Coprime ℓ)
    {i j : ℕ} (hi : i < ℓ) (hj : j < ℓ)
    (he : termWeight q i ℓ b = termWeight q j ℓ b) : i = j := by
  have hz := congrArg (fun n : ℕ => (n : ZMod ℓ)) he
  simp only [termWeight, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add] at hz
  have heq := ((ZMod.isUnit_iff_coprime b ℓ).mpr hcop).mul_right_cancel hz
  simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using congrArg ZMod.val heq

section Value

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation (Coordinates σ k ℓ b) Γ}

theorem IsBoundary.root_value (h : IsBoundary v) (hb : 1 < b) :
    v (s (Parameters σ k) ℓ b) ^ ℓ = v (t (Parameters σ k) ℓ b) ^ b := by
  rw [← map_pow, relation, v.map_sub_eq_of_lt_left, map_pow]
  rw [map_pow]
  simpa only [pow_one] using pow_lt_pow_right₀ h.outside hb

theorem IsBoundary.value_pow (h : IsBoundary v) (hℓ : 0 < ℓ) (hb : 1 < b)
    (hcop : b.Coprime ℓ) {z : Coordinates σ k ℓ b} (hz : z ≠ 0) :
    v z ^ ℓ = v (t _ ℓ b) ^ poleOrder hℓ z := by
  classical
  let q := normalForm hℓ z
  let T := t (Parameters σ k) ℓ b
  let S := s (Parameters σ k) ℓ b
  let term (i : ℕ) := AdjoinRoot.of (equation _ ℓ b) (q.coeff i) * S^i
  have hval (i : ℕ) (hi : i ∈ q.support) :
      v (term i) ^ ℓ = v T ^ termWeight q i ℓ b := by
    dsimp only [term, termWeight]
    rw [map_mul, map_pow, mul_pow, h.coefficient _ (mem_support_iff.mp hi),
      ← pow_mul, pow_right_comm (v S) i ℓ, h.root_value hb, ← pow_mul, mul_comm b i, pow_add]
  have hq : q ≠ 0 := by
    intro he
    have hx := normalForm_mk hℓ z
    change AdjoinRoot.mk _ q = z at hx
    rw [he, map_zero] at hx
    exact hz hx.symm
  obtain ⟨i, hi, himax⟩ := q.support.exists_max_image (fun j => termWeight q j ℓ b)
    (support_nonempty.mpr hq)
  have hsup : poleOrder hℓ z = termWeight q i ℓ b := by
    exact (Finset.sup_le himax).antisymm (Finset.le_sup (f := fun j => termWeight q j ℓ b) hi)
  have hsum : v z = v (term i) := by
    have hre : z = ∑ j ∈ q.support, term j := by
      rw [← normalForm_mk hℓ z]
      change AdjoinRoot.mk _ q = ∑ j ∈ q.support, term j
      rw [← AdjoinRoot.aeval_eq, aeval_def, eval₂_eq_sum, sum_def]
      rfl
    rw [hre]
    apply v.map_sum_eq_of_lt hi
    intro j hj
    obtain ⟨hj, hji⟩ := Finset.mem_sdiff.mp hj
    have hdeg : q.natDegree < ℓ := normalForm_degree hℓ
    have hw := lt_of_le_of_ne (himax _ hj) (fun e => hji (Finset.mem_singleton.mpr
      (weight_injective hcop ((le_natDegree_of_mem_supp _ hj).trans_lt hdeg)
        ((le_natDegree_of_mem_supp _ hi).trans_lt hdeg) e)))
    have hv := pow_lt_pow_right₀ h.outside hw
    rw [← hval j hj, ← hval i hi] at hv
    exact lt_of_not_ge (fun hh => (not_le_of_gt hv) (pow_le_pow_left₀ zero_le hh ℓ))
  rw [hsum, hval _ hi, hsup]

theorem IsBoundary.one_le (h : IsBoundary v) (hℓ : 0 < ℓ) (hb : 1 < b)
    (hcop : b.Coprime ℓ) {z : Coordinates σ k ℓ b} (hz : z ≠ 0) : 1 ≤ v z := by
  apply (one_le_pow_iff_of_nonneg zero_le hℓ.ne').mp
  rw [h.value_pow hℓ hb hcop hz]
  exact one_le_pow₀ h.outside.le

theorem IsBoundary.unit_value [IsDomain (Coordinates σ k ℓ b)] (h : IsBoundary v)
    (hℓ : 0 < ℓ) (hb : 1 < b) (hcop : b.Coprime ℓ) (u : (Coordinates σ k ℓ b)ˣ) :
    v u = 1 := by
  have hu := h.one_le hℓ hb hcop u.ne_zero
  have hi := h.one_le hℓ hb hcop u⁻¹.ne_zero
  have hp : v (u : Coordinates σ k ℓ b) * v (↑u⁻¹ : Coordinates σ k ℓ b) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  apply le_antisymm _ hu
  calc
    _ = v (u : Coordinates σ k ℓ b) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hi zero_le
    _ = 1 := hp

/-- Every prolongation assigns the same ordering to all nonzero affine elements. -/
theorem IsBoundary.value_le_iff (h : IsBoundary v) (hℓ : 0 < ℓ) (hb : 1 < b)
    (hcop : b.Coprime ℓ) {x y : Coordinates σ k ℓ b} (hx : x ≠ 0) (hy : y ≠ 0) :
    v x ≤ v y ↔ poleOrder hℓ x ≤ poleOrder hℓ y := by
  rw [← pow_le_pow_iff_left₀ (show 0 ≤ v x from zero_le) (show 0 ≤ v y from zero_le) hℓ.ne',
    h.value_pow hℓ hb hcop hx, h.value_pow hℓ hb hcop hy]
  exact (pow_right_strictMono₀ h.outside).le_iff_le

theorem IsBoundary.order_t (h : IsBoundary v) (hℓ : 0 < ℓ) (hb : 1 < b)
    (hcop : b.Coprime ℓ) : poleOrder hℓ (t (Parameters σ k) ℓ b) = ℓ :=
  (pow_right_strictMono₀ h.outside).injective
    (h.value_pow hℓ hb hcop (t_ne_zero (Parameters σ k) hℓ)).symm

theorem IsBoundary.order_s (h : IsBoundary v) (hℓ : 0 < ℓ) (hb : 1 < b)
    (hcop : b.Coprime ℓ) : poleOrder hℓ (s (Parameters σ k) ℓ b) = b := by
  have hh := h.root_value hb
  have hs : s (Parameters σ k) ℓ b ≠ 0 := by
    intro he
    rw [he, map_zero, zero_pow hℓ.ne'] at hh
    exact (pow_ne_zero _ (zero_lt_one.trans h.outside).ne') hh.symm
  exact (pow_right_strictMono₀ h.outside).injective ((h.value_pow hℓ hb hcop hs).symm.trans hh)

end Value

/-- Every seed element of order below ℓ belongs to the constant field,
including after geometric base change. -/
theorem eq_scalar_of_order_lt
    (hℓ : 0 < ℓ) (hℓb : ℓ ≤ b) {z : Coordinates σ k ℓ b} (hsmall : poleOrder hℓ z < ℓ) :
    ∃ c : k, z = scalars _ ℓ b (MvPolynomial.C c) := by
  classical
  by_cases hz0 : z = 0
  · exact ⟨0, by simp [hz0]⟩
  let q := normalForm hℓ z
  have hbound {i : ℕ} (hi : i ∈ q.support) : termWeight q i ℓ b < ℓ :=
    (Finset.le_sup (f := fun j => termWeight q j ℓ b) hi).trans_lt hsmall
  have hconst : q = C (q.coeff 0) := by
    apply Polynomial.ext
    intro i
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_C_succ]
      apply notMem_support_iff.mp
      intro hi
      have hl := hbound hi
      dsimp only [termWeight] at hl
      have hbi : b ≤ (i+1)*b := Nat.le_mul_of_pos_left _ (Nat.succ_pos i)
      omega
  have hc0 : q.coeff 0 ≠ 0 := by
    intro he
    have hzmk := normalForm_mk hℓ z
    change AdjoinRoot.mk _ q = z at hzmk
    rw [hconst, he, C_0, map_zero] at hzmk
    exact hz0 hzmk.symm
  have hdeg : coefficientDegree σ k (q.coeff 0) = 0 := by
    have hl := hbound (mem_support_iff.mpr hc0)
    simp only [termWeight, zero_mul, add_zero] at hl
    by_contra! hn
    exact (not_le_of_gt hl) (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn))
  let E := MvPolynomial.optionEquivLeft k σ
  let c := E.symm (q.coeff 0)
  have hC : c = MvPolynomial.C (c.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hqc : q.coeff 0 = C (MvPolynomial.C (c.coeff 0)) := by
    have hh := congrArg E hC
    simpa only [c, E, AlgEquiv.apply_symm_apply, MvPolynomial.optionEquivLeft_C] using hh
  have hzconst : z = scalars _ ℓ b (MvPolynomial.C (c.coeff 0)) := by
    rw [← normalForm_mk hℓ z]
    change AdjoinRoot.mk _ q = _
    rw [hconst, hqc, AdjoinRoot.mk_C]
    rfl
  exact ⟨c.coeff 0, hzconst⟩

/-- The origin kills both t and s. Hence a nonzero element of its ideal
has positive coefficient degree in slot zero or a positive s-exponent. -/
theorem markedIdeal_min_order {z : Coordinates σ k ℓ b} (hℓ : 0 < ℓ) (hℓb : ℓ ≤ b)
    (hz : z ∈ markedIdeal (Parameters σ k) ℓ b) (hz0 : z ≠ 0) : ℓ ≤ poleOrder hℓ z := by
  by_contra! hsmall
  obtain ⟨c,hc⟩ := eq_scalar_of_order_lt hℓ hℓb hsmall
  have he := (markedIdeal_eq_ker (Parameters σ k) hℓ (hℓ.trans_le hℓb)) ▸ hz
  change origin _ hℓ (hℓ.trans_le hℓb) z = 0 at he
  rw [hc, origin_scalars] at he
  exact hz0 (by rw [hc, he, map_zero])

theorem boundary_unique {L : Type*} [Field L] [Algebra (Coordinates σ k ℓ b) L]
    [IsFractionRing (Coordinates σ k ℓ b) L] [IsDomain (Coordinates σ k ℓ b)]
    (hℓ : 0 < ℓ) (hb : 1 < b) (hcop : b.Coprime ℓ)
    {V W : ValuationSubring L}
    (hV : IsBoundary (V.valuation.comap (algebraMap (Coordinates σ k ℓ b) L)))
    (hW : IsBoundary (W.valuation.comap (algebraMap (Coordinates σ k ℓ b) L))) : V = W := by
  let A := Coordinates σ k ℓ b
  let ι := algebraMap A L
  ext z
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective A z
  by_cases hx : x = 0
  · simp [hx]
  have hy0 := nonZeroDivisors.ne_zero hy
  have hιy : ι y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hy0
  have hiff (U : ValuationSubring L) :
      ι x / ι y ∈ U ↔ U.valuation (ι x) ≤ U.valuation (ι y) := by
    conv_lhs => rw [← U.valuationSubring_valuation, Valuation.mem_valuationSubring_iff, map_div₀]
    exact div_le_one₀ (pos_iff_ne_zero.mpr (U.valuation.ne_zero_iff.mpr hιy))
  exact (hiff V).trans ((hV.value_le_iff hℓ hb hcop hx hy0).trans
    ((hW.value_le_iff hℓ hb hcop hx hy0).symm.trans (hiff W).symm))

/-- The normalized affine valuation takes the exponential of integer pole
order. Half its logarithm is the manuscript's initial size function. -/
def weightedValuation (hℓ : 0 < ℓ) (hb : 1 < b) (hcop : b.Coprime ℓ) :
    Valuation (Coordinates σ k ℓ b) ℤᵐ⁰ := by
  classical
  let A := Coordinates σ k ℓ b
  let : IsDomain A := seed_domain (Parameters σ k) hℓ hb
  let E := FractionRing A
  let ι := algebraMap A E
  have hex := exists_boundary hℓ ι (IsFractionRing.injective A E)
  let W := hex.choose
  have h : IsBoundary (W.valuation.comap ι) := hex.choose_spec
  let v := W.valuation.comap ι
  refine { toFun := fun x => if x = 0 then 0 else WithZero.exp (poleOrder hℓ x : ℤ)
           map_zero' := by simp
           map_one' := ?_
           map_mul' := ?_
           map_add_le_max' := ?_ }
  · have ho : poleOrder hℓ (1 : A) = 0 := (pow_right_strictMono₀ h.outside).injective
      (by simpa only [map_one, one_pow, pow_zero] using (h.value_pow hℓ hb hcop (one_ne_zero (α := A))).symm)
    simp [ho]
  · intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    have hm : poleOrder hℓ (x*y) = poleOrder hℓ x + poleOrder hℓ y := by
      apply (pow_right_strictMono₀ h.outside).injective
      dsimp only
      rw [← h.value_pow hℓ hb hcop (mul_ne_zero hx hy), map_mul, mul_pow, pow_add,
        h.value_pow hℓ hb hcop hx, h.value_pow hℓ hb hcop hy]
    simp [hm, hx, hy]
  · intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hxy : x+y = 0
    · simp [hxy]
    simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_right hxy, le_max_iff, WithZero.exp_le_exp]
    have hle := le_max_iff.mp (v.map_add x y)
    exact_mod_cast hle.imp ((h.value_le_iff hℓ hb hcop hxy hx).mp) ((h.value_le_iff hℓ hb hcop hxy hy).mp)

theorem weightedValuation_apply {hℓ : 0 < ℓ} {hb : 1 < b} {hcop : b.Coprime ℓ}
    {z : Coordinates σ k ℓ b} (hz : z ≠ 0) :
    weightedValuation hℓ hb hcop z = WithZero.exp (poleOrder hℓ z : ℤ) := by
  classical
  change (if z = 0 then _ else _) = _
  simp [hz]

theorem weightedValuation_isBoundary (hℓ : 0 < ℓ) (hb : 1 < b) (hcop : b.Coprime ℓ) :
    IsBoundary (weightedValuation (σ := σ) (k := k) hℓ hb hcop) := by
  let A := Coordinates σ k ℓ b
  let : IsDomain A := seed_domain (Parameters σ k) hℓ hb
  let E := FractionRing A
  obtain ⟨_,h⟩ := exists_boundary hℓ (algebraMap A E) (IsFractionRing.injective A E)
  have ht := weightedValuation_apply (hℓ := hℓ) (hb := hb) (hcop := hcop) (t_ne_zero (Parameters σ k) hℓ)
  rw [h.order_t hℓ hb hcop] at ht
  constructor
  · rw [ht, WithZero.one_lt_exp_iff]
    exact_mod_cast hℓ
  · intro q hq
    have hg : 0 < (equation (Parameters σ k) ℓ b).degree := by
      rw [equation, degree_X_pow_sub_C hℓ]; exact_mod_cast hℓ
    have hq' := (map_ne_zero_iff _
      (AdjoinRoot.of.injective_of_monic_of_degree_pos (equation_monic _ hℓ) hg)).mpr hq
    have hv := (h.value_pow hℓ hb hcop hq').symm
    rw [h.coefficient _ hq, ← pow_mul] at hv
    rw [weightedValuation_apply hq', ht, (pow_right_strictMono₀ h.outside).injective hv,
      ← WithZero.exp_nsmul]
    congr 1

open scoped nonZeroDivisors in
/-- The normalized integer-valued infinity place on the seed fraction field. -/
def boundaryInfinity {L : Type*} [Field L] [IsDomain (Coordinates σ k ℓ b)]
    [Algebra (Coordinates σ k ℓ b) L] [IsFractionRing (Coordinates σ k ℓ b) L]
    (hℓ : 0 < ℓ) (hb : 1 < b) (hcop : b.Coprime ℓ) : Valuation L ℤᵐ⁰ :=
  (weightedValuation hℓ hb hcop).extendToLocalization (S := (Coordinates σ k ℓ b)⁰)
    (fun x hx => by
      change weightedValuation hℓ hb hcop x ≠ 0
      rw [weightedValuation_apply (nonZeroDivisors.ne_zero hx)]
      exact WithZero.exp_ne_zero) L

theorem boundaryInfinity_apply {L : Type*} [Field L] [IsDomain (Coordinates σ k ℓ b)]
    [Algebra (Coordinates σ k ℓ b) L] [IsFractionRing (Coordinates σ k ℓ b) L]
    (hℓ : 0 < ℓ) (hb : 1 < b) (hcop : b.Coprime ℓ) {z : Coordinates σ k ℓ b} (hz : z ≠ 0) :
    boundaryInfinity (σ := σ) (k := k) hℓ hb hcop (algebraMap _ L z) = WithZero.exp (poleOrder hℓ z : ℤ) := by
  rw [boundaryInfinity, Valuation.extendToLocalization_apply_map_apply, weightedValuation_apply hz]

/-- The marked ideal of the actual affine seed is nonprincipal in every
number of transverse variables and after every extension of constants. -/
theorem markedIdeal_not_principal (hℓ : 1 < ℓ) (hℓb : ℓ ≤ b) (hcop : b.Coprime ℓ) :
    ¬ (markedIdeal (Parameters σ k) ℓ b).IsPrincipal := by
  let A := Coordinates σ k ℓ b
  have hℓ0 : 0 < ℓ := Nat.zero_lt_one.trans hℓ
  have hb := hℓ.trans_le hℓb
  let : IsDomain A := seed_domain (Parameters σ k) hℓ0 hb
  let E := FractionRing A
  let ι := algebraMap A E
  obtain ⟨W, h⟩ := exists_boundary hℓ0 ι (IsFractionRing.injective A E)
  let v := W.valuation.comap ι
  intro hJ
  obtain ⟨z, hz⟩ := hJ.principal
  have hpow := markedIdeal_pow (Parameters σ k) hℓ0 hℓb
  rw [hz, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at hpow
  obtain ⟨u, hu⟩ := hpow
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_pow hℓ0.ne', zero_mul] at hu
    exact t_ne_zero (Parameters σ k) hℓ0 hu.symm
  have hp := congrArg v hu
  rw [map_mul, map_pow, h.unit_value hℓ0 hb hcop u, mul_one,
    h.value_pow hℓ0 hb hcop hz0] at hp
  have horder : poleOrder hℓ0 z = 1 :=
    (pow_right_strictMono₀ h.outside).injective (hp.trans (pow_one _).symm)
  have hmin := markedIdeal_min_order hℓ0 hℓb (hz ▸ Ideal.mem_span_singleton_self z) hz0
  omega

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed

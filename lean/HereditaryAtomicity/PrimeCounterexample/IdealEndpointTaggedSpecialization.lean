import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees
import HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointExponents

/-! # Simultaneous tagged specialization for the marked ideal

The old common label field determines a period for all its nonzero elements.
Choosing the marked exponent on this progression makes the two constant terms
agree at the geometric labels and over every subsequent choice of constants.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointTaggedSpecialization

open Polynomial IntermediateField Module MixedSpecialization MixedConstantChoice
open IdealEndpointFibreDegrees IdealEndpointGluing OrdinaryPresentation
open scoped Polynomial WithZero

variable {A k Ω : Type*} [CommRing A] [Field k] [Field Ω] [Algebra k Ω]

/-- The exponent is fixed using the old labels, before the cubic and its constants. -/
def labelPeriod (P : Labels A Ω) (k : Type*) [Field k] [Algebra k Ω] : ℕ :=
  Nat.card (coords P k P.points) - 1

/-- The old coordinate field contains at least two elements. -/
theorem labelPeriod_pos (P : Labels A Ω) (k : Type*) [Field k] [Algebra k Ω]
    [Finite k] [Algebra.IsAlgebraic k Ω] : 0 < labelPeriod P k := by
  let : FiniteDimensional k (coords P k P.points) := finite_coords P k P.points
  let : Finite (coords P k P.points) := Module.finite_of_finite k
  exact Nat.sub_pos_of_lt Finite.one_lt_card

/-- The label period is prime to the characteristic. -/
theorem labelPeriod_coprime (P : Labels A Ω) (k : Type*) [Field k] [Algebra k Ω]
    [Finite k] [Algebra.IsAlgebraic k Ω] (p : ℕ) [CharP k p] : p.Coprime (labelPeriod P k) := by
  let E := coords P k P.points
  let : FiniteDimensional k E := finite_coords P k P.points
  let : Finite E := Module.finite_of_finite k
  let : Fintype E := Fintype.ofFinite _
  let : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  obtain ⟨n, hp, hn⟩ := FiniteField.card E p
  have hperiod : labelPeriod P k = Fintype.card E - 1 := by
    exact congrArg (fun d : ℕ => d - 1) Nat.card_eq_fintype_card
  have hpos := Fintype.one_lt_card (α := E)
  have hdiv : p ∣ Fintype.card E := hn ▸ dvd_pow_self p n.ne_zero
  apply hp.coprime_iff_not_dvd.mpr
  rw [hperiod]
  intro h
  have hdiff := Nat.dvd_sub hdiv h
  exact hp.not_dvd_one (by simpa only [show Fintype.card E - (Fintype.card E - 1) = 1 by omega] using hdiff)

/-- Arbitrarily large multiples of the label period can be taken prime to the
characteristic. Multiplication by the fixed marked exponent preserves this property. -/
theorem exists_marked_exponents (P : Labels A Ω) (k : Type*) [Field k] [Algebra k Ω]
    [Finite k] [Algebra.IsAlgebraic k Ω] (p : ℕ) [CharP k p] {ℓ : ℕ}
    (hℓ : p.Coprime ℓ) (bound : ℕ) :
    ∃ q : ℕ, bound < q ∧ labelPeriod P k ∣ q ∧ p.Coprime (ℓ*q) := by
  have hp := CharP.char_is_prime k p
  have hcop := labelPeriod_coprime P k p
  have hpos := labelPeriod_pos P k
  let a := 1 + p * bound
  have ha : p.Coprime a := (Nat.coprime_add_mul_left_right p 1 bound).2 (Nat.coprime_one_right _)
  refine ⟨labelPeriod P k * a, ?_, dvd_mul_right _ _, hℓ.mul_right (hcop.mul_right ha)⟩
  have hb : bound ≤ p * bound := Nat.le_mul_of_pos_left _ hp.pos
  have hmul : a ≤ labelPeriod P k * a := Nat.le_mul_of_pos_left _ (by omega)
  exact lt_of_lt_of_le (by dsimp [a]; omega) hmul

/-- The finite-field power identity continues to hold in the actual singleton
label field after every extension of the constants. -/
theorem point_pow_eq_one (P : Labels A Ω) [Finite k] [Algebra.IsAlgebraic k Ω]
    (K : IntermediateField k Ω) (u : P.points) (a : A) {q : ℕ}
    (hq : labelPeriod P k ∣ q) (ha : point P K u.val a ≠ 0) :
    point P K u.val a ^ q = 1 := by
  let E := coords P k P.points
  let : FiniteDimensional k E := finite_coords P k P.points
  let : Finite E := Module.finite_of_finite k
  let : Fintype E := Fintype.ofFinite _
  let b : E := ⟨u.val a, eval_mem P k u.property a⟩
  have hb : b ≠ 0 := by
    intro h
    apply ha
    exact Subtype.ext (congrArg (fun z : E => (z : Ω)) h)
  have hpow : b ^ labelPeriod P k = 1 := by
    simpa only [labelPeriod, Nat.card_eq_fintype_card] using FiniteField.pow_card_sub_one_eq_one b hb
  obtain ⟨t, rfl⟩ := hq
  have H := congrArg (fun z : E => (z : Ω)) hpow
  change u.val a ^ labelPeriod P k = 1 at H
  apply Subtype.ext
  change u.val a ^ (labelPeriod P k * t) = 1
  rw [pow_mul, H, one_pow]

/-- At a nonzero label both chosen powers of its value are one. At a zero label
both presentations already use the endpoint polynomial. -/
theorem protectedPolynomial_eq_taggedFibre {L ι : Type*} [Field L] [Fintype ι]
    (H W : L) (h : ι → L) (slot : ι → ℕ) (c₀ c₁ c₂ c₃ : L) {m ℓ q : ℕ} (n : ℕ)
    (hm : m = ℓ*q) (hH : H ≠ 0 → H^q = 1) :
    protectedPolynomial H H W (MixedOrdinary.taggedTail h slot c₀ c₁ c₂ c₃) m n q =
      taggedFibre H W h slot c₀ c₁ c₂ c₃ m n := by
  classical
  by_cases he : H = 0
  · simp only [protectedPolynomial, taggedFibre, ite_eq_left he]
  · have hHm : H^m = 1 := by rw [hm, Nat.mul_comm ℓ, pow_mul, hH he, one_pow]
    simp only [protectedPolynomial, taggedFibre, ite_eq_right he, eliminant, ratioEliminant, hHm, hH he]

/-- The marked polynomial over the singleton label field belonging to the selected constants. -/
def markedSheet (P : Labels A Ω) (K : IntermediateField k Ω) (c : Parameters K)
    (m n q : ℕ) (u : P.points) : (coords P K {u.val})[X] :=
  let v := point P K u.val
  let φ := algebraMap K (coords P K {u.val})
  protectedPolynomial (v P.e) (v P.e) (v P.w)
    (MixedOrdinary.taggedTail (fun j : P.slots => v (P.tags j)) Subtype.val
      (φ c.1) (φ c.2.1) (φ c.2.2.1) (φ c.2.2.2)) m n q

/-- The selected tagged sheet and the actual marked sheet agree in the same
field. Thus the existing reservation contains precisely the required roots. -/
theorem markedSheet_eq_sheet (P : Labels A Ω) [Finite k] [Algebra.IsAlgebraic k Ω]
    (K : IntermediateField k Ω) (c : Parameters K) {m ℓ q : ℕ} (n : ℕ) (u : P.points)
    (hm : m = ℓ*q) (hq : labelPeriod P k ∣ q) :
    markedSheet P K c m n q u = sheet P K c m n u :=
  protectedPolynomial_eq_taggedFibre _ _ _ _ _ _ _ _ _ hm (point_pow_eq_one P K u P.e hq)

/-- Irreducibility of a selected ordinary sheet certifies the separable marked
sheet, and its roots belong to the reservation already made in that round. -/
theorem markedSheet_of_selected (P : Labels A Ω) [Finite k] [Algebra.IsAlgebraic k Ω]
    (K : IntermediateField k Ω) [FiniteDimensional k K] (c : Parameters K)
    {m ℓ q : ℕ} (n : ℕ) (u : P.points) (hm : m = ℓ*q) (hq : labelPeriod P k ∣ q)
    (hi : Irreducible (sheet P K c m n u)) :
    let G := markedSheet P K c m n q u
    Irreducible G ∧ G.Separable ∧ ∀ r : Ω, aeval r G = 0 → r ∈ reserve P K c m n := by
  let L := coords P K {u.val}
  let : Finite K := Module.finite_of_finite k
  let : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    fun x _ => (Algebra.IsIntegral.isIntegral (R := k) x).tower_top
  let : Finite L := Module.finite_of_finite K
  change Irreducible (markedSheet P K c m n q u) ∧ _
  rw [markedSheet_eq_sheet P K c n u hm hq]
  exact ⟨hi, PerfectField.separable_of_irreducible hi, fun _ => root_mem_reserve P K c m n u hi⟩

/-- One choice of genuine mixed-round weights gives the marked Newton side and
the tagged arithmetic fibre over every subsequent field of constants. -/
theorem exists_marked_weights (P : Labels A Ω) (k : Type*) [Field k] [Algebra k Ω]
    [Finite k] [Algebra.IsAlgebraic k Ω] {p ℓ : ℕ} [CharP k p]
    (J : Ideal A) (hJ : J^ℓ = Ideal.span {P.e}) (hp : p.Prime) (hℓ : ¬p ∣ ℓ)
    {C K : Type*} [Field C] [Field K] (α : A →+* K) (v : Valuation K ℤᵐ⁰)
    (hpole : 0 < (v (α P.e)).log) (F : K[X]) (φ : C →+* K) (hφ : ∀ x, v (φ x) ≤ 1)
    (i gen tag pole degree previous extra N : ℕ) (hN : 0 < N) (hgen : 8*gen ≤ N)
    (firstBound protect : ℕ) (secondBound : ℕ → ℕ) :
    ∃ S : MixedRoundPreparation.Weights p i gen tag pole degree previous extra,
      S.N = N ∧ ∃ q, labelPeriod P k ∣ q ∧ 0 < q ∧ S.m = ℓ*q ∧ firstBound < S.m ∧
        secondBound q < S.n ∧ S.m*protect < S.m+S.n ∧ J^S.m = Ideal.span {P.e^q} ∧
        IdealEndpointExponents.MarkedExponents v (α P.e) (α P.w) F φ p ℓ q S.n ∧
        ∀ (L : IntermediateField k Ω) (c : Parameters L) (u : P.points),
          markedSheet P L c S.m S.n q u = sheet P L c S.m S.n u := by
  obtain ⟨S,hN',q,ht,hq,hm,hm₀,hn,hprotect,hpow,hside⟩ :=
    IdealEndpointExponents.exists_marked_weights J hJ hp hℓ (labelPeriod P k)
      (labelPeriod_coprime P k p) α v hpole F (α P.w) φ hφ
      i gen tag pole degree previous extra N hN hgen firstBound protect secondBound
  exact ⟨S,hN',q,ht,hq,hm,hm₀,hn,hprotect,hpow,hside,fun L c u => markedSheet_eq_sheet P L c S.n u hm ht⟩

/-- The numerical weight conditions give the required strict loss and the
top-slot lower bound when the normalized old marked size exceeds 7/16. -/
theorem marked_weight_fractions {p i gen slot oldPole degree previous extra : ℕ}
    (W : MixedRoundPreparation.Weights p i gen slot oldPole degree previous extra)
    {τ : ℝ} (hτ : (7:ℝ)/16 ≤ τ) :
    (7:ℝ)/8 < (W.n : ℝ)/(W.m+W.n) ∧
      1 < (W.n : ℝ)*((W.m : ℝ)/(W.m+W.n))*τ := by
  have hpow : 8 ≤ 2^(i+4) := (show 8 ≤ 2^4 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hl : 8*W.m < W.m+W.n := (Nat.mul_le_mul_right W.m hpow).trans_lt W.loss
  have hmN := W.m_large
  have hm : (3:ℝ) ≤ W.m := by exact_mod_cast (show 3 ≤ W.m by omega)
  have hM : (0:ℝ) < W.m + W.n := by linarith [Nat.cast_nonneg (α := ℝ) W.n]
  have hlR : 8*(W.m : ℝ) < W.m+W.n := by exact_mod_cast hl
  have hf : (7:ℝ)/8 < (W.n : ℝ)/(W.m+W.n) :=
    (lt_div_iff₀ hM).2 (by linarith)
  refine ⟨hf, ?_⟩
  calc
    (1:ℝ) < (7/8)*3*(7/16) := by norm_num
    _ ≤ ((W.n : ℝ)/(W.m+W.n)) * W.m * τ := by
      gcongr
    _ = _ := by ring

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointTaggedSpecialization

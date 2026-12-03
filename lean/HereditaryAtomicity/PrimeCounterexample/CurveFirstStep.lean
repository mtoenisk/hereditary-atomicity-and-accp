import HereditaryAtomicity.CharTwoCounterexample.InfinityTower
import HereditaryAtomicity.PrimeCounterexample.SmoothCurve
import HereditaryAtomicity.CharTwoCounterexample.StageUnion
import HereditaryAtomicity.PrimeCounterexample.OrdinaryBasisSize
import HereditaryAtomicity.PrimeCounterexample.OrdinarySmooth
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.ReduceModChar

/-!
# The first fixed-field ordinary step in characteristic two

Fixed-field interpolation produces a degree-53 finite, smooth ordinary extension of
the affine line. Binary Frobenius certificates prove the degree-50 and degree-53
fibres irreducible. The signed basis gives the degree of the function field,
and the unique prime at infinity gives the two normalized pole sizes.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CurveFirstStep

open Polynomial
open scoped Polynomial

noncomputable section

def fibreZero : (ZMod 2)[X] := X^50 + X^4 + X^3 + X^2 + 1
def fibreOne : (ZMod 2)[X] := X^53 + X^10 + X^4 + X^3 + 1


/-- Finite-field irreducibility from one Frobenius divisibility test and
coprimeness tests for the maximal proper divisors of the degree. -/
theorem irreducible_of_frobenius_tests {k : Type*} [Field k] [Finite k] {f : k[X]}
    {n : ℕ} (hn : 0 < n) (hdeg : f.natDegree = n)
    (hfull : f ∣ X ^ (Nat.card k) ^ n - X)
    (hproper : ∀ q : ℕ, Nat.Prime q → q ∣ n →
      IsCoprime f (X ^ (Nat.card k) ^ (n / q) - X)) : Irreducible f := by
  have hf : 0 < f.natDegree := hdeg ▸ hn
  have hne : f ≠ 0 := fun h => by simp [h] at hf
  obtain ⟨g, hg, hgf⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos f hf) hne
  have hd : g.natDegree ∣ n := hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (hgf.trans hfull)
  suffices hge : n ≤ g.natDegree from
    (associated_of_dvd_of_natDegree_le hgf hne (hdeg ▸ hge)).irreducible_iff.mp hg
  by_contra! hlt
  obtain ⟨c, hc⟩ := hd
  have hc1 : c ≠ 1 := fun h => by simp [h] at hc; omega
  obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd hc1
  have hqn : q ∣ n := hc ▸ hqc.trans (dvd_mul_left _ _)
  have hmul : g.natDegree * q ∣ n := hc ▸ Nat.mul_dvd_mul_left _ hqc
  have hdiv : g.natDegree ∣ n / q := (Nat.dvd_div_iff_mul_dvd hqn).mpr (Nat.mul_comm _ _ ▸ hmul)
  exact hg.not_isUnit ((hproper q hq hqn).isUnit_of_dvd' hgf
    (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hdiv))

/-- The degree-50 test only needs the two Frobenius indices 25 and 10. -/
theorem irreducible_of_binary_tests_50 {f : (ZMod 2)[X]} (hn : f.natDegree = 50)
    (h : f ∣ X ^ 2 ^ 50 - X) (h25 : IsCoprime f (X ^ 2 ^ 25 - X))
    (h10 : IsCoprime f (X ^ 2 ^ 10 - X)) : Irreducible f := by
  apply irreducible_of_frobenius_tests (by decide : 0 < 50) hn (by rwa [Nat.card_zmod])
  intro q hq hq50
  change q ∣ 2 * 5 ^ 2 at hq50
  rcases hq.dvd_mul.mp hq50 with h2 | h5
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp h2
    simpa only [Nat.card_zmod, show 50 / 2 = 25 by decide] using h25
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h5)
    simpa only [Nat.card_zmod, show 50 / 5 = 10 by decide] using h10

/-- The degree-53 test only needs exclusion of rational roots. -/
theorem irreducible_of_binary_tests_53 {f : (ZMod 2)[X]} (hn : f.natDegree = 53)
    (h : f ∣ X ^ 2 ^ 53 - X) (h1 : IsCoprime f (X ^ 2 - X)) : Irreducible f := by
  apply irreducible_of_frobenius_tests (by decide : 0 < 53) hn (by rwa [Nat.card_zmod])
  intro q hq hq53
  obtain rfl := ((Nat.dvd_prime (by decide : Nat.Prime 53)).mp hq53).resolve_left hq.ne_one
  rw [Nat.card_zmod, Nat.div_self (by decide : 0 < 53), pow_one]
  exact h1

/-- The interpolation coefficients on the affine line with coordinate `X`. -/
def theta (b : ℕ) : (ZMod 2)[X] :=
  if b = 1 ∨ b = 7 then X
  else if b = 2 ∨ b = 3 ∨ b = 4 then X + 1 else 0

/-- The lower terms in the ratio variable. -/
def lowerPhi : ((ZMod 2)[X])[X] :=
  C ((theta 7) ^ 2) * X ^ 7 + C ((theta 4) ^ 2) * X ^ 4 +
    C ((theta 3) ^ 2) * X ^ 3 + C ((theta 2) ^ 2) * X ^ 2 + C ((theta 1) ^ 2) * X

/-- The polynomial in the ratio variable before specializing the old coordinate. -/
def phi : ((ZMod 2)[X])[X] := X ^ 50 + lowerPhi

theorem lowerPhi_degree : lowerPhi.natDegree < 50 := by
  unfold lowerPhi
  compute_degree!

/-- The two-relation affine algebra with endpoint `x` and ratio `y`. -/
abbrev FirstRing := OrdinaryPresentation.Ring (X : (ZMod 2)[X]) 1 lowerPhi 3 50

/-- The signed powers give the actual rank-53 basis over the polynomial seed. -/
def firstBasis : Module.Basis (Fin 51 ⊕ Fin 2) ((ZMod 2)[X]) FirstRing :=
  OrdinaryPresentation.signedBasis (m := 3) X 1 lowerPhi X_ne_zero (by decide) lowerPhi_degree

theorem first_finrank : Module.finrank ((ZMod 2)[X]) FirstRing = 53 := by
  rw [Module.finrank_eq_card_basis firstBasis]
  decide

/-- On the nonzero-ratio branch of the endpoint fibre, the equation is Φ+1. -/
theorem phi_at_zero :
    (phi + 1).map (evalRingHom (0 : ZMod 2)) = fibreZero := by
  simp [phi, lowerPhi, theta, fibreZero, add_assoc]

/-- Elimination of x from xy=z gives y³(Φ+1)+z³. Specializing z=1
gives the degree-53 equation for the complete fibre. -/
theorem eliminant_at_one :
    (X ^ 3 * (phi + 1) + C ((X : (ZMod 2)[X]) ^ 3)).map
      (evalRingHom (1 : ZMod 2)) = fibreOne := by
  simp [phi, lowerPhi, theta, fibreOne, CharTwo.add_self_eq_zero]
  ring

/-- At both protected points the interpolated values give precisely the two
free coefficients requested in each slot. -/
theorem theta_at_endpoints {b : ℕ} (hb : 1 ≤ b) (ht : b ≤ 48) :
    ((theta b).eval 0, (theta b).eval 1) = (fibreZero.coeff b, fibreOne.coeff (3 + b)) := by
  by_cases hs : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 7
  · rcases hs with (rfl | rfl | rfl | rfl | rfl) <;>
      norm_num [theta, fibreZero, fibreOne, coeff_X_pow, coeff_one, CharTwo.add_self_eq_zero]
  · have ⟨h0, h1, h2, h3, h4, h7, h50, h53, h10, h4'⟩ :
        b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 2 ∧ b ≠ 3 ∧ b ≠ 4 ∧ b ≠ 7 ∧ b ≠ 50 ∧
          3 + b ≠ 53 ∧ 3 + b ≠ 10 ∧ 3 + b ≠ 4 := by omega
    simp [theta, fibreZero, fibreOne, coeff_X_pow, coeff_one, h0, h1, h2, h3, h4, h7, h50,
      h53, h10, h4']

/-- In the normalization λ=8 deg, this is the ordinary-step inequality
53 λ(θ_b²) ≤ (50-b)·3·λ(z), including empty coefficient slots. -/
theorem theta_pole_bound (b : ℕ) :
    53 * (8 * ((theta b) ^ 2).natDegree) ≤ (50 - b) * 24 := by
  unfold theta
  split_ifs with hs ht
  · rw [natDegree_X_pow]
    omega
  · rw [natDegree_pow, natDegree_add_one, natDegree_X]
    omega
  · simp

theorem degree_zero_fibre : fibreZero.natDegree = 50 := by
  unfold fibreZero
  compute_degree!

theorem degree_one_fibre : fibreOne.natDegree = 53 := by
  unfold fibreOne
  compute_degree!

namespace Binary

variable {R : Type*} [CommRing R]

/-- Evaluate the binary coefficient string by Horner's rule. -/
private def eval (x : R) : ℕ → R :=
  Nat.binaryRec (motive := fun _ => R) 0 fun b _ acc => (if b then 1 else 0) + x * acc

@[simp] private theorem eval_zero (x : R) : eval x 0 = 0 := rfl

private theorem eval_bit (x : R) (b : Bool) (a : ℕ) :
    eval x (Nat.bit b a) = (if b then 1 else 0) + x * eval x a := by
  apply Nat.binaryRec_eq
  left
  simp

@[simp] private theorem eval_one (x : R) : eval x 1 = 1 := by
  change eval x (Nat.bit true 0) = 1
  rw [eval_bit]
  simp

@[simp] private theorem eval_two (x : R) : eval x 2 = x := by
  change eval x (Nat.bit false 1) = x
  rw [eval_bit]
  simp

private theorem eval_xor [CharP R 2] (x : R) (a b : ℕ) :
    eval x (a ^^^ b) = eval x a + eval x b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit u a ih =>
    rw [← b.bit_testBit_zero_shiftRight_one]
    generalize b.testBit 0 = v
    generalize b >>> 1 = n
    rw [Nat.xor_bit, eval_bit, eval_bit, eval_bit, ih, mul_add]
    rw [add_add_add_comm (if u then 1 else 0) _ (if v then 1 else 0)]
    cases u <;> cases v <;> simp [CharTwo.add_self_eq_zero]

private theorem eval_shift (x : R) (a k : ℕ) :
    eval x (a <<< k) = x ^ k * eval x a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.shiftLeft_succ]
    change eval x (Nat.bit false (a <<< k)) = _
    rw [eval_bit, ih, pow_succ']
    simp [mul_assoc]

/-- Carryless multiplication, using only the low `fuel` bits of `a`. -/
private def mulAux (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => if a = 0 then 0 else
      (if a.testBit 0 then b else 0) ^^^ ((mulAux b k (a >>> 1)) <<< 1)

private theorem eval_mulAux [CharP R 2] (x : R) (b k a : ℕ) (ha : a < 2^k) :
    eval x (mulAux b k a) = eval x a * eval x b := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    simp [this, mulAux]
  | succ k ih =>
    by_cases h : a = 0
    · simp [h, mulAux]
    have hhalf : a >>> 1 < 2^k := by
      rw [Nat.shiftRight_one, Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using ha
    simp only [mulAux, h, ↓reduceIte, eval_xor, eval_shift, pow_one, ih _ hhalf]
    conv_rhs => rw [← a.bit_testBit_zero_shiftRight_one, eval_bit]
    cases a.testBit 0 <;> simp [add_mul, mul_assoc]

private def multiply (a b : ℕ) : ℕ :=
  mulAux b (a.log2 + 1) a

private theorem eval_multiply [CharP R 2] (x : R) (a b : ℕ) :
    eval x (multiply a b) = eval x a * eval x b := by
  exact eval_mulAux x b _ a Nat.lt_log2_self

/-- Cancel candidate leading coefficients by multiples of the modulus, from
the highest considered shift down to the constant shift. -/
private def reduce (f d : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => reduce f d k (if a.testBit (d+k) then a ^^^ (f <<< k) else a)

private theorem eval_reduce [CharP R 2] (x : R) (f d k a : ℕ) (hf : eval x f = 0) :
    eval x (reduce f d k a) = eval x a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [reduce, ih]
    split
    · simp [eval_xor, eval_shift, hf]
    · rfl

private def frobCode (f d : ℕ) : ℕ → ℕ
  | 0 => 2
  | n+1 => let a := frobCode f d n
           reduce f d d (multiply a a)

private theorem eval_frobCode [CharP R 2] (x : R) (f d n : ℕ) (hf : eval x f = 0) :
    eval x (frobCode f d n) = x^(2^n) := by
  induction n with
  | zero => simp [frobCode]
  | succ n ih => rw [frobCode, eval_reduce _ _ _ _ _ hf, eval_multiply, ih, pow_succ, pow_mul, sq]


private theorem map_eval {S : Type*} [CommRing S] (φ : R →+* S) (x : R) (a : ℕ) :
    φ (eval x a) = eval (φ x) a := by
  induction a using Nat.binaryRec with
  | zero => simp
  | bit b a ih => rw [eval_bit, eval_bit]; cases b <;> simp [ih]

private theorem root_eval (f : (ZMod 2)[X]) (code : ℕ) (hc : eval X code = f) :
    eval (AdjoinRoot.root f) code = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_eval, hc, AdjoinRoot.mk_self]

private theorem dvd_from_frob (f : (ZMod 2)[X]) (code d n : ℕ)
    (hdeg : f.degree ≠ 0) (hc : eval X code = f) (he : frobCode code d n = 2) :
    f ∣ X^(2^n) - X := by
  let := AdjoinRoot.nontrivial f hdeg
  let : CharP (AdjoinRoot f) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot f)).injective 2
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_pow, AdjoinRoot.mk_X, ← eval_frobCode _ _ d _ (root_eval _ _ hc), he,
    eval_two, sub_self]

private theorem coprime_from_inverse (f : (ZMod 2)[X]) (code d n inv : ℕ)
    (hdeg : f.degree ≠ 0) (hc : eval X code = f)
    (hcInv : reduce code d d (multiply ((frobCode code d n) ^^^ 2) inv) = 1) :
    IsCoprime f (X^(2^n) - X) := by
  let := AdjoinRoot.nontrivial f hdeg
  let : CharP (AdjoinRoot f) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot f)).injective 2
  have hh := congrArg (eval (AdjoinRoot.root f)) hcInv
  rw [eval_reduce _ _ _ _ _ (root_eval _ _ hc), eval_multiply, eval_xor,
    eval_frobCode _ _ _ _ (root_eval _ _ hc), eval_two, ← CharTwo.sub_eq_add, eval_one] at hh
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (eval (AdjoinRoot.root f) inv)
  have hdiv : f ∣ 1 - g * (X^(2^n)-X) := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub, map_one, map_mul, map_sub, map_pow, AdjoinRoot.mk_X, hg, mul_comm, hh, sub_self]
  obtain ⟨u, hu⟩ := hdiv
  exact ⟨u, g, by rw [mul_comm u f, ← hu]; ring⟩

private def codeZero : ℕ := (1 <<< 50) ^^^ (1 <<< 4) ^^^ (1 <<< 3) ^^^ (1 <<< 2) ^^^ 1
private def codeOne : ℕ := (1 <<< 53) ^^^ (1 <<< 10) ^^^ (1 <<< 4) ^^^ (1 <<< 3) ^^^ 1

private theorem eval_codeZero : eval X codeZero = fibreZero := by
  simp only [codeZero, eval_xor, eval_shift, eval_one, mul_one, fibreZero]

private theorem eval_codeOne : eval X codeOne = fibreOne := by
  simp only [codeOne, eval_xor, eval_shift, eval_one, mul_one, fibreOne]

end Binary

open Binary

private theorem zero_degree_ne : fibreZero.degree ≠ 0 := by
  intro h
  have := natDegree_eq_of_degree_eq_some (show fibreZero.degree = (0 : ℕ) from h)
  have := degree_zero_fibre
  omega

private theorem one_degree_ne : fibreOne.degree ≠ 0 := by
  intro h
  have := natDegree_eq_of_degree_eq_some (show fibreOne.degree = (0 : ℕ) from h)
  have := degree_one_fibre
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem irreducible_zero : Irreducible fibreZero := by
  apply irreducible_of_binary_tests_50 degree_zero_fibre
  · exact dvd_from_frob _ codeZero 50 50 zero_degree_ne eval_codeZero (by decide +kernel)
  · exact coprime_from_inverse _ codeZero 50 25 101619392464613 zero_degree_ne eval_codeZero
      (by decide +kernel)
  · exact coprime_from_inverse _ codeZero 50 10 1080796063869667 zero_degree_ne eval_codeZero
      (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem irreducible_one : Irreducible fibreOne := by
  apply irreducible_of_binary_tests_53 degree_one_fibre
  · exact dvd_from_frob _ codeOne 53 53 one_degree_ne eval_codeOne (by decide +kernel)
  · exact coprime_from_inverse _ codeOne 53 1 4503599627369988 one_degree_ne eval_codeOne
      (by decide +kernel)

theorem disjoint_fibre_polynomials : IsCoprime fibreZero fibreOne := by
  apply IsCoprime.symm
  apply irreducible_one.coprime_iff_not_dvd.mpr
  intro h
  have hzero : fibreZero ≠ 0 := by
    intro he
    have hdeg := degree_zero_fibre
    simp [he] at hdeg
  have hle := natDegree_le_of_dvd h hzero
  rw [degree_zero_fibre, degree_one_fibre] at hle
  omega

/-- Two special fibres have disjoint roots after every extension of constants. -/
theorem separate_geometric_roots
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {x : E}
    (hx : aeval x fibreZero = 0) : aeval x fibreOne ≠ 0 := by
  intro hy
  have h := disjoint_fibre_polynomials.map (aeval x).toRingHom
  change IsCoprime (aeval x fibreZero) (aeval x fibreOne) at h
  rw [hx, hy] at h
  exact not_isCoprime_zero_zero h

/-- The nonzero sheets form residue fields of the prescribed distinct degrees. -/
theorem residue_fields :
    (IsField (AdjoinRoot fibreZero) ∧ Module.finrank (ZMod 2) (AdjoinRoot fibreZero) = 50) ∧
    (IsField (AdjoinRoot fibreOne) ∧ Module.finrank (ZMod 2) (AdjoinRoot fibreOne) = 53) := by
  let : Fact (Irreducible fibreZero) := ⟨irreducible_zero⟩
  let : Fact (Irreducible fibreOne) := ⟨irreducible_one⟩
  exact ⟨⟨Field.toIsField _, finrank_quotient_span_eq_natDegree.trans degree_zero_fibre⟩,
    ⟨Field.toIsField _, finrank_quotient_span_eq_natDegree.trans degree_one_fibre⟩⟩

/-- The coefficients of the non-leading tail admit their prescribed square roots. -/
theorem lowerPhi_coeff (i : ℕ) : lowerPhi.coeff i = (theta i)^2 := by
  simp only [lowerPhi, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X]
  by_cases h : i = 1 ∨ i = 7 ∨ i = 2 ∨ i = 3 ∨ i = 4
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [theta]
  · push Not at h
    simp [theta, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

/-- The coordinate of the affine line has nonzero differential at every geometric point. -/
theorem noncritical_coordinate (α : (ZMod 2)[X] →ₐ[ZMod 2] AlgebraicClosure (ZMod 2)) :
    ¬ OrdinaryPresentation.CriticalAt α X := by
  let := α.toRingHom.toAlgebra
  apply (OrdinaryPresentation.noncritical_iff_exists_derivation
    (k := ZMod 2) (K := AlgebraicClosure (ZMod 2)) X).mpr
  exact ⟨derivative', by simp⟩

/-- The explicit first affine curve is smooth over its fixed constant field. -/
theorem smooth_firstRing : Algebra.Smooth (ZMod 2) FirstRing := by
  let : Algebra.Smooth (ZMod 2) ((ZMod 2)[X]) := ⟨inferInstance, inferInstance⟩
  apply OrdinaryPresentation.smooth_of_protected_fibres (k := ZMod 2) 2 X 1 lowerPhi
    (by decide : 0 < 3) (by decide : 0 < 50) (by decide)
  · exact fun i => ⟨theta i, lowerPhi_coeff i⟩
  · simp
  · intro α hα
    constructor
    · simp [lowerPhi]
    · have h : X ^ 50 + lowerPhi.map α.toRingHom - C (α 1) =
          fibreZero.map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) := by
        simp [lowerPhi, fibreZero, theta, hα, CharTwo.sub_eq_add]
        ring
      rw [h]
      exact (PerfectField.separable_of_irreducible irreducible_zero).map
  · intro α _ hc
    exact (noncritical_coordinate α hc).elim

section GenericFibre

open OrdinaryPresentation

/-- A domain presentation embeds in the root algebra over the fraction field.
This retains the integral relations at all primes of the input ring. -/
theorem exists_injective_comparison {A K : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] (e w : A) (F : A[X]) {m n : ℕ}
    (he : e ≠ 0) (hm : 0 < m) (hF : F.natDegree < n) :
    let P := ratioEliminant (algebraMap A K e) (algebraMap A K w) (F.map (algebraMap A K)) m n
    ∃ φ : Ring e w F m n →ₐ[A] AdjoinRoot P, Function.Injective φ := by
  let a := algebraMap A K e
  let v := algebraMap A K w
  let G := F.map (algebraMap A K)
  have ha : a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr he
  have hG : G.natDegree < n := natDegree_map_le.trans_lt hF
  let P := ratioEliminant a v G m n
  let E := AdjoinRoot P
  let y := AdjoinRoot.root P
  obtain ⟨x, hxy, hrel, hgen, hdim⟩ := exists_comparison_endpoint a v G m n ha hm hG
  have hxyA : x * y = algebraMap A E e := by
    rw [IsScalarTower.algebraMap_apply A K E]
    exact hxy
  have hrelA : x ^ m + y ^ n + F.aeval y = algebraMap A E w := by
    rw [IsScalarTower.algebraMap_apply A K E, ← aeval_map_algebraMap K y F]
    exact hrel
  let φ := lift e w F m n x y hxyA hrelA
  have hli : LinearIndependent K (signedPowers x y m n) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank
      (span_signedPowers a v G x y hm hG hxy hrel hgen).ge (by simp [hdim]; omega)
  let b := signedBasis e w F he hm hF
  have hli' : LinearIndependent A (fun i => φ.toLinearMap (b i)) := by
    convert hli.restrict_scalars' A using 1
    funext i
    have hb : b i = signedPowers (endpoint e w F m n) (ratio e w F m n) m n i := by
      simp [b, signedBasis]
    rw [hb]
    rcases i with i | j <;> simp [signedPowers, φ]
  have hinj : Function.Injective φ.toLinearMap := by
    simpa only [b.constr_self] using b.injective_constr_of_linearIndependent (R₂ := A) hli'
  exact ⟨φ, fun _ _ h => hinj h⟩

/-- Monic specialization followed by Gauss's lemma lifts an irreducible fibre
to the function field. -/
theorem irreducible_over_fraction_of_specialization {A k K : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field k] [Field K] [Algebra A K] [IsFractionRing A K]
    (σ : A →+* k) {P : A[X]} (hmon : P.Monic) (hirr : Irreducible (P.map σ)) :
    Irreducible (P.map (algebraMap A K)) :=
  (hmon.irreducible_iff_irreducible_map_fraction_map).mp (hmon.irreducible_of_irreducible_map σ P hirr)

theorem map_ratioEliminant {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (e w : A) (F : A[X]) (m n : ℕ) :
    (ratioEliminant e w F m n).map f = ratioEliminant (f e) (f w) (F.map f) m n := by
  simp [ratioEliminant]

theorem isDomain_of_irreducible_generic {A K : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] (e w : A) (F : A[X]) {m n : ℕ}
    (he : e ≠ 0) (hm : 0 < m) (hF : F.natDegree < n)
    (hirr : Irreducible ((ratioEliminant e w F m n).map (algebraMap A K))) :
    IsDomain (Ring e w F m n) := by
  rw [map_ratioEliminant] at hirr
  let : Fact (Irreducible _) := ⟨hirr⟩
  obtain ⟨φ, hinj⟩ := exists_injective_comparison (K := K) e w F he hm hF
  exact Function.Injective.isDomain φ hinj

/-- The integral-coefficient ratio eliminant for `m = 3`, `n = 50`. -/
def firstEliminant : ((ZMod 2)[X])[X] := ratioEliminant X 1 lowerPhi 3 50

/-- The generic fibre polynomial over the rational function field. -/
def genericEliminant : (RatFunc (ZMod 2))[X] :=
  firstEliminant.map (algebraMap _ _)

theorem degree_firstEliminant : firstEliminant.IsMonicOfDegree 53 :=
  isMonicOfDegree_ratioEliminant X 1 lowerPhi lowerPhi_degree

theorem degree_genericEliminant : genericEliminant.IsMonicOfDegree 53 := by
  have h := degree_firstEliminant
  exact ⟨(h.monic.natDegree_map _).trans h.natDegree_eq, h.monic.map _⟩

theorem irreducible_genericEliminant : Irreducible genericEliminant := by
  apply irreducible_over_fraction_of_specialization (evalRingHom (1 : ZMod 2))
    degree_firstEliminant.monic
  have heq : firstEliminant = X ^ 3 * (phi + 1) + C ((X : (ZMod 2)[X]) ^ 3) := by
    simp only [firstEliminant, phi, ratioEliminant, CharTwo.sub_eq_add, map_one]; ring
  rw [heq, eliminant_at_one]
  exact irreducible_one

theorem separable_genericEliminant : genericEliminant.Separable :=
  OrdinaryInfinity.separable_of_not_dvd_natDegree (p := 2) irreducible_genericEliminant (by
    rw [degree_genericEliminant.natDegree_eq]
    decide)


theorem isDomain_firstRing : IsDomain FirstRing :=
  isDomain_of_irreducible_generic (K := RatFunc (ZMod 2)) X 1 lowerPhi X_ne_zero (by decide)
    lowerPhi_degree irreducible_genericEliminant

end GenericFibre

/-- The explicit smooth affine algebra is the normal, one-dimensional
model of its fraction field over the fixed finite field. -/
theorem firstRing_geometry :
    IsDedekindDomain FirstRing ∧ IsIntegrallyClosed FirstRing ∧
      ringKrullDim FirstRing = 1 ∧ Algebra.trdeg (ZMod 2) (FractionRing FirstRing) = 1 := by
  let : IsDomain FirstRing := isDomain_firstRing
  let : Algebra.Smooth (ZMod 2) FirstRing := smooth_firstRing
  let : Module.Free ((ZMod 2)[X]) FirstRing := Module.Free.of_basis firstBasis
  let : Module.Finite ((ZMod 2)[X]) FirstRing := Module.Finite.of_basis firstBasis
  let : Ring.DimensionLEOne FirstRing := Ring.DimensionLEOne.of_isIntegral ((ZMod 2)[X]) FirstRing
  let : IsDedekindDomain FirstRing :=
    isDedekindDomain_of_smooth_curve (ZMod 2) FirstRing
  have h := FaithfulSMul.algebraMap_injective ((ZMod 2)[X]) FirstRing
  exact ⟨inferInstance, inferInstance,
    CharTwoCounterexample.StageUnion.polynomialIntegral_ringKrullDim_eq_one _ _ h,
    CharTwoCounterexample.StageUnion.polynomialIntegral_fractionRing_trdeg _ _ h⟩

attribute [local instance] isDomain_firstRing smooth_firstRing

/-- The presentation is the integral closure of the polynomial seed inside the
degree-53 fraction field. -/
theorem firstRing_isIntegralClosure :
    IsIntegralClosure FirstRing ((ZMod 2)[X]) (FractionRing FirstRing) := by
  let : Module.Finite ((ZMod 2)[X]) FirstRing := Module.Finite.of_basis firstBasis
  exact isIntegralClosure_of_smooth_integral_curve
    (ZMod 2) ((ZMod 2)[X]) FirstRing (FractionRing FirstRing)


/-- A rational point on a normal affine domain identifies the constants in its
fraction field, because the minimal polynomial of each algebraic element
specializes to a polynomial with a rational root. -/
theorem full_constants_of_rational_point {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [IsIntegrallyClosed R] (point : R →ₐ[k] k) :
    algebraicClosure k (FractionRing R) = ⊥ := by
  apply bot_unique
  intro x hx
  have hix := mem_algebraicClosure_iff'.mp hx
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral R x from hix.tower_top)
  have hb : IsIntegral k b := isIntegral_algebraMap_iff.mp hix
  have hp : minpoly k b = minpoly k (point b) := by
    apply (minpoly.eq_iff_aeval_minpoly_eq_zero hb).mpr
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hb' := minpoly.aeval k b
  rw [hp, minpoly.eq_X_sub_C', map_sub, aeval_X, aeval_C, sub_eq_zero] at hb'
  exact IntermediateField.mem_bot.mpr ⟨point b,
    by rw [IsScalarTower.algebraMap_apply k R (FractionRing R), ← hb']⟩

/-- The point above the old zero with endpoint one and ratio zero. -/
def distinguishedPoint : FirstRing →ₐ[ZMod 2] ZMod 2 := by
  let := (evalRingHom (0 : ZMod 2)).toAlgebra
  let f := OrdinaryPresentation.lift (X : (ZMod 2)[X]) 1 lowerPhi 3 50 (1 : ZMod 2) 0
    (by change 1 * 0 = (X : (ZMod 2)[X]).eval 0; simp)
    (by simp [lowerPhi])
  exact { f.toRingHom with
    commutes' := fun c => DFunLike.congr_fun
      (Subsingleton.elim (f.toRingHom.comp (algebraMap (ZMod 2) FirstRing))
        (algebraMap (ZMod 2) (ZMod 2))) c }

theorem firstRing_full_constants :
    algebraicClosure (ZMod 2) (FractionRing FirstRing) = ⊥ := by
  let : IsIntegrallyClosed FirstRing := firstRing_geometry.2.1
  exact full_constants_of_rational_point distinguishedPoint


/-- The fraction field of the actual two-relation ring admits its function
field structure over `𝔽₂(z)`, of finite separable degree 53. -/
theorem exists_first_function_field :
    let B := FirstRing
    letI : IsDomain B := isDomain_firstRing
    let K := RatFunc (ZMod 2)
    ∃ _ : Algebra K (FractionRing B), IsScalarTower ((ZMod 2)[X]) K (FractionRing B) ∧
      Module.finrank K (FractionRing B) = 53 ∧ Algebra.IsSeparable K (FractionRing B) := by
  let A := (ZMod 2)[X]
  let B := FirstRing
  let K := RatFunc (ZMod 2)
  let L := FractionRing B
  let : IsDomain B := isDomain_firstRing
  let : Module.Free A B := Module.Free.of_basis firstBasis
  have hi : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A B L]
    exact (IsFractionRing.injective B L).comp (FaithfulSMul.algebraMap_injective A B)
  let ψ : K →+* L := IsFractionRing.lift hi
  let : Algebra K L := ψ.toAlgebra
  have ht : IsScalarTower A K L := .of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap hi a).symm
  have hd : Module.finrank K L = 53 :=
    (IsFractionRing.finrank_eq A K B L).trans first_finrank
  refine ⟨ψ.toAlgebra, ht, hd, ?_⟩
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
  apply (isSeparable_iff_finInsepDegree_eq_one K L).mpr
  obtain ⟨n, hn⟩ := finInsepDegree_eq_pow K L 2
  cases n with
  | zero => simpa using hn
  | succ n =>
    have h : 2 ∣ 53 := ⟨Field.finSepDegree K L * 2 ^ n, by
      rw [← hd, ← Field.finSepDegree_mul_finInsepDegree K L, hn, pow_succ]; ring⟩
    norm_num at h

open scoped WithZero

namespace AtInfinity

open OrdinaryInfinity OrdinaryPresentation
open FunctionField.Chart IsDedekindDomain
open CharTwoCounterexample

abbrev K := RatFunc (ZMod 2)
abbrev incl := algebraMap (ZMod 2)[X] K
abbrev zK : K := incl X
abbrev lowerK : K[X] := lowerPhi.map incl

private theorem lowerPhi_degree_le : lowerPhi.natDegree ≤ 7 := by
  unfold lowerPhi
  compute_degree

private theorem lowerPhi_coeff_degree (i : ℕ) (hi : i ≤ 7) :
    ((lowerPhi - C 1).coeff i).natDegree ≤ 2 := by
  simp only [lowerPhi, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  interval_cases i <;> norm_num [theta]

private theorem first_side (v : Valuation K ℤᵐ⁰)
    (hv : ∀ (p : (ZMod 2)[X]), p ≠ 0 → (v (incl p)).log = p.natDegree) :
    CoefficientSide v zK 1 lowerK 3 50 := by
  have hx : (v zK).log = 1 := by simpa using hv X X_ne_zero
  apply coefficientSide_of_pole_bounds v (by decide) (RatFunc.algebraMap_ne_zero X_ne_zero)
  intro b hb
  have hc : (lowerK - C 1).coeff b = incl ((lowerPhi - C 1).coeff b) := by
    change ((lowerPhi.map incl - C 1).coeff b) = _
    rw [← coeff_map, Polynomial.map_sub, map_C, map_one, map_one, map_one]
  have hn : (lowerPhi - C 1).coeff b ≠ 0 := by
    intro h
    exact (mem_support_iff.mp hb) (by rw [hc,h,map_zero])
  have hi : b ≤ 7 := (le_natDegree_of_mem_supp b hb).trans <| by
    simpa only [natDegree_sub_C] using
      (natDegree_map_le.trans lowerPhi_degree_le : lowerK.natDegree ≤ 7)
  rw [hc, hv _ hn, hx]
  have hleaf := lowerPhi_coeff_degree b hi
  have hbnd : 43 ≤ 50-b := by omega
  apply (le_div_iff₀ (by norm_num)).mpr
  push_cast
  exact_mod_cast (by omega : ((lowerPhi-C 1).coeff b).natDegree * 53 ≤ (50-b)*3)

local instance : DecidableEq K := Classical.decEq _

abbrev firstInfinity := (InfinityTower.seedInfinity (ZMod 2)).point
abbrev firstVal := firstInfinity.valuation K

private theorem firstVal_log (p : (ZMod 2)[X]) (hp : p ≠ 0) :
    (firstVal (incl p)).log = p.natDegree := by
  let a := Units.mk0 (incl p) (RatFunc.algebraMap_ne_zero hp)
  have h := OnePole.log_valuation_infty_eq_normDegree (ZMod 2) K
    (InfinityTower.seedInfinity (ZMod 2)) a
  simpa only [FunctionField.Chart.placeValuation, a, Units.val_mk0, Algebra.norm_self,
    MonoidHom.id_apply, RatFunc.intDegree_polynomial] using h

private theorem zK_log : (firstVal zK).log = 1 := by
  simpa using firstVal_log X X_ne_zero

private theorem lowerK_degree : lowerK.natDegree < 50 :=
  (natDegree_map_le.trans lowerPhi_degree_le).trans_lt (by decide)

private theorem zK_ne_zero : zK ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero

/-- The ratio field has one place over the seed infinity, totally ramified
of index 53, with residue degree one. -/
theorem first_generic_infinity :
    let E := AdjoinRoot (ratioEliminant zK 1 lowerK 3 50)
    Algebra.IsSeparable K E ∧ Module.finrank K E = 53 ∧
      ∃ q : firstInfinity.asIdeal.primesOver (integralClosure (infiniteIntegers (ZMod 2) K) E),
        q.1.ramificationIdx (infiniteIntegers (ZMod 2) K) = 53 ∧
        q.1.inertiaDeg (infiniteIntegers (ZMod 2) K) = 1 ∧
        ∀ q' : firstInfinity.asIdeal.primesOver (integralClosure (infiniteIntegers (ZMod 2) K) E),
          q' = q := by
  apply generic_field_at_infinity (by decide : Nat.Prime 2) firstInfinity
    (by decide) lowerK_degree zK_ne_zero
  · rw [zK_log]; decide
  · decide
  · decide
  · rw [zK_log]; decide
  · exact first_side _ firstVal_log

/-- The valuation on the explicit affine presentation restricts to polynomial
degree times 53. Scaling by 8/53 gives the endpoint and ratio sizes. -/
theorem first_affine_poles :
    let x := endpoint (X : (ZMod 2)[X]) 1 lowerPhi 3 50
    let y := ratio (X : (ZMod 2)[X]) 1 lowerPhi 3 50
    ∃ u : Valuation FirstRing ℤᵐ⁰,
      OrdinaryBasisSize.PoleClasses (A := (ZMod 2)[X]) u x y 3 50 ∧
      (∀ a : (ZMod 2)[X], a ≠ 0 → (u (algebraMap (ZMod 2)[X] FirstRing a)).log = 53*a.natDegree) ∧
      8 * ((u x).log : ℚ) / 53 = 400 / 53 ∧
      8 * ((u y).log : ℚ) / 53 = 24 / 53 := by
  have hpos : 0 < (firstVal zK).log.natAbs := by rw [zK_log]; decide
  have hbound : 3 * (firstVal zK).log.natAbs < 3 + 50 := by rw [zK_log]; decide
  obtain ⟨u, hc, hold, hy, hx⟩ := OrdinaryBasisSize.exists_affine_boundary
    (K := K) (by decide : Nat.Prime 2) firstInfinity (X : (ZMod 2)[X]) 1 lowerPhi
    (by decide : 0 < 3) (lowerPhi_degree_le.trans_lt (by decide : 7 < 50))
    X_ne_zero hpos (by decide) (by decide) hbound (by simpa only [map_one] using first_side _ firstVal_log)
  refine ⟨u, hc, ?_, ?_, ?_⟩
  · intro a ha
    rw [hold, WithZero.log_pow, firstVal_log a ha, Int.nsmul_eq_mul]
    norm_num
  · rw [hx, zK_log]
    norm_num
  · rw [hy, zK_log]
    norm_num

end AtInfinity

end
end HereditaryAtomicity.PrimeCounterexample.CurveFirstStep

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CurveFirstStep

open MvPolynomial

/-- Eliminate the old coordinate z=xy. The two indices are x=false and y=true. -/
def planeEquation : MvPolynomial Bool (ZMod 2) :=
  let x := X false
  let y := X true
  x ^ 3 + y ^ 50 + (x * y) ^ 2 * y ^ 7 +
    (x * y + 1) ^ 2 * (y ^ 4 + y ^ 3 + y ^ 2) + (x * y) ^ 2 * y + 1

private theorem lowerPhi_aeval {S : Type*} [CommRing S] [Algebra (Polynomial (ZMod 2)) S] (y : S) :
    lowerPhi.aeval y = (algebraMap (Polynomial (ZMod 2)) S Polynomial.X)^2 * y^7 +
      (algebraMap (Polynomial (ZMod 2)) S Polynomial.X + 1)^2 * y^4 +
      (algebraMap (Polynomial (ZMod 2)) S Polynomial.X + 1)^2 * y^3 +
      (algebraMap (Polynomial (ZMod 2)) S Polynomial.X + 1)^2 * y^2 +
      (algebraMap (Polynomial (ZMod 2)) S Polynomial.X)^2 * y := by
  simp [lowerPhi, theta]

/-- The coordinates of the presented ordinary-step ring satisfy the eliminated equation. -/
theorem planeEquation_firstRing :
    let x := OrdinaryPresentation.endpoint Polynomial.X 1 lowerPhi 3 50
    let y := OrdinaryPresentation.ratio Polynomial.X 1 lowerPhi 3 50
    MvPolynomial.aeval (Bool.rec x y) planeEquation = (0 : FirstRing) := by
  dsimp only
  let x := OrdinaryPresentation.endpoint Polynomial.X 1 lowerPhi 3 50
  let y := OrdinaryPresentation.ratio Polynomial.X 1 lowerPhi 3 50
  have hxy : x * y = algebraMap (Polynomial (ZMod 2)) FirstRing Polynomial.X :=
    OrdinaryPresentation.mul_coordinates ..
  have he : x ^ 3 + y ^ 50 + lowerPhi.aeval y = 1 := by
    simpa using OrdinaryPresentation.coordinate_equation Polynomial.X 1 lowerPhi 3 50
  have hchar : (1 : FirstRing) + 1 = 0 := by
    simpa using congrArg (algebraMap (ZMod 2) FirstRing) (show (1 : ZMod 2) + 1 = 0 by decide)
  change MvPolynomial.aeval (Bool.rec x y) planeEquation = 0
  simp [planeEquation, hxy]
  rw [lowerPhi_aeval] at he
  linear_combination he + hchar

/-- The x-partial of the first-step equation is x². -/
theorem planeEquation_pderiv_x :
    pderiv false planeEquation = (X false) ^ 2 := by
  simp [planeEquation, pderiv_X]
  have : CharP (MvPolynomial Bool (ZMod 2)) 2 := inferInstance
  reduce_mod_char!

/-- The y-partial, including the terms away from the endpoint. -/
theorem planeEquation_pderiv_y :
    pderiv true planeEquation = (X false * X true) ^ 2 * X true ^ 6 +
      (X false * X true + 1) ^ 2 * X true ^ 2 + (X false * X true) ^ 2 := by
  simp [planeEquation, pderiv_X]
  have : CharP (MvPolynomial Bool (ZMod 2)) 2 := inferInstance
  reduce_mod_char!

/-- The defining polynomial and its two actual partial derivatives have
no common zero over any extension field of the prime field. -/
theorem no_singular_point {k : Type*} [Field k] [Algebra (ZMod 2) k]
    (point : Bool → k) (onCurve : aeval point planeEquation = 0) :
    aeval point (pderiv false planeEquation) ≠ 0 ∨
      aeval point (pderiv true planeEquation) ≠ 0 := by
  by_contra! h
  have hx : point false = 0 := by
    simpa [planeEquation_pderiv_x] using h.1
  have hy : point true = 0 := by
    simpa [planeEquation_pderiv_y, hx] using h.2
  simp [planeEquation, hx, hy] at onCurve

/-- The equation and its partial derivatives generate the unit ideal. -/
theorem jacobian_ideal_eq_top :
    Ideal.span ({planeEquation, pderiv false planeEquation, pderiv true planeEquation} :
      Set (MvPolynomial Bool (ZMod 2))) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  let := Ideal.Quotient.field M
  let φ := Ideal.Quotient.mkₐ (ZMod 2) M
  have zeros (f) (hf : f ∈ ({planeEquation, pderiv false planeEquation, pderiv true planeEquation} :
      Set (MvPolynomial Bool (ZMod 2)))) : aeval (φ ∘ X) f = 0 := by
    rw [← aeval_unique φ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span hf))
  exact (no_singular_point (φ ∘ X) (zeros _ (by simp))).elim
    (fun hn => hn (zeros _ (by simp))) (fun hn => hn (zeros _ (by simp)))

/-- The extension degree is prime and exceeds sixteen times the splitting exponent. -/
theorem parameter_conditions : Nat.Prime 53 ∧ 16 * 3 < 53 ∧ Nat.Coprime 3 2 ∧
    Nat.Coprime 53 (3 * 8) ∧ 53 - 3 = 50 := by decide

end HereditaryAtomicity.PrimeCounterexample.CurveFirstStep

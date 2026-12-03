import HereditaryAtomicity.DVRBase.SourceIntersection
import Mathlib.RingTheory.LocalRing.LocalSubring
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic

/-!
# Frobenius descent for the common-divisor cover

The raw common-divisor cover satisfies `B^L = H * B^n - a^n`. Away from the
zeros of `a`, one Frobenius power of `B` in a subring suffices to recover
`B` and its inverse. The proof works in a field of arbitrary dimension.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

variable {K : Type*} [Field K] (S : Subring K)
variable (p : ℕ) [Fact p.Prime] [CharP K p]

private theorem inverse_of_eliminant {x H t : K} {L n : ℕ}
    (hx : x ≠ 0) (ht : t ≠ 0) (hL : 0 < L) (hn : 0 < n)
    (he : x ^ L = H * x ^ n - t) (hxs : x ∈ S) (hHs : H ∈ S) (hti : t⁻¹ ∈ S) :
    x⁻¹ ∈ S := by
  let y := H * x ^ (n - 1) - x ^ (L - 1)
  have hy : y ∈ S := S.sub_mem (S.mul_mem hHs (S.pow_mem hxs _)) (S.pow_mem hxs _)
  have hxy : x * y = t := by
    dsimp [y]
    rw [mul_sub, mul_left_comm, mul_pow_sub_one hn.ne', mul_pow_sub_one hL.ne']
    linear_combination -he
  have h : x⁻¹ = y * t⁻¹ := by
    apply mul_left_cancel₀ hx
    rw [mul_inv_cancel₀ hx, ← mul_assoc, hxy, mul_inv_cancel₀ ht]
  rw [h]
  exact S.mul_mem hy hti

omit [CharP K p] in
private theorem mem_of_coprime_powers {x : K} {L : ℕ} (hx : x ≠ 0)
    (hcop : L.Coprime p) (hL : x ^ L ∈ S) (hpi : (x ^ p)⁻¹ ∈ S) :
    x ∈ S := by
  obtain ⟨m, _, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (Fact.out : p.Prime).one_lt
  let b := L * m / p
  have hexp : L*m = 1 + p*b := by
    simpa only [b, hm] using (Nat.mod_add_div (L*m) p).symm
  have hid : (x ^ L) ^ m * ((x ^ p)⁻¹) ^ b = x := by
    rw [← pow_mul, hexp, pow_add, pow_one, pow_mul, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hx)), mul_one]
  exact hid ▸ S.mul_mem (S.pow_mem hL _) (S.pow_mem hpi _)

private theorem frobenius_eliminant {x H t : K} {L n : ℕ}
    (he : x ^ L = H * x ^ n - t) (d : ℕ) :
    (x ^ (p ^ d)) ^ L = H ^ (p ^ d) * (x ^ (p ^ d)) ^ n - t ^ (p ^ d) := by
  simpa only [map_pow, map_sub, map_mul, iterateFrobenius_def] using
    congrArg (iterateFrobenius K p d) he

/-- Descend both a root of the eliminant and its inverse through a possibly
nonuniform purely inseparable extension of a subring. Only one Frobenius
power of the root is needed. -/
theorem mem_and_inv_mem_of_eliminant {x H t : K} {L n : ℕ} (d : ℕ)
    (hx : x ≠ 0) (ht : t ≠ 0) (hL : L.Coprime p) (hn : 0 < n) (hpn : p ∣ n)
    (he : x ^ L = H * x ^ n - t) (hH : H ∈ S) (hts : t ∈ S) (hti : t⁻¹ ∈ S)
    (hroot : x ^ (p ^ d) ∈ S) : x ∈ S ∧ x⁻¹ ∈ S := by
  have hLpos : 0 < L := by
    by_contra! h
    exact (Fact.out : p.Prime).ne_one (by simpa [Nat.eq_zero_of_le_zero h] using hL)
  induction d generalizing x H t with
  | zero =>
    have hxS : x ∈ S := by simpa using hroot
    exact ⟨hxS, inverse_of_eliminant S hx ht hLpos hn he hxS hH hti⟩
  | succ d ih =>
    have hep : (x ^ p) ^ L = H ^ p * (x ^ p) ^ n - t ^ p := by
      simpa only [pow_one] using frobenius_eliminant p he 1
    have hpow : (x ^ p) ^ (p ^ d) ∈ S := by
      simpa only [← pow_mul, ← pow_succ'] using hroot
    obtain ⟨hp, hpi⟩ := ih (pow_ne_zero p hx) (pow_ne_zero p ht) hep
      (S.pow_mem hH _) (S.pow_mem hts _) (by simpa only [← inv_pow] using S.pow_mem hti p) hpow
    obtain ⟨m, hm⟩ := hpn
    have hxn : x ^ n ∈ S := by rw [hm, pow_mul]; exact S.pow_mem hp m
    have hxS := mem_of_coprime_powers S p hx hL (by rw [he]; exact S.sub_mem (S.mul_mem hH hxn) hts) hpi
    exact ⟨hxS, inverse_of_eliminant S hx ht hLpos hn he hxS hH hti⟩

/-- In the actual raw cover `BC=a`, `H=1+h^(p^s)-h`, inverting the
single old coefficient `a^Q` in the subring puts the common factor and
every residual `f/B` in that subring. -/
theorem raw_factor_and_divisions_mem {a h B C : K} {s Q L n : ℕ}
    (ha : a ≠ 0) (hBC : B * C = a) (hL : ¬ p ∣ L) (hn : 0 < n)
    (hpQ : p ∣ Q) (hQn : Q ∣ n) (hQ : a ^ Q ∈ S) (hiQ : (a ^ Q)⁻¹ ∈ S)
    (hh : h ∈ S) (hroot : ∃ d : ℕ, B ^ (p ^ d) ∈ S)
    (he : B ^ L = (1 + h ^ (p ^ s) - h) * B ^ n - a ^ n) :
    B ∈ S ∧ B⁻¹ ∈ S ∧ ∀ f ∈ S, (f : K) / B ∈ S := by
  obtain ⟨d, hd⟩ := hroot
  obtain ⟨m, hm⟩ := hQn
  have hH := S.sub_mem (S.add_mem S.one_mem (S.pow_mem hh (p ^ s))) hh
  have hconst : a ^ n ∈ S := by rw [hm, pow_mul]; exact S.pow_mem hQ m
  have hinv : (a ^ n)⁻¹ ∈ S := by rw [hm, pow_mul, ← inv_pow]; exact S.pow_mem hiQ m
  obtain ⟨hB, hi⟩ := mem_and_inv_mem_of_eliminant S p d
    (left_ne_zero_of_mul (hBC.trans_ne ha)) (pow_ne_zero _ ha)
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hL).symm hn (hpQ.trans ⟨m,hm⟩)
    he hH hconst hinv hd
  exact ⟨hB, hi, fun f hf => (div_eq_mul_inv f B).symm ▸ S.mul_mem hf hi⟩

/-- The local-to-global test uses the maximal localizations of the subring
inside the ambient field, including when its fraction field is smaller. -/
private theorem mem_of_all_stalks {x : K}
    (h : ∀ M : MaximalSpectrum S, x ∈ (LocalSubring.ofPrime S M.asIdeal).toSubring) : x ∈ S := by
  let I := DVRBase.denominatorIdeal S x
  have hI : I = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, hle⟩ := I.exists_le_maximal hn
    let M : MaximalSpectrum S := ⟨m,hm⟩
    let T := (LocalSubring.ofPrime S M.asIdeal).toSubring
    obtain ⟨⟨a,d⟩, he⟩ := IsLocalization.surj M.asIdeal.primeCompl (⟨x,h M⟩ : T)
    apply d.property (hle ?_)
    change ((d : S) : K) * x ∈ S
    have he' : x * ((d : S) : K) = (a : K) := congrArg Subtype.val he
    rw [mul_comm, he']
    exact a.property
  have hone : (1 : S) ∈ I := I.eq_top_iff_one.mp hI
  change (1 : K) * x ∈ S at hone
  simpa only [one_mul] using hone

/-- The exceptional local condition at the nonnormal point and the raw cover give an
actual common divisor in the original subring. A single old power `a^Q`
serves the entire set of elements. -/
theorem raw_factor_and_divisions_global (D : Subring K) {a h B C : K} {s Q L n : ℕ}
    (F : Set K) (hF : F ⊆ S) (hdivide : ∀ f ∈ F, f / a ∈ D)
    (ha : a ≠ 0) (hBC : B * C = a) (hBD : B ∈ D) (hCD : C ∈ D)
    (hL : ¬ p ∣ L) (hn : 0 < n) (hpQ : p ∣ Q) (hQn : Q ∣ n) (hQ : a ^ Q ∈ S)
    (hh : h ∈ S) (hroot : ∃ d : ℕ, B ^ (p ^ d) ∈ S)
    (he : B ^ L = (1 + h ^ (p ^ s) - h) * B ^ n - a ^ n)
    (hmarked : ∀ M : MaximalSpectrum S, (⟨a ^ Q, hQ⟩ : S) ∈ M.asIdeal →
      D ≤ (LocalSubring.ofPrime S M.asIdeal).toSubring) :
    B ∈ S ∧ ∀ f ∈ F, f / B ∈ S := by
  have hB0 := left_ne_zero_of_mul (hBC.trans_ne ha)
  have hC0 := right_ne_zero_of_mul (hBC.trans_ne ha)
  have hloc (M : MaximalSpectrum S) :
      let T := (LocalSubring.ofPrime S M.asIdeal).toSubring
      B ∈ T ∧ ∀ f ∈ F, f / B ∈ T := by
    let T := (LocalSubring.ofPrime S M.asIdeal).toSubring
    let u : S := ⟨a ^ Q, hQ⟩
    by_cases hm : u ∈ M.asIdeal
    · have hDT := hmarked M hm
      refine ⟨hDT hBD, fun f hf => ?_⟩
      have hdiv : f / B = (f / a) * C := by rw [← hBC]; field_simp
      rw [hdiv]
      exact hDT (D.mul_mem (hdivide f hf) hCD)
    · have hST := LocalSubring.le_ofPrime S M.asIdeal
      have hi : (a ^ Q)⁻¹ ∈ T := Submonoid.inv_mem_of_isUnit
        (IsLocalization.map_units T (⟨u,hm⟩ : M.asIdeal.primeCompl))
      obtain ⟨d, hd⟩ := hroot
      obtain ⟨hB, _, hdiv⟩ := raw_factor_and_divisions_mem T p ha hBC hL hn hpQ hQn
        (hST hQ) hi (hST hh) ⟨d,hST hd⟩ he
      exact ⟨hB, fun f hf => hdiv f (hST (hF hf))⟩
  exact ⟨mem_of_all_stalks S (fun M => (hloc M).1),
    fun f hf => mem_of_all_stalks S (fun M => (hloc M).2 f hf)⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

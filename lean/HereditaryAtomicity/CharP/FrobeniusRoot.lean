import Factorization.Hierarchy
import HereditaryAtomicity.PrincipalComponents
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.FractionalIdeal.Inverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Perfect
import Factorization.Hereditary

/-!
# Frobenius-root towers and nonatomic subrings

The proof constructs a tower of Frobenius roots and a nonatomic subring.
It uses unit decompositions, extraction of roots
and component transfer, followed by the construction of a Frobenius-divisible chain.

The final endpoints assume a domain of prime characteristic, dimension at most
one, perfect fraction field, no p-torsion in its class group, and a uniform
principal-power bound for all comaximal factors of one nonzero principal ideal
at a nonisolated maximal point. They prove failure of hereditary atomicity,
and failure of stalk ACCP when the relevant Frobenius collars are atomic.

`PC` and `PN` are element-level versions of (P) and the principal-neighborhood
basis condition (N). The early iteration lemmas take `ROOTPRIME` explicitly;
the final endpoints derive it. No UC construction is used. General topological
(N)/(FAC) interfaces and finite-character consequences are outside this module.
-/

open scoped nonZeroDivisors

namespace HereditaryAtomicity.CharP.FrobeniusRoot

open Factorization

/-! ## Stage 1a: the abstract iteration lemma -/

section Abstract

variable {D : Type*} {R : Type*} [CommMonoidWithZero R]

/-- Iterated roots inside a class give a tower. -/
theorem exists_root_tower (f : D → R) (C : D → Prop) (p : ℕ)
    (hroot : ∀ x, C x → ∃ y, C y ∧ Associated (f y ^ p) (f x))
    (x₀ : D) (h₀ : C x₀) :
    ∃ x : ℕ → D, x 0 = x₀ ∧ (∀ k, C (x k)) ∧
      ∀ k, Associated (f (x (k + 1)) ^ p) (f (x k)) := by
  classical
  choose g hgC hg using hroot
  let step : {z // C z} → {z // C z} := fun z => ⟨g z.1 z.2, hgC z.1 z.2⟩
  let tower : ℕ → {z // C z} := fun k => step^[k] ⟨x₀, h₀⟩
  refine ⟨fun k => (tower k).1, rfl, fun k => (tower k).2, fun k => ?_⟩
  have hk : tower (k + 1) = step (tower k) := Function.iterate_succ_apply' step k _
  show Associated (f (tower (k + 1)).1 ^ p) (f (tower k).1)
  rw [hk]
  exact hg _ _

/-- **Abstract iteration lemma.** If every element of a class has a `p`-th root
in the class up to units of `R` (`p ≥ 2`), and the class maps to nonzero
nonunits, then `R` fails ACCP as soon as the class is nonempty. -/
theorem not_wfDvdMonoid_of_iterated_roots (f : D → R) (C : D → Prop) (p : ℕ)
    (hp : 2 ≤ p)
    (hne : ∀ x, C x → f x ≠ 0) (hnu : ∀ x, C x → ¬ IsUnit (f x))
    (hroot : ∀ x, C x → ∃ y, C y ∧ Associated (f y ^ p) (f x))
    (x₀ : D) (h₀ : C x₀) :
    ¬ WfDvdMonoid R := by
  obtain ⟨x, -, hC, hx⟩ := exists_root_tower f C p hroot x₀ h₀
  apply Factorization.not_wfDvdMonoid_iff_exists_nonunit_chain.mpr
  choose u hu using hx
  refine ⟨fun k => f (x k), fun k => f (x (k + 1)) ^ (p - 1) * u k,
    fun k => hne _ (hC k), fun k => ?_, fun k => ?_⟩
  · intro hunit
    have h1 : IsUnit (f (x (k + 1)) ^ (p - 1)) := isUnit_of_mul_isUnit_left hunit
    have h2 : p - 1 ≠ 0 := by omega
    exact hnu _ (hC (k + 1)) ((isUnit_pow_iff h2).mp h1)
  · show f (x k) = f (x (k + 1)) * (f (x (k + 1)) ^ (p - 1) * ↑(u k))
    rw [← hu k]
    have hp' : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp', pow_succ']
    rw [mul_assoc]

end Abstract

/-! ## Element-level hypotheses -/

section Ring

variable {D : Type*} [CommRing D]

/-- Property (P) at `Q` for `x`, element form: every `t ∉ Q` admits a comaximal
factorization `x = c * d` with `c` a nonunit outside `Q`, comaximal with `t`. -/
def PC (Q : Ideal D) (x : D) : Prop :=
  ∀ t : D, t ∉ Q → ∃ c d : D, x = c * d ∧ IsCoprime c d ∧ ¬ IsUnit c ∧ c ∉ Q ∧ IsCoprime c t

/-- `Pic D[p] = 0`, integral-ideal form. -/
def PicPTorsionFree (D : Type*) [CommRing D] (p : ℕ) : Prop :=
  ∀ (I : Ideal D) (c : D), c ≠ 0 → I ^ p = Ideal.span {c} → I.IsPrincipal

/-- `x D_Q = y ^ p D_Q` with `y ∈ Q`, generators in `D`. -/
def StalkRoot (Q : Ideal D) (p : ℕ) (x y : D) : Prop :=
  y ∈ Q ∧ ∃ s t : D, s ∉ Q ∧ t ∉ Q ∧ t * y ^ p = s * x

end Ring

/-! ## Stage 1b: propagation of (P) through a stalk `p`-th root (Step 3 of RECUR) -/

section Propagation

variable {D : Type*} [CommRing D]

/-- `(A ⊔ B) ^ (n + 1) ≤ A ⊔ B ^ (n + 1)`. -/
theorem sup_pow_succ_le (A B : Ideal D) (n : ℕ) :
    (A ⊔ B) ^ (n + 1) ≤ A ⊔ B ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (A ⊔ B) ^ (n + 1 + 1) = (A ⊔ B) ^ (n + 1) * (A ⊔ B) := pow_succ _ _
      _ ≤ (A ⊔ B ^ (n + 1)) * (A ⊔ B) := Ideal.mul_mono_left ih
      _ ≤ A ⊔ B ^ (n + 1 + 1) := by
        rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul, pow_succ]
        refine sup_le (sup_le ?_ ?_) (sup_le ?_ le_sup_right)
        · exact le_sup_of_le_left Ideal.mul_le_right
        · exact le_sup_of_le_left Ideal.mul_le_right
        · exact le_sup_of_le_left Ideal.mul_le_left

/-- `c = a c ^ 2 + b y ^ p` iterates to `c ∈ (c ^ (n+1), y ^ p)`. -/
theorem exists_pow_combination {c Y a b : D} (h : c = a * c ^ 2 + b * Y) (n : ℕ) :
    ∃ α β : D, c = α * c ^ (n + 1) + β * Y := by
  induction n with
  | zero => exact ⟨1, 0, by ring⟩
  | succ n ih =>
    obtain ⟨α, β, hαβ⟩ := ih
    refine ⟨α * a, α * b * c ^ n + β, ?_⟩
    have hc : c ^ (n + 1) = a * c ^ (n + 2) + b * c ^ n * Y := by
      calc c ^ (n + 1) = c ^ n * c := pow_succ _ _
        _ = c ^ n * (a * c ^ 2 + b * Y) := by rw [← h]
        _ = a * c ^ (n + 2) + b * c ^ n * Y := by ring
    rw [hc] at hαβ
    linear_combination hαβ

variable [IsDomain D]

/-- **Component transfer** (the algebraic core of the recursive step).
If `t y ^ p = s x` (so `x D_Q = y ^ p D_Q` when `s, t ∉ Q`), and `x = c d` is a
comaximal factorization with `c` comaximal to `s` and `t`, then `(c, y) ^ p = (c)`,
and `Pic D[p] = 0` makes `(c, y) = (c')`: `y = c' d'` comaximally with `c' ^ p ~ c`.
No dimension, topology or prime ideal is involved. -/
theorem component_transfer {p : ℕ} (hp : 0 < p) (hPic : PicPTorsionFree D p)
    {x y s t c d : D} (hx : x ≠ 0) (h : t * y ^ p = s * x)
    (hxcd : x = c * d) (hcd : IsCoprime c d) (hcs : IsCoprime c s) (hctt : IsCoprime c t) :
    ∃ (c' d' : D) (u : Dˣ), y = c' * d' ∧ IsCoprime c' d' ∧ c' ^ p * u = c := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hx (by simpa using hxcd)
  have hcy : c ∣ y ^ p := by
    apply hctt.dvd_of_dvd_mul_left
    rw [h, hxcd]
    exact ⟨s * d, by ring⟩
  obtain ⟨e, he⟩ := hcy
  have hte : t * e = s * d := by
    apply mul_left_cancel₀ hc0
    calc c * (t * e) = t * (c * e) := by ring
      _ = t * y ^ p := by rw [he]
      _ = s * x := h
      _ = c * (s * d) := by rw [hxcd]; ring
  have hce : IsCoprime c e := by
    have : IsCoprime c (t * e) := by rw [hte]; exact hcs.mul_right hcd
    exact this.of_mul_right_right
  let I : Ideal D := Ideal.span {c} ⊔ Ideal.span {y}
  have hyI : y ∈ I := Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)
  have hcI : c ∈ I := Ideal.mem_sup_left (Ideal.mem_span_singleton_self c)
  have hIp : I ^ p = Ideal.span {c} := by
    apply le_antisymm
    · obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
      refine (sup_pow_succ_le _ _ n).trans (sup_le le_rfl ?_)
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton, he]
      exact dvd_mul_right c e
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      obtain ⟨a, b, hab⟩ := hce
      have h2 : c = a * c ^ 2 + b * y ^ p := by
        rw [he]; linear_combination (-c) * hab
      obtain ⟨α, β, hαβ⟩ := exists_pow_combination h2 (p - 1)
      have hp1 : p - 1 + 1 = p := by omega
      rw [hp1] at hαβ
      rw [hαβ]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hcI p))
        (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hyI p))
  obtain ⟨c', hc'⟩ := (hPic I c hc0 hIp).principal
  have hassoc : Associated (c' ^ p) c := by
    apply Ideal.span_singleton_eq_span_singleton.mp
    rw [← Ideal.span_singleton_pow, ← hIp, hc']
  obtain ⟨u, hu⟩ := hassoc
  have hy' : c' ∣ y := by
    have : y ∈ Ideal.span {c'} := by
      have := hyI; rw [hc'] at this; simpa using this
    exact Ideal.mem_span_singleton.mp this
  obtain ⟨d', hd'⟩ := hy'
  have hc'0 : c' ^ p ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hu; exact hc0 hu.symm
  refine ⟨c', d', u, hd', ?_, hu⟩
  have hdp : d' ^ p = (u : D) * e := by
    apply mul_left_cancel₀ hc'0
    calc c' ^ p * d' ^ p = y ^ p := by rw [hd', mul_pow]
      _ = c * e := he
      _ = c' ^ p * ((u : D) * e) := by rw [← hu]; ring
  have hcu' : IsCoprime c (u : D) := ⟨0, ((u⁻¹ : Dˣ) : D), by simp⟩
  have h1 : IsCoprime c ((u : D) * e) := hcu'.mul_right hce
  rw [← hdp, ← hu] at h1
  have h2 : IsCoprime (c' ^ p) (d' ^ p) := h1.of_mul_left_left
  exact (IsCoprime.pow_right_iff hp).mp ((IsCoprime.pow_left_iff hp).mp h2)

/-- **Step 3 of RECUR, element form** (component transfer for (P′)).  If `t y ^ p = s x`
with `s, t ∉ Q`, `x ≠ 0` and `Pic D[p] = 0`, then (P) passes from `x` to `y`. -/
theorem pc_of_stalkRoot (Q : Ideal D) [hQ : Q.IsPrime] {p : ℕ} (hp : 0 < p)
    (hPic : PicPTorsionFree D p) {x y s t : D} (hx : x ≠ 0)
    (hs : s ∉ Q) (ht : t ∉ Q) (h : t * y ^ p = s * x) (hP : PC Q x) : PC Q y := by
  intro t₁ ht₁
  have ht₂ : t₁ * s * t ∉ Q := by
    intro hm
    rcases hQ.mem_or_mem hm with hm | hm
    · rcases hQ.mem_or_mem hm with hm | hm
      · exact ht₁ hm
      · exact hs hm
    · exact ht hm
  obtain ⟨c, d, hxcd, hcd, hcu, hcQ, hct⟩ := hP _ ht₂
  have hct₁ : IsCoprime c t₁ := hct.of_mul_right_left.of_mul_right_left
  obtain ⟨c', d', u, hy, hc'd', hu⟩ := component_transfer hp hPic hx h hxcd hcd
    hct.of_mul_right_left.of_mul_right_right hct.of_mul_right_right
  refine ⟨c', d', hy, hc'd', ?_, ?_, ?_⟩
  · intro hunit
    exact hcu (hu ▸ (hunit.pow p).mul u.isUnit)
  · intro hmem
    exact hcQ (hu ▸ Q.mul_mem_right _ (Q.pow_mem_of_mem hmem p hp))
  · have : IsCoprime (c' ^ p) t₁ := by
      rw [← hu] at hct₁; exact hct₁.of_mul_left_left
    exact (IsCoprime.pow_left_iff hp).mp this

end Propagation


/-! ## Stage 1c: assembly of RECUR (a), ROOTPRIME as a hypothesis -/

section Assembly

variable {D : Type*} [CommRing D] [IsDomain D]

/-- The class of RECUR: nonzero elements of `Q` with (P) at `Q`. -/
def RecurClass (Q : Ideal D) (x : D) : Prop := x ≠ 0 ∧ x ∈ Q ∧ PC Q x

/-- One step of RECUR: ROOTPRIME supplies a stalk root, Step 3 keeps it in the class. -/
theorem recurClass_step (Q : Ideal D) [hQ : Q.IsPrime] {p : ℕ} (hp : 0 < p)
    (hPic : PicPTorsionFree D p)
    (hrootprime : ∀ x, RecurClass Q x → ∃ y, StalkRoot Q p x y)
    (x : D) (hx : RecurClass Q x) : ∃ y, RecurClass Q y ∧ StalkRoot Q p x y := by
  obtain ⟨y, hyQ, s, t, hs, ht, h⟩ := hrootprime x hx
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h0 : s * x = 0 := by rw [← h, zero_pow hp.ne', mul_zero]
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact hs (h0 ▸ Q.zero_mem)
    · exact hx.1 h0
  exact ⟨y, ⟨hy0, hyQ, pc_of_stalkRoot Q hp hPic hx.1 hs ht h hx.2.2⟩, hyQ, s, t, hs, ht, h⟩

omit [IsDomain D] in
/-- `StalkRoot` is association in the actual localization `D_Q`. -/
theorem StalkRoot.associated (Q : Ideal D) [Q.IsPrime] {p : ℕ} {x y : D}
    (h : StalkRoot Q p x y) :
    Associated (algebraMap D (Localization.AtPrime Q) y ^ p)
      (algebraMap D (Localization.AtPrime Q) x) := by
  obtain ⟨-, s, t, hs, ht, hst⟩ := h
  let S := Localization.AtPrime Q
  have hs' : IsUnit (algebraMap D S s) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff S Q s).mpr hs
  have ht' : IsUnit (algebraMap D S t) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff S Q t).mpr ht
  have key : algebraMap D S y ^ p * algebraMap D S t = algebraMap D S x * algebraMap D S s := by
    have := congrArg (algebraMap D S) hst
    simp only [map_mul, map_pow] at this
    rw [mul_comm, this, mul_comm]
  exact (associated_mul_unit_left _ _ ht').symm.trans
    (key ▸ associated_mul_unit_left _ _ hs')

/-- **RECUR tower, element form**, from
any `x₀` with (P), with ROOTPRIME as a hypothesis. -/
theorem recur_tower (Q : Ideal D) [Q.IsPrime] {p : ℕ} (hp : 0 < p)
    (hPic : PicPTorsionFree D p)
    (hrootprime : ∀ x, RecurClass Q x → ∃ y, StalkRoot Q p x y)
    (x₀ : D) (h₀ : RecurClass Q x₀) :
    ∃ x : ℕ → D, x 0 = x₀ ∧ (∀ k, RecurClass Q (x k)) ∧
      ∀ k, StalkRoot Q p (x k) (x (k + 1)) := by
  classical
  choose g hgC hg using recurClass_step Q hp hPic hrootprime
  let step : {z // RecurClass Q z} → {z // RecurClass Q z} := fun z => ⟨g z.1 z.2, hgC z.1 z.2⟩
  let tower : ℕ → {z // RecurClass Q z} := fun k => step^[k] ⟨x₀, h₀⟩
  refine ⟨fun k => (tower k).1, rfl, fun k => (tower k).2, fun k => ?_⟩
  have hk : tower (k + 1) = step (tower k) := Function.iterate_succ_apply' step k _
  show StalkRoot Q p (tower k).1 (tower (k + 1)).1
  rw [hk]
  exact hg _ _

/-- **Recursive extraction of roots, element form.** `p ≥ 2`, `Pic D[p] = 0`,
ROOTPRIME as a hypothesis on the class, and one `x₀ ≠ 0` in `Q` with (P):
the actual stalk `D_Q` fails ACCP. -/
theorem recur_a (Q : Ideal D) [Q.IsPrime] {p : ℕ} (hp : 2 ≤ p)
    (hPic : PicPTorsionFree D p)
    (hrootprime : ∀ x, RecurClass Q x → ∃ y, StalkRoot Q p x y)
    (x₀ : D) (h₀ : RecurClass Q x₀) :
    ¬ WfDvdMonoid (Localization.AtPrime Q) := by
  let S := Localization.AtPrime Q
  have hinj : Function.Injective (algebraMap D S) :=
    IsLocalization.injective S (Ideal.primeCompl_le_nonZeroDivisors Q)
  refine not_wfDvdMonoid_of_iterated_roots (algebraMap D S) (RecurClass Q) p hp
    (fun x hx h => hx.1 (hinj (by rw [h, map_zero])))
    (fun x hx h => ((IsLocalization.AtPrime.isUnit_to_map_iff S Q x).mp h) hx.2.1)
    (fun x hx => ?_) x₀ h₀
  obtain ⟨y, hy, hxy⟩ := recurClass_step Q (by omega) hPic hrootprime x hx
  exact ⟨y, hy, hxy.associated Q⟩

end Assembly

/-! ## Stage 1d: interfaces — `Pic D[p] = 0` and (NI) -/

section Interfaces

variable {D : Type*} [CommRing D] [IsDomain D]

/-- Mathlib's class group (= `Pic D` for a domain, `ClassGroup.equivPic`) without
`p`-torsion gives the integral-ideal form used above. -/
theorem picPTorsionFree_of_classGroup {p : ℕ} (hp : 0 < p)
    (h : ∀ c : ClassGroup D, c ^ p = 1 → c = 1) : PicPTorsionFree D p := by
  intro I c hc hI
  let K := FractionRing D
  have hcK : algebraMap D K c ≠ 0 :=
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc))
  have hcf : IsUnit ((Ideal.span {c} : Ideal D) : FractionalIdeal D⁰ K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton]
    exact IsUnit.of_mul_eq_one _ (FractionalIdeal.spanSingleton_mul_inv K hcK)
  have hIu : IsUnit (I : FractionalIdeal D⁰ K) := by
    have : IsUnit ((I : FractionalIdeal D⁰ K) ^ p) := by
      rw [← FractionalIdeal.coeIdeal_pow, hI]; exact hcf
    exact (isUnit_pow_iff hp.ne').mp this
  have h1 : ClassGroup.mk K (hIu.unit ^ p) = 1 := by
    apply (ClassGroup.mk_eq_one_of_coe_ideal (I' := Ideal.span {c}) ?_).mpr ⟨c, hc, rfl⟩
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, ← FractionalIdeal.coeIdeal_pow, hI]
  rw [map_pow] at h1
  obtain ⟨x, -, hx⟩ :=
    (ClassGroup.mk_eq_one_of_coe_ideal (I' := I) (IsUnit.unit_spec hIu)).mp (h _ h1)
  exact ⟨⟨x, hx⟩⟩

/-- (NI) at `Q` for `a`, `h`, algebraic form: every `t ∉ Q` admits a comaximal
factorization `aD = I J` with `I ≠ D`, `I ⊄ Q`, `I + tD = D`, and `I ^ h`, `J ^ h`
principal.  (Nonisolatedness of `Q` in `V(a)` plus `h [I_U(a)] = 0`.) -/
def NIAlg (Q : Ideal D) (a : D) (h : ℕ) : Prop :=
  ∀ t : D, t ∉ Q → ∃ I J : Ideal D, I * J = Ideal.span {a} ∧ I ⊔ J = ⊤ ∧ I ≠ ⊤ ∧
    ¬ I ≤ Q ∧ I ⊔ Ideal.span {t} = ⊤ ∧ (I ^ h).IsPrincipal ∧ (J ^ h).IsPrincipal

/-- (NI) gives (P) at `a ^ h`. -/
theorem pc_pow_of_niAlg (Q : Ideal D) [hQ : Q.IsPrime] {a : D} {h : ℕ} (hh : 0 < h)
    (hNI : NIAlg Q a h) : PC Q (a ^ h) := by
  intro t ht
  obtain ⟨I, J, hIJ, hco, hItop, hIQ, hIt, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hNI t ht
  change I ^ h = Ideal.span {c} at hc
  change J ^ h = Ideal.span {d} at hd
  have hprod : Ideal.span {c * d} = Ideal.span {a ^ h} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← hc, ← hd, ← mul_pow, hIJ,
      Ideal.span_singleton_pow]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hprod
  refine ⟨c, d * u, by rw [← hu]; ring, ?_, ?_, ?_, ?_⟩
  · have h1 : IsCoprime (I ^ h) (J ^ h) := (Ideal.isCoprime_iff_sup_eq.mpr hco).pow
    rw [hc, hd, Ideal.isCoprime_span_singleton_iff] at h1
    exact h1.mul_right ⟨0, ((u⁻¹ : Dˣ) : D), by simp⟩
  · intro hunit
    apply hItop
    rw [eq_top_iff, ← Ideal.span_singleton_eq_top.mpr hunit, ← hc]
    exact Ideal.pow_le_self hh.ne'
  · intro hcQ
    apply hIQ
    apply Ideal.IsPrime.le_of_pow_le (n := h)
    rw [hc, Ideal.span_le, Set.singleton_subset_iff]
    exact hcQ
  · have h1 : IsCoprime (I ^ h) (Ideal.span {t}) :=
      (Ideal.isCoprime_iff_sup_eq.mpr hIt).pow_left
    rw [hc, Ideal.isCoprime_span_singleton_iff] at h1
    exact h1

/-- **RECUR (a) from (NI), element form**: `x₀ = a ^ h`. -/
theorem recur_a_of_niAlg (Q : Ideal D) [Q.IsPrime] {p : ℕ} (hp : 2 ≤ p)
    (hClass : ∀ c : ClassGroup D, c ^ p = 1 → c = 1)
    (hrootprime : ∀ x, RecurClass Q x → ∃ y, StalkRoot Q p x y)
    {a : D} (ha0 : a ≠ 0) (haQ : a ∈ Q) {h : ℕ} (hh : 0 < h) (hNI : NIAlg Q a h) :
    ¬ WfDvdMonoid (Localization.AtPrime Q) :=
  recur_a Q hp (picPTorsionFree_of_classGroup (by omega) hClass) hrootprime (a ^ h)
    ⟨pow_ne_zero _ ha0, Q.pow_mem_of_mem haQ h hh, pc_pow_of_niAlg Q hh hNI⟩

end Interfaces

/-! ## Stage 1e: RECUR (b) element form — a Frobenius-divisible chain in `D` -/

section ChainB

variable {D : Type*} [CommRing D] [IsDomain D]

/-- Principal-neighbourhood basis condition (N), element form: every `T ∉ Q` admits a comaximal factorization
`x = c d` with `c ∈ Q` comaximal with `T` (a principal component `I_U(x) = cD`
for a clopen neighbourhood `U ⊆ D(T)` of `Q` in `V(x)`). -/
def PN (Q : Ideal D) (x : D) : Prop :=
  ∀ T : D, T ∉ Q → ∃ c d : D, x = c * d ∧ IsCoprime c d ∧ c ∈ Q ∧ IsCoprime c T

omit [IsDomain D] in
theorem not_mem_mul3 (Q : Ideal D) [hQ : Q.IsPrime] {a b c : D}
    (ha : a ∉ Q) (hb : b ∉ Q) (hc : c ∉ Q) : a * b * c ∉ Q := by
  intro hm
  rcases hQ.mem_or_mem hm with hm | hm
  · rcases hQ.mem_or_mem hm with hm | hm
    · exact ha hm
    · exact hb hm
  · exact hc hm

/-- (N) propagates through a stalk root, as (P) does. -/
theorem pn_of_stalkRoot (Q : Ideal D) [hQ : Q.IsPrime] {p : ℕ} (hp : 0 < p)
    (hPic : PicPTorsionFree D p) {x y s t : D} (hx : x ≠ 0)
    (hs : s ∉ Q) (ht : t ∉ Q) (h : t * y ^ p = s * x) (hP : PN Q x) : PN Q y := by
  intro T hT
  obtain ⟨c, d, hxcd, hcd, hcQ, hct⟩ := hP _ (not_mem_mul3 Q hT hs ht)
  obtain ⟨c', d', u, hy, hc'd', hu⟩ := component_transfer hp hPic hx h hxcd hcd
    hct.of_mul_right_left.of_mul_right_right hct.of_mul_right_right
  refine ⟨c', d', hy, hc'd', ?_, ?_⟩
  · by_contra hc'
    have : c' ^ p * (u : D) ∉ Q := by
      intro hm
      rcases hQ.mem_or_mem hm with hm | hm
      · exact hc' (hQ.mem_of_pow_mem p hm)
      · exact hQ.ne_top (Q.eq_top_of_isUnit_mem hm u.isUnit)
    exact this (hu ▸ hcQ)
  · have : IsCoprime (c' ^ p) T := by
      have h1 := hct.of_mul_right_left.of_mul_right_left
      rw [← hu] at h1; exact h1.of_mul_left_left
    exact (IsCoprime.pow_left_iff hp).mp this

/-- The class for (b): nonzero, in `Q`, with (P) and (N). -/
def RecurClassB (Q : Ideal D) (x : D) : Prop := x ≠ 0 ∧ x ∈ Q ∧ PC Q x ∧ PN Q x

/-- **Construction of a Frobenius-divisible chain, element form.** Under `Pic D[p] = 0` and
ROOTPRIME (as a hypothesis), an `x₀` with (P) and (N) yields nonzero nonunits
`y n ∈ Q` with `y (n+1) ^ p ∣ y n` in `D` and `y 0 ∣ x₀`. -/
theorem recur_b_chain (Q : Ideal D) [hQ : Q.IsPrime] {p : ℕ} (hp : 0 < p)
    (hPic : PicPTorsionFree D p)
    (hrootprime : ∀ x, RecurClass Q x → ∃ y, StalkRoot Q p x y)
    (x₀ : D) (h₀ : RecurClassB Q x₀) :
    ∃ y : ℕ → D, y 0 ∣ x₀ ∧ ∀ n, y n ≠ 0 ∧ y n ∈ Q ∧ ¬ IsUnit (y n) ∧ y (n + 1) ^ p ∣ y n := by
  classical
  -- the tower, now carrying (N) as well
  have hstep : ∀ x, RecurClassB Q x → ∃ y, RecurClassB Q y ∧ StalkRoot Q p x y := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := recurClass_step Q hp hPic hrootprime x ⟨hx.1, hx.2.1, hx.2.2.1⟩
    obtain ⟨-, s, t, hs, ht, h⟩ := id hxy
    exact ⟨y, ⟨hy.1, hy.2.1, hy.2.2, pn_of_stalkRoot Q hp hPic hx.1 hs ht h hx.2.2.2⟩,
      hxy⟩
  choose g hgC hg using hstep
  let step : {z // RecurClassB Q z} → {z // RecurClassB Q z} := fun z => ⟨g z.1 z.2, hgC z.1 z.2⟩
  let tower : ℕ → {z // RecurClassB Q z} := fun k => step^[k] ⟨x₀, h₀⟩
  have hroot : ∀ k, StalkRoot Q p (tower k).1 (tower (k + 1)).1 := by
    intro k
    rw [show tower (k + 1) = step (tower k) from Function.iterate_succ_apply' step k _]
    exact hg _ _
  let x : ℕ → D := fun k => (tower k).1
  have hxC : ∀ k, RecurClassB Q (x k) := fun k => (tower k).2
  choose s t hs ht hst using fun k => (hroot k).2
  -- components of `x k` comaximal with `s k * t k`
  let P : ℕ → D × D → Prop := fun k cd =>
    x k = cd.1 * cd.2 ∧ IsCoprime cd.1 cd.2 ∧ cd.1 ∈ Q ∧ IsCoprime cd.1 (s k * t k)
  have hPstep : ∀ k (cd : D × D), P k cd → ∃ cd' : D × D, P (k + 1) cd' ∧ cd'.1 ^ p ∣ cd.1 := by
    rintro k ⟨c, d⟩ ⟨hxcd, hcd, hcQ, hcst⟩
    obtain ⟨c', d', u, hy, hc'd', hu⟩ := component_transfer hp hPic (hxC k).1 (hst k) hxcd hcd
      hcst.of_mul_right_left hcst.of_mul_right_right
    have hd' : d' ∉ Q := by
      intro hd'
      have hc'Q : c' ∈ Q := by
        by_contra hc'
        have : c' ^ p * (u : D) ∉ Q := by
          intro hm
          rcases hQ.mem_or_mem hm with hm | hm
          · exact hc' (hQ.mem_of_pow_mem p hm)
          · exact hQ.ne_top (Q.eq_top_of_isUnit_mem hm u.isUnit)
        exact this (hu ▸ hcQ)
      obtain ⟨a, b, hab⟩ := hc'd'
      exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr
        (hab ▸ Q.add_mem (Q.mul_mem_left a hc'Q) (Q.mul_mem_left b hd')))
    obtain ⟨c'', d'', hx'', hc''d'', hc''Q, hc''T⟩ :=
      (hxC (k + 1)).2.2.2 _ (not_mem_mul3 Q (hs (k + 1)) (ht (k + 1)) hd')
    refine ⟨(c'', d''), ⟨hx'', hc''d'', hc''Q, hc''T.of_mul_right_left⟩, ?_⟩
    -- `c'' ∣ c'` since `c'' ∣ c' d'` and `c''` is comaximal with `d'`
    have hdiv : c'' ∣ c' := by
      have h1 : c'' ∣ c' * d' := by rw [← hy]; exact ⟨d'', hx''⟩
      exact hc''T.of_mul_right_right.dvd_of_dvd_mul_right h1
    exact (pow_dvd_pow_of_dvd hdiv p).trans ⟨(u : D), hu.symm⟩
  choose f hfP hfdiv using hPstep
  obtain ⟨c₀, d₀, hx0, hcd0, hcQ0, hcT0⟩ := h₀.2.2.2 _ (show s 0 * t 0 * 1 ∉ Q from
    not_mem_mul3 Q (hs 0) (ht 0) (fun h1 => hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)))
  have hinit : P 0 (c₀, d₀) := ⟨hx0, hcd0, hcQ0, hcT0.of_mul_right_left⟩
  let seq : (k : ℕ) → {cd : D × D // P k cd} := fun k =>
    Nat.rec ⟨(c₀, d₀), hinit⟩ (fun k prev => ⟨f k prev.1 prev.2, hfP k prev.1 prev.2⟩) k
  refine ⟨fun n => (seq n).1.1, ⟨d₀, hx0⟩, fun n => ⟨?_, (seq n).2.2.2.1, ?_, ?_⟩⟩
  · intro h0
    change (seq n).1.1 = 0 at h0
    apply (hxC n).1
    rw [(seq n).2.1, h0, zero_mul]
  · intro hu
    exact hQ.ne_top (Q.eq_top_of_isUnit_mem (seq n).2.2.2.1 hu)
  · exact hfdiv n (seq n).1 (seq n).2

end ChainB


/-! ## Stage 2: Extraction of a root from an atomic factorization, element form -/

section RootStep

variable {D : Type*} [CommRing D] [IsDomain D]

/-- `J_x = D ∩ x D_Q`, element form. -/
def Jx (Q : Ideal D) [hQ : Q.IsPrime] (x : D) : Ideal D where
  carrier := {g | ∃ s t : D, t ∉ Q ∧ t * g = s * x}
  add_mem' := by
    rintro a b ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨t₂ * s₁ + t₁ * s₂, t₁ * t₂, ?_, ?_⟩
    · intro hm; rcases hQ.mem_or_mem hm with hm | hm
      · exact ht₁ hm
      · exact ht₂ hm
    · linear_combination t₂ * h₁ + t₁ * h₂
  zero_mem' := ⟨0, 1, fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h), by simp⟩
  smul_mem' := by
    rintro c g ⟨s, t, ht, h⟩
    exact ⟨c * s, t, ht, by rw [smul_eq_mul]; linear_combination c * h⟩

omit [IsDomain D] in
theorem Jx_saturated (Q : Ideal D) [hQ : Q.IsPrime] {x g t : D} (ht : t ∉ Q)
    (hg : t * g ∈ Jx Q x) : g ∈ Jx Q x := by
  obtain ⟨s', t', ht', h⟩ := hg
  refine ⟨s', t' * t, ?_, by linear_combination h⟩
  intro hm; rcases hQ.mem_or_mem hm with hm | hm
  · exact ht' hm
  · exact ht hm

omit [IsDomain D] in
theorem Jx_le (Q : Ideal D) [hQ : Q.IsPrime] {x : D} (hx : x ∈ Q) : Jx Q x ≤ Q := by
  rintro g ⟨s, t, ht, h⟩
  have : t * g ∈ Q := h ▸ Q.mul_mem_left s hx
  rcases hQ.mem_or_mem this with h1 | h1
  · exact absurd h1 ht
  · exact h1

/-- The Frobenius collar `S_p(x) = D^p + J`, as an actual subring. -/
def collar (J : Ideal D) (p : ℕ) [Fact p.Prime] [CharP D p] : Subring D where
  carrier := {z | ∃ w : D, z - w ^ p ∈ J}
  mul_mem' := by
    rintro z₁ z₂ ⟨w₁, h₁⟩ ⟨w₂, h₂⟩
    refine ⟨w₁ * w₂, ?_⟩
    have : z₁ * z₂ - (w₁ * w₂) ^ p = (z₁ - w₁ ^ p) * z₂ + w₁ ^ p * (z₂ - w₂ ^ p) := by ring
    rw [this]; exact J.add_mem (J.mul_mem_right _ h₁) (J.mul_mem_left _ h₂)
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro z₁ z₂ ⟨w₁, h₁⟩ ⟨w₂, h₂⟩
    refine ⟨w₁ + w₂, ?_⟩
    have : z₁ + z₂ - (w₁ + w₂) ^ p = (z₁ - w₁ ^ p) + (z₂ - w₂ ^ p) := by
      rw [add_pow_char]; ring
    rw [this]; exact J.add_mem h₁ h₂
  zero_mem' := ⟨0, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩
  neg_mem' := by
    rintro z ⟨w, h⟩
    refine ⟨-w, ?_⟩
    have : -z - (-w) ^ p = -(z - w ^ p) := by
      rw [neg_pow, neg_one_pow_char]; ring
    rw [this]; exact J.neg_mem h

/-- (U_Q), element form: every `c ∉ Q` is `u δ ^ p` with `u ∈ D^×`,
`δ = b / e ∈ D_Q^×`. -/
def UQ (Q : Ideal D) (p : ℕ) : Prop :=
  ∀ c : D, c ∉ Q → ∃ (u : Dˣ) (b e : D), e ∉ Q ∧ e ^ p * c = u * b ^ p

/-- F3 at `x`: elements outside `Q` are units modulo `J_x` (height one). -/
def UnitsModJx (Q : Ideal D) [Q.IsPrime] (x : D) : Prop :=
  ∀ e : D, e ∉ Q → ∃ e' : D, e * e' - 1 ∈ Jx Q x

omit [IsDomain D] in
theorem multiset_prod_not_mem (Q : Ideal D) [hQ : Q.IsPrime] (m : Multiset D)
    (hm : ∀ a ∈ m, a ∉ Q) : m.prod ∉ Q := by
  intro h
  obtain ⟨a, ha, haQ⟩ := (hQ.multiset_prod_mem_iff_exists_mem m).mp h
  exact hm a ha haQ

omit [IsDomain D] in
/-- **Root extraction, part 1**: no nonzero element of `J_x` is an atom of `S_p(x)`. -/
theorem collar_not_irreducible (Q : Ideal D) [hQ : Q.IsPrime] {p : ℕ} [hp : Fact p.Prime]
    [CharP D p] {x : D} (hxQ : x ∈ Q) (hP : PC Q x) (hU : UQ Q p)
    (hF3 : UnitsModJx Q x) (g : collar (Jx Q x) p) (hg : (g : D) ∈ Jx Q x) :
    ¬ Irreducible g := by
  intro hirr
  obtain ⟨s', t', ht', hgt⟩ := hg
  obtain ⟨c, d, hxcd, -, hcu, hcQ, hct⟩ := hP t' ht'
  have hcg : c ∣ (g : D) := by
    apply hct.dvd_of_dvd_mul_left
    rw [hgt, hxcd]; exact ⟨s' * d, by ring⟩
  obtain ⟨y, hy⟩ := hcg
  have hyJ : y ∈ Jx Q x := Jx_saturated Q hcQ (hy ▸ ⟨s', t', ht', hgt⟩)
  obtain ⟨u, b, e, he, hceb⟩ := hU c hcQ
  obtain ⟨e', he'⟩ := hF3 e he
  have hpe : e ^ p ∉ Q := fun h => he (hQ.mem_of_pow_mem p h)
  have hd₁ : c * ((u⁻¹ : Dˣ) : D) - (b * e') ^ p ∈ Jx Q x := by
    apply Jx_saturated Q hpe
    have hsub : (e * e' - 1) ^ p = (e * e') ^ p - 1 := by
      rw [sub_pow_expChar, one_pow]
    have : e ^ p * (c * ((u⁻¹ : Dˣ) : D) - (b * e') ^ p) = -(b ^ p) * (e * e' - 1) ^ p := by
      rw [hsub]
      have hu1 : (u : D) * ((u⁻¹ : Dˣ) : D) = 1 := by simp
      linear_combination ((u⁻¹ : Dˣ) : D) * hceb + b ^ p * hu1
    rw [this]
    exact (Jx Q x).mul_mem_left _ ((Jx Q x).pow_mem_of_mem he' p hp.out.pos)
  let S := collar (Jx Q x) p
  let a₁ : S := ⟨c * ((u⁻¹ : Dˣ) : D), b * e', hd₁⟩
  let a₂ : S := ⟨y * u, 0, by
    simpa [zero_pow hp.out.ne_zero] using (Jx Q x).mul_mem_right (u : D) hyJ⟩
  have hsplit : g = a₁ * a₂ := by
    apply Subtype.ext
    change (g : D) = c * ((u⁻¹ : Dˣ) : D) * (y * u)
    rw [hy]
    have hu1 : ((u⁻¹ : Dˣ) : D) * (u : D) = 1 := by simp
    linear_combination (-(c * y)) * hu1
  rcases hirr.isUnit_or_isUnit hsplit with h1 | h1
  · have h2 : IsUnit (c * ((u⁻¹ : Dˣ) : D)) := h1.map S.subtype
    apply hcu
    have : c = c * ((u⁻¹ : Dˣ) : D) * u := by simp [mul_assoc]
    rw [this]; exact h2.mul u.isUnit
  · have h2 : IsUnit (y * u) := h1.map S.subtype
    exact hQ.ne_top (Q.eq_top_of_isUnit_mem
      (Jx_le Q hxQ ((Jx Q x).mul_mem_right _ hyJ)) h2)

/-- **Root extraction, part 2** (= ROOTPRIME with `q = p`): if `x` factors into atoms of
`S_p(x)`, then `x D_Q = y ^ p D_Q` with `y ∈ Q`. -/
theorem stalkRoot_of_collar_atomic (Q : Ideal D) [hQ : Q.IsPrime] {p : ℕ}
    [hp : Fact p.Prime] [CharP D p] {x : D} (hx0 : x ≠ 0) (hxQ : x ∈ Q) (hP : PC Q x)
    (hU : UQ Q p) (hF3 : UnitsModJx Q x) (hat : IsAtomicDomain (collar (Jx Q x) p)) :
    ∃ y, StalkRoot Q p x y := by
  classical
  set J := Jx Q x
  let S := collar J p
  have hQ1 : (1 : D) ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h)
  have hxJ : x ∈ J := ⟨1, 1, hQ1, by ring⟩
  have hxS : x ∈ S := ⟨0, by simpa [zero_pow hp.out.ne_zero] using hxJ⟩
  obtain ⟨m, hm, ε, hε⟩ := hat ⟨x, hxS⟩ (fun h => hx0 (congrArg Subtype.val h))
  let mQ := m.filter (fun a : S => (a : D) ∈ Q)
  let mN := m.filter (fun a : S => (a : D) ∉ Q)
  let A : D := ((mQ.prod : S) : D)
  let B : D := ((mN.prod : S) : D) * ((ε : S) : D)
  have hxAB : x = A * B := by
    have h1 := congrArg Subtype.val hε
    rw [← Multiset.prod_filter_mul_prod_filter_not (s := m) (fun a : S => (a : D) ∈ Q)] at h1
    simp only [Subring.coe_mul] at h1
    rw [← h1]; simp only [A, B]; ring
  have hB : B ∉ Q := by
    intro hm'
    rcases hQ.mem_or_mem hm' with h1 | h1
    · rw [SubmonoidClass.coe_multiset_prod] at h1
      refine multiset_prod_not_mem Q _ ?_ h1
      intro a ha
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp ha
      exact (Multiset.mem_filter.mp hw).2
    · exact hQ.ne_top (Q.eq_top_of_isUnit_mem h1 (ε.isUnit.map S.subtype))
  have hmemQ : ∀ α ∈ mQ, Irreducible α ∧ (α : D) ∈ Q := fun α h =>
    ⟨hm α (Multiset.mem_filter.mp h).1, (Multiset.mem_filter.mp h).2⟩
  have hnotJ : ∀ α ∈ mQ, (α : D) ∉ J := fun α h hJ =>
    collar_not_irreducible Q hxQ hP hU hF3 α hJ (hmemQ α h).1
  have hmQ0 : mQ ≠ 0 := by
    intro h0
    apply hB
    have : A = 1 := by simp [A, h0]
    rw [← one_mul B, ← this, ← hxAB]; exact hxQ
  have hrest : ∀ α ∈ mQ, ∃ r ∈ Q, x = α * r := by
    intro α hα
    have hA : A = α * (((mQ.erase α).prod : S) : D) := by
      simp only [A]; rw [← Multiset.prod_erase hα]; simp
    by_cases he : mQ.erase α = 0
    · exfalso
      apply hnotJ α hα
      refine ⟨1, B, hB, ?_⟩
      rw [hxAB, hA, he]; simp; ring
    · obtain ⟨β, hβ⟩ := Multiset.exists_mem_of_ne_zero he
      have hβQ := (hmemQ β (Multiset.mem_of_mem_erase hβ)).2
      obtain ⟨r', hr'⟩ := Multiset.dvd_prod hβ
      have hprodQ : (((mQ.erase α).prod : S) : D) ∈ Q := by
        rw [hr']; simp only [Subring.coe_mul]; exact Q.mul_mem_right _ hβQ
      exact ⟨(((mQ.erase α).prod : S) : D) * B, Q.mul_mem_right _ hprodQ,
        by rw [hxAB, hA]; ring⟩
  have hroot : ∀ α : S, ∃ w t mm : D,
      α ∈ mQ → (w ∈ Q ∧ t ∉ Q ∧ mm ∉ Q ∧ t * w ^ p = α * mm) := by
    intro α
    by_cases hα : α ∈ mQ
    · obtain ⟨w, hw⟩ := α.2
      obtain ⟨s, t, ht, h⟩ := hw
      obtain ⟨r, hrQ, hxr⟩ := hrest α hα
      have hαQ := (hmemQ α hα).2
      refine ⟨w, t, t - s * r, fun _ => ⟨?_, ht, ?_, ?_⟩⟩
      · have : t * w ^ p ∈ Q := by
          have : t * w ^ p = (α : D) * (t - s * r) := by
            rw [hxr] at h; linear_combination -h
          rw [this]; exact Q.mul_mem_right _ hαQ
        rcases hQ.mem_or_mem this with h1 | h1
        · exact absurd h1 ht
        · exact hQ.mem_of_pow_mem p h1
      · intro h1
        apply ht
        have : t = (t - s * r) + s * r := by ring
        rw [this]; exact Q.add_mem h1 (Q.mul_mem_left s hrQ)
      · rw [hxr] at h; linear_combination -h
    · exact ⟨0, 0, 0, fun h => absurd h hα⟩
  choose W T Mf hWTM using hroot
  let y : D := (mQ.map W).prod
  let Tt : D := (mQ.map T).prod
  let Mm : D := (mQ.map Mf).prod
  have hkey : Tt * y ^ p = A * Mm := by
    calc Tt * y ^ p = (mQ.map (fun α => T α * W α ^ p)).prod := by
          rw [Multiset.prod_map_mul, Multiset.prod_map_pow]
      _ = (mQ.map (fun α : S => (α : D) * Mf α)).prod := by
          congr 1
          exact Multiset.map_congr rfl (fun α h => (hWTM α h).2.2.2)
      _ = A * Mm := by
          rw [Multiset.prod_map_mul]
          simp only [A, Mm, SubmonoidClass.coe_multiset_prod]
  obtain ⟨α₀, hα₀⟩ := Multiset.exists_mem_of_ne_zero hmQ0
  have hyQ : y ∈ Q := by
    obtain ⟨r, hr⟩ := Multiset.dvd_prod (Multiset.mem_map_of_mem W hα₀)
    change (mQ.map W).prod ∈ Q
    rw [hr]; exact Q.mul_mem_right _ (hWTM α₀ hα₀).1
  have hTt : Tt ∉ Q := by
    refine multiset_prod_not_mem Q _ ?_
    intro a ha
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp ha
    exact (hWTM α hα).2.1
  have hMm : Mm ∉ Q := by
    refine multiset_prod_not_mem Q _ ?_
    intro a ha
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp ha
    exact (hWTM α hα).2.2.1
  refine ⟨y, hyQ, Mm, Tt * B, hMm, ?_, ?_⟩
  · intro h1
    rcases hQ.mem_or_mem h1 with h1 | h1
    · exact hTt h1
    · exact hB h1
  · rw [hxAB]; linear_combination B * hkey

end RootStep


/-! ## The squared ideal (elementary) -/

section SQJ

variable {D : Type*} [CommRing D] [IsDomain D]

omit [IsDomain D] in
theorem chain_dvd_of_le (y : ℕ → D) (hy : ∀ n, y (n + 1) ^ 2 ∣ y n) {n m : ℕ}
    (h : n ≤ m) : y m ∣ y n := by
  induction h with
  | refl => exact dvd_rfl
  | step _ ih => exact ((dvd_pow_self _ two_ne_zero).trans (hy _)).trans ih

/-- `J = ⋃ₙ y n D`. -/
def unionIdeal (y : ℕ → D) (hy : ∀ n, y (n + 1) ^ 2 ∣ y n) : Ideal D where
  carrier := {z | ∃ n, y n ∣ z}
  add_mem' := by
    rintro a b ⟨j, hj⟩ ⟨k, hk⟩
    exact ⟨max j k, dvd_add ((chain_dvd_of_le y hy (le_max_left j k)).trans hj)
      ((chain_dvd_of_le y hy (le_max_right j k)).trans hk)⟩
  zero_mem' := ⟨0, dvd_zero _⟩
  smul_mem' := by
    rintro c z ⟨n, hn⟩
    exact ⟨n, hn.mul_left c⟩

/-- `T = k + J`. -/
def plusRing (k : Subring D) (J : Ideal D) : Subring D where
  carrier := {z | ∃ a ∈ k, z - a ∈ J}
  mul_mem' := by
    rintro z₁ z₂ ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩
    refine ⟨a₁ * a₂, k.mul_mem ha₁ ha₂, ?_⟩
    have : z₁ * z₂ - a₁ * a₂ = (z₁ - a₁) * z₂ + a₁ * (z₂ - a₂) := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_right _ h₁) (J.mul_mem_left _ h₂)
  one_mem' := ⟨1, k.one_mem, by simp⟩
  add_mem' := by
    rintro z₁ z₂ ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩
    refine ⟨a₁ + a₂, k.add_mem ha₁ ha₂, ?_⟩
    have : z₁ + z₂ - (a₁ + a₂) = (z₁ - a₁) + (z₂ - a₂) := by ring
    rw [this]
    exact J.add_mem h₁ h₂
  zero_mem' := ⟨0, k.zero_mem, by simp⟩
  neg_mem' := by
    rintro z ⟨a, ha, h⟩
    refine ⟨-a, k.neg_mem ha, ?_⟩
    have : -z - -a = -(z - a) := by ring
    rw [this]
    exact J.neg_mem h

/-- **The squared ideal.** -/
theorem plusRing_not_atomic (k : Subring D) (hk : ∀ a ∈ k, a ≠ 0 → IsUnit a)
    (y : ℕ → D) (hy : ∀ n, y (n + 1) ^ 2 ∣ y n) (hy0 : y 0 ≠ 0)
    (hyu : ∀ n, ¬ IsUnit (y n)) :
    ¬ IsAtomicDomain (plusRing k (unionIdeal y hy)) := by
  classical
  set J := unionIdeal y hy
  set T := plusRing k J
  have hJ : J ≠ ⊤ := by
    intro htop
    obtain ⟨n, hn⟩ : (1 : D) ∈ J := htop ▸ Submodule.mem_top
    exact hyu n (isUnit_of_dvd_one hn)
  have hJT : ∀ z ∈ J, z ∈ T := fun z hz => ⟨0, k.zero_mem, by simpa using hz⟩
  have hyJ : ∀ n, y n ∈ J := fun n => ⟨n, dvd_rfl⟩
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
  -- elements of `T` in `M` lie in `J`
  have hkey : ∀ z ∈ T, z ∈ M → z ∈ J := by
    rintro z ⟨a, ha, hza⟩ hzM
    have haM : a ∈ M := by
      have : a = z - (z - a) := by ring
      rw [this]; exact M.sub_mem hzM (hJM hza)
    by_cases ha0 : a = 0
    · simpa [ha0] using hza
    · exact absurd (M.eq_top_of_isUnit_mem haM (hk a ha ha0)) hM.ne_top
  have hunitT : ∀ z : T, IsUnit z → IsUnit (z : D) := fun z hz => hz.map T.subtype
  -- (i) nonzero elements of `J` are not atoms of `T`
  have hnotirr : ∀ z : T, (z : D) ∈ J → ¬ Irreducible z := by
    rintro z ⟨n, d, hd⟩ hirr
    obtain ⟨e, he⟩ := hy n
    let a : T := ⟨y (n + 1), hJT _ (hyJ _)⟩
    let b : T := ⟨y (n + 1) * e * d, hJT _ ⟨n + 1, ⟨e * d, by ring⟩⟩⟩
    have hab : z = a * b := by
      apply Subtype.ext
      change (z : D) = y (n + 1) * (y (n + 1) * e * d)
      rw [hd, he]; ring
    rcases hirr.isUnit_or_isUnit hab with ha | hb
    · exact hyu _ (hunitT a ha)
    · exact hJ (J.eq_top_of_isUnit_mem ⟨n + 1, ⟨e * d, by ring⟩⟩ (hunitT b hb))
  intro hat
  let z0 : T := ⟨y 0, hJT _ (hyJ 0)⟩
  have hz0 : z0 ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  obtain ⟨m, hm, u, hu⟩ := hat z0 hz0
  have hmM : ∀ a ∈ m.map (fun w : T => (w : D)), a ∉ M := by
    intro a ha haM
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp ha
    exact hnotirr w (hkey _ w.2 haM) (hm w hw)
  have hprod : ((m.prod : T) : D) ∉ M := by
    rw [SubmonoidClass.coe_multiset_prod]
    intro hmem
    obtain ⟨a, ha, haM⟩ := (hM.isPrime.multiset_prod_mem_iff_exists_mem _).mp hmem
    exact hmM a ha haM
  have huM : ((u : T) : D) ∉ M := fun h =>
    hM.ne_top (M.eq_top_of_isUnit_mem h (hunitT _ u.isUnit))
  have : y 0 = ((m.prod : T) : D) * ((u : T) : D) := by
    have := congrArg Subtype.val hu
    simpa using this.symm
  rcases hM.isPrime.mem_or_mem (this ▸ hJM (hyJ 0)) with h | h
  · exact hprod h
  · exact huM h

/-- Hence `D` is not hereditarily atomic. -/
theorem not_hereditarilyAtomic_of_square_chain (k : Subring D)
    (hk : ∀ a ∈ k, a ≠ 0 → IsUnit a)
    (y : ℕ → D) (hy : ∀ n, y (n + 1) ^ 2 ∣ y n) (hy0 : y 0 ≠ 0)
    (hyu : ∀ n, ¬ IsUnit (y n)) : ¬ IsHereditarilyAtomic D :=
  fun hD => plusRing_not_atomic k hk y hy hy0 hyu (hD _)

end SQJ

/-! ## Stage 1f: UC-free non-HA, with ROOTPRIME as a hypothesis -/

section NonHA

variable {D : Type*} [CommRing D] [IsDomain D]

/-- **Construction of a nonatomic subring, element form.** In characteristic `p`, with
`Pic D[p] = 0`, an `x₀ ∈ Q` with (P) and (N), and ROOTPRIME available whenever
`D` is HA, `D` is not hereditarily atomic: `𝔽_p + ⋃ₙ yₙ D` is a nonatomic subring. -/
theorem not_hereditarilyAtomic_of_recur {p : ℕ} [hp : Fact p.Prime] [CharP D p]
    (Q : Ideal D) [Q.IsPrime] (hPic : PicPTorsionFree D p)
    (hrootprime : IsHereditarilyAtomic D → ∀ x, RecurClass Q x → ∃ y, StalkRoot Q p x y)
    (x₀ : D) (h₀ : RecurClassB Q x₀) : ¬ IsHereditarilyAtomic D := by
  intro hD
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨y, -, hy⟩ := recur_b_chain Q (by omega) hPic (hrootprime hD) x₀ h₀
  let φ : ZMod p →+* D := ZMod.castHom (dvd_refl p) D
  have hk : ∀ a ∈ φ.range, a ≠ 0 → IsUnit a := by
    rintro a ⟨b, rfl⟩ ha
    have hb : b ≠ 0 := by rintro rfl; exact ha (map_zero φ)
    exact (isUnit_iff_ne_zero.mpr hb).map φ
  exact not_hereditarilyAtomic_of_square_chain φ.range hk y
    (fun n => (pow_dvd_pow _ hp2).trans (hy n).2.2.2) (hy 0).1 (fun n => (hy n).2.2.1) hD

end NonHA

/-! ## Final assembly: RECUR (a) and RECUR-NA with only Lemma U, F3 and the start as hypotheses -/

section Final

variable {D : Type*} [CommRing D] [IsDomain D]

/-- **RECUR (a)**, Stages 1–2 in Lean: inputs `Pic D[p] = 0`, (U_Q),
F3 [height one], atomic collars, and a start with (P). -/
theorem recur_a_final {p : ℕ} [hp : Fact p.Prime] [CharP D p] (Q : Ideal D) [Q.IsPrime]
    (hPic : PicPTorsionFree D p) (hU : UQ Q p)
    (hF3 : ∀ x, x ≠ 0 → x ∈ Q → UnitsModJx Q x)
    (hat : ∀ x, x ≠ 0 → x ∈ Q → IsAtomicDomain (collar (Jx Q x) p))
    (x₀ : D) (h₀ : RecurClass Q x₀) : ¬ WfDvdMonoid (Localization.AtPrime Q) :=
  recur_a Q hp.out.two_le hPic
    (fun x hx => stalkRoot_of_collar_atomic Q hx.1 hx.2.1 hx.2.2 hU (hF3 x hx.1 hx.2.1)
      (hat x hx.1 hx.2.1)) x₀ h₀

/-- **Construction of a nonatomic subring in stages 1–2**: not HA. -/
theorem not_hereditarilyAtomic_final {p : ℕ} [hp : Fact p.Prime] [CharP D p]
    (Q : Ideal D) [Q.IsPrime] (hPic : PicPTorsionFree D p) (hU : UQ Q p)
    (hF3 : ∀ x, x ≠ 0 → x ∈ Q → UnitsModJx Q x)
    (x₀ : D) (h₀ : RecurClassB Q x₀) : ¬ IsHereditarilyAtomic D :=
  not_hereditarilyAtomic_of_recur Q hPic
    (fun hD x hx => stalkRoot_of_collar_atomic Q hx.1 hx.2.1 hx.2.2 hU (hF3 x hx.1 hx.2.1)
      (hD _)) x₀ h₀

/-- (NI) at `Q` for `a`, `h`, algebraic form, split into its three ingredients:
(1) `h [I] = 0` for every comaximal factor `I` of `aD` (= component ideal `I_U(a)`);
(2) `Q ∈ X_a'`: every `D(T) ∋ Q` contains a nonempty clopen `U ∌ Q` of `X_a`;
(3) [dim 1, F2] every `D(T) ∋ Q` contains a clopen neighbourhood `U ∋ Q` of `X_a`. -/
def NIFull (Q : Ideal D) (a : D) (h : ℕ) : Prop :=
  (∀ I J : Ideal D, I * J = Ideal.span {a} → I ⊔ J = ⊤ → (I ^ h).IsPrincipal) ∧
  (∀ T : D, T ∉ Q → ∃ I J : Ideal D, I * J = Ideal.span {a} ∧ I ⊔ J = ⊤ ∧ I ≠ ⊤ ∧
      ¬ I ≤ Q ∧ I ⊔ Ideal.span {T} = ⊤) ∧
  (∀ T : D, T ∉ Q → ∃ I J : Ideal D, I * J = Ideal.span {a} ∧ I ⊔ J = ⊤ ∧
      I ≤ Q ∧ I ⊔ Ideal.span {T} = ⊤)

theorem pn_pow_of_niFull (Q : Ideal D) [Q.IsPrime] {a : D} {h : ℕ} (hh : 0 < h)
    (hNI : NIFull Q a h) : PN Q (a ^ h) := by
  intro T hT
  obtain ⟨I, J, hIJ, hco, hIQ, hIT⟩ := hNI.2.2 T hT
  obtain ⟨c, hc⟩ := hNI.1 I J hIJ hco
  obtain ⟨d, hd⟩ := hNI.1 J I (by rw [mul_comm]; exact hIJ) (by rw [sup_comm]; exact hco)
  change I ^ h = Ideal.span {c} at hc
  change J ^ h = Ideal.span {d} at hd
  have hprod : Ideal.span {c * d} = Ideal.span {a ^ h} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← hc, ← hd, ← mul_pow, hIJ,
      Ideal.span_singleton_pow]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hprod
  refine ⟨c, d * u, by rw [← hu]; ring, ?_, ?_, ?_⟩
  · have h1 : IsCoprime (I ^ h) (J ^ h) := (Ideal.isCoprime_iff_sup_eq.mpr hco).pow
    rw [hc, hd, Ideal.isCoprime_span_singleton_iff] at h1
    exact h1.mul_right ⟨0, ((u⁻¹ : Dˣ) : D), by simp⟩
  · have : c ∈ I ^ h := by rw [hc]; exact Ideal.mem_span_singleton_self c
    exact hIQ (Ideal.pow_le_self hh.ne' this)
  · have h1 : IsCoprime (I ^ h) (Ideal.span {T}) :=
      (Ideal.isCoprime_iff_sup_eq.mpr hIT).pow_left
    rw [hc, Ideal.isCoprime_span_singleton_iff] at h1
    exact h1

theorem recurClassB_pow_of_niFull (Q : Ideal D) [hQ : Q.IsPrime] {a : D} {h : ℕ}
    (ha0 : a ≠ 0) (haQ : a ∈ Q) (hh : 0 < h) (hNI : NIFull Q a h) :
    RecurClassB Q (a ^ h) := by
  refine ⟨pow_ne_zero _ ha0, Q.pow_mem_of_mem haQ h hh, ?_, pn_pow_of_niFull Q hh hNI⟩
  apply pc_pow_of_niAlg Q hh
  intro T hT
  obtain ⟨I, J, hIJ, hco, hItop, hIQ, hIT⟩ := hNI.2.1 T hT
  exact ⟨I, J, hIJ, hco, hItop, hIQ, hIT, hNI.1 I J hIJ hco,
    hNI.1 J I (by rw [mul_comm]; exact hIJ) (by rw [sup_comm]; exact hco)⟩

/-- **The strengthened nonatomicity criterion, element form.**
Characteristic `p`, `Pic D[p] = 0`, (U_Q), F3, and (NI) at `Q` for `a`, `h`:
`D` is not hereditarily atomic.  UC-free. -/
theorem not_hereditarilyAtomic_of_NI {p : ℕ} [hp : Fact p.Prime] [CharP D p]
    (Q : Ideal D) [Q.IsPrime] (hPic : PicPTorsionFree D p) (hU : UQ Q p)
    (hF3 : ∀ x, x ≠ 0 → x ∈ Q → UnitsModJx Q x)
    {a : D} (ha0 : a ≠ 0) (haQ : a ∈ Q) {h : ℕ} (hh : 0 < h) (hNI : NIFull Q a h) :
    ¬ IsHereditarilyAtomic D :=
  not_hereditarilyAtomic_final Q hPic hU hF3 (a ^ h)
    (recurClassB_pow_of_niFull Q ha0 haQ hh hNI)

/-! ### Stage 3c: F3 from dimension one (via the package's `principalComponent_radical`) -/

/-- **F3**: at a maximal ideal of a domain of dimension `≤ 1`, every `e ∉ Q` is a
unit modulo `J_x`. -/
theorem unitsModJx_of_dimLEOne [Ring.KrullDimLE 1 D] (Q : Ideal D) [hQ : Q.IsMaximal]
    {x : D} (hx0 : x ≠ 0) (hxQ : x ∈ Q) : UnitsModJx Q x := by
  intro e he
  let S := Localization.AtPrime Q
  have hpow : ∀ q ∈ Q, ∃ n : ℕ, q ^ n ∈ Jx Q x := by
    intro q hq
    have hrad : q ∈ (HereditaryAtomicity.principalComponent Q x).radical := by
      rw [HereditaryAtomicity.principalComponent_radical Q hx0 hxQ]; exact hq
    obtain ⟨n, hn⟩ := hrad
    refine ⟨n, ?_⟩
    have hn' : algebraMap D S (q ^ n) ∈ Ideal.span {algebraMap D S x} := hn
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hn'
    obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.surj Q.primeCompl r
    refine ⟨s, t, t.2, ?_⟩
    apply IsLocalization.injective S (Ideal.primeCompl_le_nonZeroDivisors Q)
    simp only [map_mul]
    rw [← hr]
    change algebraMap D S t * (r * algebraMap D S x) = _
    rw [← hst]; ring
  have htop : Jx Q x ⊔ Ideal.span {e} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have hQM : Q ≤ M := by
      intro q hq
      obtain ⟨n, hn⟩ := hpow q hq
      exact hM.isPrime.mem_of_pow_mem n (hle (Ideal.mem_sup_left hn))
    have hQeq : Q = M := hQ.eq_of_le hM.ne_top hQM
    exact he (hQeq ▸ hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self e)))
  have h1 : (1 : D) ∈ Jx Q x ⊔ Ideal.span {e} := htop ▸ Submodule.mem_top
  obtain ⟨j, hj, z, hz, hjz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨e', rfl⟩ := Ideal.mem_span_singleton'.mp hz
  refine ⟨e', ?_⟩
  have : e * e' - 1 = -j := by linear_combination hjz
  rw [this]; exact (Jx Q x).neg_mem hj

/-- `not_hereditarilyAtomic_of_NI` with F3 discharged: dimension `≤ 1` and `Q` maximal. -/
theorem not_hereditarilyAtomic_of_NI_dimOne {p : ℕ} [hp : Fact p.Prime] [CharP D p]
    [Ring.KrullDimLE 1 D] (Q : Ideal D) [Q.IsMaximal] (hPic : PicPTorsionFree D p)
    (hU : UQ Q p) {a : D} (ha0 : a ≠ 0) (haQ : a ∈ Q) {h : ℕ} (hh : 0 < h)
    (hNI : NIFull Q a h) : ¬ IsHereditarilyAtomic D :=
  not_hereditarilyAtomic_of_NI Q hPic hU (fun _ hx0 hxQ => unitsModJx_of_dimLEOne Q hx0 hxQ)
    ha0 haQ hh hNI

/-! ### Stage 3b: Decomposition into a unit and a Frobenius power, element form, from perfectness, `Pic D[p] = 0` and BOOL -/

/-- BOOL (dimension one, F2), in the form Lemma U uses: for `z ≠ 0` and any `c`,
the component of `zD` on `V(z) ∩ V(c)`: `zD = I J` with `J + cD = D`, `c ^ n ∈ I`. -/
def BoolComp (D : Type*) [CommRing D] : Prop :=
  ∀ z c : D, z ≠ 0 → ∃ I J : Ideal D, I * J = Ideal.span {z} ∧ I ⊔ J = ⊤ ∧
    J ⊔ Ideal.span {c} = ⊤ ∧ ∃ n : ℕ, c ^ n ∈ I

/-- `K = Frac D` is perfect, element form. -/
def PerfectFrac (D : Type*) [CommRing D] (p : ℕ) : Prop :=
  ∀ c : D, ∃ b e : D, e ≠ 0 ∧ b ^ p = c * e ^ p

/-- **Unit decomposition**, element form: perfect fraction field, `Pic D[p] = 0` and BOOL give
(U_Q) at every prime `Q`.  Only PicP on the integral ideal `G = I_b J_e` is used. -/
theorem uQ_of_perfect (Q : Ideal D) [hQ : Q.IsPrime] {p : ℕ} (hp : 0 < p)
    (hPic : PicPTorsionFree D p) (hperf : PerfectFrac D p) (hBool : BoolComp D) :
    UQ Q p := by
  intro c hc
  have hc0 : c ≠ 0 := fun h => hc (h ▸ Q.zero_mem)
  obtain ⟨b, e, he0, hbe⟩ := hperf c
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hbe
    exact (mul_ne_zero hc0 (pow_ne_zero p he0)) hbe.symm
  obtain ⟨Ib, Jb, hIJb, -, hJcb, nb, hnb⟩ := hBool b c hb0
  obtain ⟨Ie, Je, hIJe, -, hJce, ne, hne⟩ := hBool e c he0
  have hloc : Ib ^ p = Ideal.span {c} * Ie ^ p := by
    apply Ideal.eq_of_localization_maximal
    intro P hP
    let f := algebraMap D (Localization.AtPrime P)
    by_cases hcP : c ∈ P
    · have hJtop : ∀ J : Ideal D, J ⊔ Ideal.span {c} = ⊤ → J.map f = ⊤ := by
        intro J hJ
        apply IsLocalization.AtPrime.map_eq_top_of_not_le (S := Localization.AtPrime P) (p := P)
        intro hle
        apply hP.ne_top
        rw [eq_top_iff, ← hJ]
        exact sup_le hle (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hcP))
      have hIb : Ib.map f = (Ideal.span {b}).map f := by
        rw [← hIJb, Ideal.map_mul, hJtop Jb hJcb, Ideal.mul_top]
      have hIe : Ie.map f = (Ideal.span {e}).map f := by
        rw [← hIJe, Ideal.map_mul, hJtop Je hJce, Ideal.mul_top]
      rw [Ideal.map_pow, hIb, Ideal.map_mul, Ideal.map_pow, hIe, ← Ideal.map_pow,
        ← Ideal.map_pow, ← Ideal.map_mul, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
        Ideal.span_singleton_mul_span_singleton, hbe]
    · have hcn : ∀ (I : Ideal D) (n : ℕ), c ^ n ∈ I → I.map f = ⊤ := fun I n hn =>
        IsLocalization.AtPrime.map_eq_top_of_not_le _
          (fun hle => hcP (hP.isPrime.mem_of_pow_mem n (hle hn)))
      rw [Ideal.map_pow, hcn Ib nb hnb, Ideal.map_mul, Ideal.map_pow, hcn Ie ne hne,
        hcn (Ideal.span {c}) 1 (by simp [Ideal.mem_span_singleton_self c])]
      simp
  let G := Ib * Je
  have hG : G ^ p = Ideal.span {c * e ^ p} := by
    calc G ^ p = Ib ^ p * Je ^ p := mul_pow _ _ _
      _ = Ideal.span {c} * (Ie * Je) ^ p := by rw [hloc, mul_pow]; ring
      _ = Ideal.span {c * e ^ p} := by
          rw [hIJe, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  obtain ⟨g, hg⟩ := (hPic G _ (mul_ne_zero hc0 (pow_ne_zero p he0)) hG).principal
  have hgG : g ∈ G := by rw [hg]; exact Ideal.mem_span_singleton_self g
  obtain ⟨u, hu⟩ : Associated (g ^ p) (c * e ^ p) :=
    Ideal.span_singleton_eq_span_singleton.mp (by rw [← Ideal.span_singleton_pow, ← hG, hg])
  -- `c ^ ne * g ∈ e D` and `c ^ nb * e ∈ g D`
  have h1 : c ^ ne * g ∈ Ideal.span {e} := by
    have : c ^ ne * g ∈ Ie * G := Ideal.mul_mem_mul hne hgG
    have hle : Ie * G ≤ Ideal.span {e} := by
      calc Ie * G = Ib * (Ie * Je) := by simp only [G]; ring
        _ ≤ Ie * Je := Ideal.mul_le_right
        _ = Ideal.span {e} := hIJe
    exact hle this
  have h2 : c ^ nb * e ∈ Ideal.span {g} := by
    have : c ^ nb * e ∈ Ib * Ideal.span {e} :=
      Ideal.mul_mem_mul hnb (Ideal.mem_span_singleton_self e)
    have hle : Ib * Ideal.span {e} ≤ Ideal.span {g} := by
      calc Ib * Ideal.span {e} = Ie * G := by rw [← hIJe]; simp only [G]; ring
        _ ≤ G := Ideal.mul_le_right
        _ = Ideal.span {g} := hg
    exact hle this
  obtain ⟨r₂, hr₂⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton'.mp h2
  have hr₂Q : r₂ ∉ Q := by
    intro hr
    have hcc : c ^ ne * c ^ nb = r₁ * r₂ := by
      apply mul_right_cancel₀ he0
      linear_combination (-c ^ ne) * hr₁ - r₁ * hr₂
    have : c ^ ne * c ^ nb ∈ Q := hcc ▸ Q.mul_mem_left r₁ hr
    rcases hQ.mem_or_mem this with h | h
    · exact hc (hQ.mem_of_pow_mem ne h)
    · exact hc (hQ.mem_of_pow_mem nb h)
  refine ⟨u, r₂, c ^ ne, fun h => hc (hQ.mem_of_pow_mem ne h), ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero p he0)
  calc (c ^ ne) ^ p * c * e ^ p = (c ^ ne) ^ p * (c * e ^ p) := by ring
    _ = (c ^ ne) ^ p * (g ^ p * u) := by rw [hu]
    _ = (c ^ ne * g) ^ p * u := by ring
    _ = (r₂ * e) ^ p * u := by rw [hr₂]
    _ = u * r₂ ^ p * e ^ p := by ring

/-- **RECUR-NA / STRONGER, Stages 1–3 (minus BOOL) in Lean.**  Characteristic `p`,
dimension `≤ 1`, `Q` maximal, perfect fraction field, `Pic D[p] = 0`, BOOL and (NI):
`D` is not hereditarily atomic. -/
theorem not_hereditarilyAtomic_of_NI_perfect {p : ℕ} [hp : Fact p.Prime] [CharP D p]
    [Ring.KrullDimLE 1 D] (Q : Ideal D) [Q.IsMaximal] (hPic : PicPTorsionFree D p)
    (hperf : PerfectFrac D p) (hBool : BoolComp D)
    {a : D} (ha0 : a ≠ 0) (haQ : a ∈ Q) {h : ℕ} (hh : 0 < h) (hNI : NIFull Q a h) :
    ¬ IsHereditarilyAtomic D :=
  not_hereditarilyAtomic_of_NI_dimOne Q hPic (uQ_of_perfect Q hp.out.pos hPic hperf hBool)
    ha0 haQ hh hNI

/-! ### Bridges to mathlib-native hypotheses -/

omit [IsDomain D] in
/-- BOOL gives NIFull (3) (a clopen neighbourhood of `Q` inside `D(T)`). -/
theorem niFull3_of_bool (Q : Ideal D) [hQ : Q.IsPrime] (hBool : BoolComp D) {a : D}
    (ha0 : a ≠ 0) (haQ : a ∈ Q) (T : D) (hT : T ∉ Q) :
    ∃ I J : Ideal D, I * J = Ideal.span {a} ∧ I ⊔ J = ⊤ ∧ I ≤ Q ∧ I ⊔ Ideal.span {T} = ⊤ := by
  obtain ⟨I, J, hIJ, hco, hJT, n, hn⟩ := hBool a T ha0
  refine ⟨J, I, by rw [mul_comm]; exact hIJ, by rw [sup_comm]; exact hco, ?_, hJT⟩
  have hIQ : ¬ I ≤ Q := fun h => hT (hQ.mem_of_pow_mem n (h hn))
  have hle : I * J ≤ Q := by
    rw [hIJ, Ideal.span_le, Set.singleton_subset_iff]; exact haQ
  rcases hQ.mul_le.mp hle with h | h
  · exact absurd h hIQ
  · exact h

/-- Perfect fraction field (mathlib `PerfectRing`) gives the element form. -/
theorem perfectFrac_of_perfectRing {p : ℕ} [Fact p.Prime] [CharP (FractionRing D) p]
    [PerfectRing (FractionRing D) p] : PerfectFrac D p := by
  intro c
  let K := FractionRing D
  obtain ⟨γ, hγ⟩ := surjective_frobenius K p (algebraMap D K c)
  obtain ⟨b, e, he, hbe⟩ := IsFractionRing.div_surjective (A := D) γ
  have he0 : e ≠ 0 := nonZeroDivisors.ne_zero he
  have heK : algebraMap D K e ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors he
  refine ⟨b, e, he0, IsFractionRing.injective D K ?_⟩
  simp only [map_pow, map_mul]
  rw [frobenius_def] at hγ
  rw [← hγ, ← hbe, div_pow, div_mul_cancel₀ _ (pow_ne_zero p heK)]

/-- **UC-free non-HA, Lean form with mathlib-native
hypotheses** except BOOL: characteristic `p`, `dim D ≤ 1`, `Q` maximal, `Frac D`
perfect, `ClassGroup D` without `p`-torsion, BOOL, and (NI) at `Q` for `a`, `h`:
(1) `h [I] = 0` for every comaximal factor `I` of `aD`, (2) `Q ∈ X_a'`. -/
theorem not_hereditarilyAtomic_main {p : ℕ} [hp : Fact p.Prime] [CharP D p]
    [CharP (FractionRing D) p] [PerfectRing (FractionRing D) p]
    [Ring.KrullDimLE 1 D] (Q : Ideal D) [Q.IsMaximal]
    (hClass : ∀ c : ClassGroup D, c ^ p = 1 → c = 1) (hBool : BoolComp D)
    {a : D} (ha0 : a ≠ 0) (haQ : a ∈ Q) {h : ℕ} (hh : 0 < h)
    (hNI1 : ∀ I J : Ideal D, I * J = Ideal.span {a} → I ⊔ J = ⊤ → (I ^ h).IsPrincipal)
    (hNI2 : ∀ T : D, T ∉ Q → ∃ I J : Ideal D, I * J = Ideal.span {a} ∧ I ⊔ J = ⊤ ∧
      I ≠ ⊤ ∧ ¬ I ≤ Q ∧ I ⊔ Ideal.span {T} = ⊤) :
    ¬ IsHereditarilyAtomic D :=
  not_hereditarilyAtomic_of_NI_perfect Q
    (picPTorsionFree_of_classGroup hp.out.pos hClass) perfectFrac_of_perfectRing hBool
    ha0 haQ hh ⟨hNI1, hNI2, niFull3_of_bool Q hBool ha0 haQ⟩

/-! ### Stage 3a: BOOL from dimension one (elementary; π-regularity modulo `z`) -/

/-- At a maximal `M ∋ z, c` of a domain of dimension `≤ 1`: `t c ^ n = s z`, `t ∉ M`. -/
theorem exists_pow_mul_eq [Ring.KrullDimLE 1 D] (M : Ideal D) [hM : M.IsMaximal]
    {z c : D} (hz0 : z ≠ 0) (hzM : z ∈ M) (hcM : c ∈ M) :
    ∃ (n : ℕ) (s t : D), t ∉ M ∧ t * c ^ n = s * z := by
  let S := Localization.AtPrime M
  have hrad : c ∈ (HereditaryAtomicity.principalComponent M z).radical := by
    rw [HereditaryAtomicity.principalComponent_radical M hz0 hzM]; exact hcM
  obtain ⟨n, hn⟩ := hrad
  have hn' : algebraMap D S (c ^ n) ∈ Ideal.span {algebraMap D S z} := hn
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hn'
  obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.surj M.primeCompl r
  refine ⟨n, s, t, t.2, ?_⟩
  apply IsLocalization.injective S (Ideal.primeCompl_le_nonZeroDivisors M)
  simp only [map_mul]
  rw [← hr]
  change algebraMap D S t * (r * algebraMap D S z) = _
  rw [← hst]; ring

/-- `c ∈ c² D + √(zD)` in dimension `≤ 1` (zero-dimensional quotients are
von Neumann regular modulo the nilradical). -/
theorem mem_sq_sup_radical [Ring.KrullDimLE 1 D] {z : D} (hz0 : z ≠ 0) (c : D) :
    c ∈ Ideal.span {c ^ 2} ⊔ (Ideal.span {z}).radical := by
  set L := Ideal.span {c ^ 2} ⊔ (Ideal.span {z}).radical
  let L' : Ideal D := L.colon {c}
  have hmem : ∀ d, d ∈ L' ↔ d * c ∈ L := by
    intro d; rw [Submodule.mem_colon_singleton, smul_eq_mul]
  suffices h1 : (1 : D) ∈ L' by simpa using (hmem 1).mp h1
  by_contra h1
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal L' (fun h => h1 (h ▸ Submodule.mem_top))
  have hcM : c ∈ M := hle ((hmem c).mpr (Ideal.mem_sup_left
    (by rw [pow_two]; exact Ideal.mem_span_singleton_self _)))
  have hzM : z ∈ M := hle ((hmem z).mpr (Ideal.mem_sup_right
    (Ideal.le_radical (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self z)))))
  obtain ⟨n, s, t, htM, hts⟩ := exists_pow_mul_eq M hz0 hzM hcM
  cases n with
  | zero =>
    have ht' : t = s * z := by simpa using hts
    exact htM (ht' ▸ M.mul_mem_left s hzM)
  | succ n =>
    have htc : t * c ∈ L := by
      apply Ideal.mem_sup_right
      refine ⟨n + 1, Ideal.mem_span_singleton'.mpr ⟨t ^ n * s, ?_⟩⟩
      calc t ^ n * s * z = t ^ n * (t * c ^ (n + 1)) := by rw [hts]; ring
        _ = (t * c) ^ (n + 1) := by ring
    exact htM (hle ((hmem t).mpr htc))

/-- π-regularity modulo `z`: `c ^ (k+1) ≡ c ^ (k+2) b (mod z)`. -/
theorem exists_pi_regular [Ring.KrullDimLE 1 D] {z : D} (hz0 : z ≠ 0) (c : D) :
    ∃ (k : ℕ) (b : D), c ^ (k + 1) - c ^ (k + 2) * b ∈ Ideal.span {z} := by
  obtain ⟨x, hx, r, ⟨m, hrm⟩, hcr⟩ := Submodule.mem_sup.mp (mem_sq_sup_radical hz0 c)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  -- `(c - a c²) ^ m = r ^ m ∈ zD`, and `(1 - a c) ^ m - 1 = (-(a c)) * q`
  obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (1 - a * c) 1 m
  have hr : r = c * (1 - a * c) := by linear_combination hcr
  refine ⟨m, a * q, ?_⟩
  have : c ^ (m + 1) - c ^ (m + 2) * (a * q) = c * r ^ m := by
    rw [hr, mul_pow]
    have h1 : (1 - a * c) ^ m = 1 + (1 - a * c - 1) * q := by
      rw [one_pow] at hq; linear_combination hq
    rw [h1]; ring
  rw [this]; exact Ideal.mul_mem_left _ _ hrm

/-- **BOOL** in dimension `≤ 1`. -/
theorem boolComp_of_dimLEOne [Ring.KrullDimLE 1 D] : BoolComp D := by
  intro z c hz0
  obtain ⟨k, b, hkb⟩ := exists_pi_regular hz0 c
  set Z := Ideal.span {z}
  -- iterate: `c^(k+1) ≡ c^(k+1+j) b^j`
  have hiter : ∀ j : ℕ, c ^ (k + 1) - c ^ (k + 1 + j) * b ^ j ∈ Z := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have : c ^ (k + 1) - c ^ (k + 1 + (j + 1)) * b ^ (j + 1) =
          (c ^ (k + 1) - c ^ (k + 1 + j) * b ^ j) +
            c ^ j * b ^ j * (c ^ (k + 1) - c ^ (k + 2) * b) := by ring
      rw [this]; exact Z.add_mem ih (Z.mul_mem_left _ hkb)
  set e : D := (c * b) ^ (k + 1)
  have hce : c ^ (k + 1) * (1 - e) ∈ Z := by
    have : c ^ (k + 1) * (1 - e) = c ^ (k + 1) - c ^ (k + 1 + (k + 1)) * b ^ (k + 1) := by
      simp only [e]; ring
    rw [this]; exact hiter (k + 1)
  have hee : e * (1 - e) ∈ Z := by
    have : e * (1 - e) = b ^ (k + 1) * (c ^ (k + 1) * (1 - e)) := by simp only [e]; ring
    rw [this]; exact Z.mul_mem_left _ hce
  refine ⟨Z ⊔ Ideal.span {e}, Z ⊔ Ideal.span {1 - e}, ?_, ?_, ?_, k + 1, ?_⟩
  · apply le_antisymm
    · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      refine sup_le (sup_le Ideal.mul_le_right Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hee
    · rw [Ideal.span_singleton_le_iff_mem]
      have : z = z * (1 - e) + e * z := by ring
      rw [this]
      exact Ideal.add_mem _
        (Ideal.mul_mem_mul (Ideal.mem_sup_left (Ideal.mem_span_singleton_self z))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
        (Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.mem_span_singleton_self e))
          (Ideal.mem_sup_left (Ideal.mem_span_singleton_self z)))
  · rw [eq_top_iff, ← Ideal.span_singleton_one]
    rw [Ideal.span_singleton_le_iff_mem]
    have h1 : e + (1 - e) ∈ (Z ⊔ Ideal.span {e}) ⊔ (Z ⊔ Ideal.span {1 - e}) :=
      Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self e)))
        (Ideal.mem_sup_right (Ideal.mem_sup_right (Ideal.mem_span_singleton_self (1 - e))))
    rwa [show e + (1 - e) = (1 : D) by ring] at h1
  · rw [eq_top_iff, ← Ideal.span_singleton_one, Ideal.span_singleton_le_iff_mem]
    have h1 : (1 - e) + c * (c ^ k * b ^ (k + 1)) ∈ (Z ⊔ Ideal.span {1 - e}) ⊔ Ideal.span {c} :=
      Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self c)))
    rwa [show (1 - e) + c * (c ^ k * b ^ (k + 1)) = (1 : D) by simp only [e]; ring] at h1
  · have : c ^ (k + 1) = c ^ (k + 1) * (1 - e) + c ^ (k + 1) * e := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hce)
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e)))

/-- **Main theorem, BOOL discharged.** -/
theorem not_hereditarilyAtomic_main' {p : ℕ} [hp : Fact p.Prime] [CharP D p]
    [CharP (FractionRing D) p] [PerfectRing (FractionRing D) p]
    [Ring.KrullDimLE 1 D] (Q : Ideal D) [Q.IsMaximal]
    (hClass : ∀ c : ClassGroup D, c ^ p = 1 → c = 1)
    {a : D} (ha0 : a ≠ 0) (haQ : a ∈ Q) {h : ℕ} (hh : 0 < h)
    (hNI1 : ∀ I J : Ideal D, I * J = Ideal.span {a} → I ⊔ J = ⊤ → (I ^ h).IsPrincipal)
    (hNI2 : ∀ T : D, T ∉ Q → ∃ I J : Ideal D, I * J = Ideal.span {a} ∧ I ⊔ J = ⊤ ∧
      I ≠ ⊤ ∧ ¬ I ≤ Q ∧ I ⊔ Ideal.span {T} = ⊤) :
    ¬ IsHereditarilyAtomic D :=
  not_hereditarilyAtomic_main Q hClass boolComp_of_dimLEOne ha0 haQ hh hNI1 hNI2

/-- `Q` nonisolated in `V(a) ⊆ Max D` (every basic neighbourhood `D(T)` of `Q` meets
`V(a) \ {Q}`) gives NIFull (2), via BOOL. -/
theorem niFull2_of_nonisolated [Ring.KrullDimLE 1 D] (Q : Ideal D) [hQ : Q.IsMaximal]
    {a : D} (ha0 : a ≠ 0)
    (hiso : ∀ T : D, T ∉ Q → ∃ M : Ideal D, M.IsMaximal ∧ M ≠ Q ∧ a ∈ M ∧ T ∉ M)
    (T : D) (hT : T ∉ Q) :
    ∃ I J : Ideal D, I * J = Ideal.span {a} ∧ I ⊔ J = ⊤ ∧ I ≠ ⊤ ∧ ¬ I ≤ Q ∧
      I ⊔ Ideal.span {T} = ⊤ := by
  obtain ⟨M, hM, hMQ, haM, hTM⟩ := hiso T hT
  obtain ⟨q, hqQ, hqM⟩ : ∃ q ∈ Q, q ∉ M := by
    by_contra hcon
    push Not at hcon
    exact hMQ (hQ.eq_of_le hM.ne_top hcon).symm
  obtain ⟨I, J, hIJ, hco, hJc, n, hn⟩ := boolComp_of_dimLEOne a (T * q) ha0
  have hcM : T * q ∉ M := fun h => (hM.isPrime.mem_or_mem h).elim hTM hqM
  refine ⟨J, I, by rw [mul_comm]; exact hIJ, by rw [sup_comm]; exact hco, ?_, ?_, ?_⟩
  · intro hJ
    have hIM : ¬ I ≤ M := fun h => hcM (hM.isPrime.mem_of_pow_mem n (h hn))
    have hle : I * J ≤ M := by
      rw [hIJ, Ideal.span_le, Set.singleton_subset_iff]; exact haM
    rcases hM.isPrime.mul_le.mp hle with h | h
    · exact hIM h
    · exact hM.ne_top (eq_top_iff.mpr (hJ ▸ h))
  · intro hJQ
    apply hQ.ne_top
    rw [eq_top_iff, ← hJc]
    exact sup_le hJQ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Q.mul_mem_left T hqQ)))
  · rw [eq_top_iff, ← hJc]
    apply sup_le le_sup_left
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self T))

/-- **Main theorem, final form.**  `D` a domain of characteristic `p`, `dim D ≤ 1`,
`Frac D` perfect, `ClassGroup D` (= `Pic D`) without `p`-torsion; `Q` maximal,
`0 ≠ a ∈ Q`, `Q` nonisolated in `V(a)`, and `h [I] = 0` for every comaximal factor
`I` of `aD` (the component ideals `I_U(a)`).  Then `D` is not hereditarily atomic.
This uses the recursive chain and its square ideal. -/
theorem not_hereditarilyAtomic_of_nonisolated {p : ℕ} [hp : Fact p.Prime] [CharP D p]
    [CharP (FractionRing D) p] [PerfectRing (FractionRing D) p]
    [Ring.KrullDimLE 1 D] (Q : Ideal D) [Q.IsMaximal]
    (hClass : ∀ c : ClassGroup D, c ^ p = 1 → c = 1)
    {a : D} (ha0 : a ≠ 0) (haQ : a ∈ Q) {h : ℕ} (hh : 0 < h)
    (hNI1 : ∀ I J : Ideal D, I * J = Ideal.span {a} → I ⊔ J = ⊤ → (I ^ h).IsPrincipal)
    (hiso : ∀ T : D, T ∉ Q → ∃ M : Ideal D, M.IsMaximal ∧ M ≠ Q ∧ a ∈ M ∧ T ∉ M) :
    ¬ IsHereditarilyAtomic D :=
  not_hereditarilyAtomic_main' Q hClass ha0 haQ hh hNI1
    (niFull2_of_nonisolated Q ha0 hiso)

/-- **Recursive extraction of roots, final form**: same hypotheses as
`not_hereditarilyAtomic_of_nonisolated`, with HA replaced by atomicity of the
Frobenius collars `D^p + (D ∩ x D_Q)`; the actual stalk `D_Q` fails ACCP. -/
theorem recur_a_of_nonisolated {p : ℕ} [hp : Fact p.Prime] [CharP D p]
    [CharP (FractionRing D) p] [PerfectRing (FractionRing D) p]
    [Ring.KrullDimLE 1 D] (Q : Ideal D) [Q.IsMaximal]
    (hClass : ∀ c : ClassGroup D, c ^ p = 1 → c = 1)
    (hat : ∀ x, x ≠ 0 → x ∈ Q → IsAtomicDomain (collar (Jx Q x) p))
    {a : D} (ha0 : a ≠ 0) (haQ : a ∈ Q) {h : ℕ} (hh : 0 < h)
    (hNI1 : ∀ I J : Ideal D, I * J = Ideal.span {a} → I ⊔ J = ⊤ → (I ^ h).IsPrincipal)
    (hiso : ∀ T : D, T ∉ Q → ∃ M : Ideal D, M.IsMaximal ∧ M ≠ Q ∧ a ∈ M ∧ T ∉ M) :
    ¬ WfDvdMonoid (Localization.AtPrime Q) := by
  have hPic := picPTorsionFree_of_classGroup hp.out.pos hClass
  have hB := recurClassB_pow_of_niFull Q ha0 haQ hh
    ⟨hNI1, niFull2_of_nonisolated Q ha0 hiso, niFull3_of_bool Q boolComp_of_dimLEOne ha0 haQ⟩
  exact recur_a_final Q hPic
    (uQ_of_perfect Q hp.out.pos hPic perfectFrac_of_perfectRing boolComp_of_dimLEOne)
    (fun _ hx0 hxQ => unitsModJx_of_dimLEOne Q hx0 hxQ) hat (a ^ h) ⟨hB.1, hB.2.1, hB.2.2.1⟩

end Final

end HereditaryAtomicity.CharP.FrobeniusRoot

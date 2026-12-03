import HereditaryAtomicity.PrimeCounterexample.PrescribedCoefficients
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Nilpotent

/-!
# The finite group of two-sided coefficient classes

The leading coefficients of a monic polynomial give a principal unit after
reversal. Its trailing coefficients give a unit exactly when its constant
coefficient is nonzero. Both factors multiply under polynomial products.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial
open scoped Classical

/-- Polynomials modulo `X^(r+1)`, retaining coefficients in degrees `0,…,r`. -/
abbrev TruncatedCoefficients (k : Type*) [Field k] (r : ℕ) :=
  AdjoinRoot ((X : k[X]) ^ (r + 1))

variable {k : Type*} [Field k]

/-- Evaluation at the origin on a truncated coefficient ring. -/
noncomputable def truncatedConstant (k : Type*) [Field k] (r : ℕ) :
    TruncatedCoefficients k r →+* k :=
  AdjoinRoot.lift (RingHom.id k) 0 (by simp)

private theorem truncatedConstant_mk (r : ℕ) (f : k[X]) :
    truncatedConstant k r (AdjoinRoot.mk (X ^ (r + 1)) f) = f.coeff 0 := by
  simp [truncatedConstant, coeff_zero_eq_eval_zero]

/-- A polynomial with nonzero constant coefficient is a unit modulo every power of `X`. -/
theorem isUnit_truncated_mk (r : ℕ) {f : k[X]} (hf : f.coeff 0 ≠ 0) :
    IsUnit (AdjoinRoot.mk (X ^ (r + 1)) f) := by
  let t := AdjoinRoot.root ((X : k[X]) ^ (r + 1))
  have ht : IsNilpotent (t - 0) := by
    refine ⟨r + 1, ?_⟩
    rw [sub_zero]
    change (AdjoinRoot.mk ((X : k[X]) ^ (r + 1)) X) ^ (r + 1) = 0
    rw [← map_pow, AdjoinRoot.mk_self]
  rw [← AdjoinRoot.aeval_eq]
  apply Polynomial.isUnit_aeval_of_isUnit_aeval_of_isNilpotent_sub _ ht
  rw [← coeff_zero_eq_aeval_zero']
  exact hf.isUnit.map _

/-- The group `R_(l,X^(r+1))` of invertible Hayes classes. The principal
unit restriction in the first factor records monicity. -/
abbrev HayesClassGroup (k : Type*) [Field k] (l r : ℕ) :=
  (Units.map (truncatedConstant k l).toMonoidHom).ker × (TruncatedCoefficients k r)ˣ

instance {l r : ℕ} [Finite k] : Finite (HayesClassGroup k l r) := by
  let (n : ℕ) : Module.Finite k (TruncatedCoefficients k n) :=
    (monic_X_pow (R := k) (n + 1)).finite_adjoinRoot
  let (n : ℕ) : Finite (TruncatedCoefficients k n) := Module.finite_of_finite k
  infer_instance

/-- The pair of truncated units attached to a monic polynomial coprime to `X`. -/
noncomputable def hayesClass (l r : ℕ) (f : k[X]) (hm : f.Monic) (hc : f.coeff 0 ≠ 0) :
    HayesClassGroup k l r :=
  (⟨(isUnit_truncated_mk l (f := f.reverse) (by simpa only [coeff_zero_reverse, hm.leadingCoeff] using
      (one_ne_zero : (1 : k) ≠ 0))).unit, by
      apply Units.ext
      change truncatedConstant k l (AdjoinRoot.mk (X ^ (l + 1)) f.reverse) = 1
      rw [truncatedConstant_mk, coeff_zero_reverse, hm.leadingCoeff]⟩,
    (isUnit_truncated_mk r hc).unit)

theorem hayesClass_mul (l r : ℕ) (f g : k[X]) (hf : f.Monic) (hg : g.Monic)
    (hfc : f.coeff 0 ≠ 0) (hgc : g.coeff 0 ≠ 0) :
    hayesClass l r (f * g) (hf.mul hg) (by simpa using mul_ne_zero hfc hgc) =
      hayesClass l r f hf hfc * hayesClass l r g hg hgc := by
  apply Prod.ext
  · apply Subtype.ext
    apply Units.ext
    change AdjoinRoot.mk _ (f * g).reverse =
      AdjoinRoot.mk _ f.reverse * AdjoinRoot.mk _ g.reverse
    rw [reverse_mul_of_domain, map_mul]
  · apply Units.ext
    exact map_mul _ _ _

private theorem truncated_mk_eq_iff (n : ℕ) {f g : k[X]} :
    AdjoinRoot.mk (X ^ n) f = AdjoinRoot.mk (X ^ n) g ↔
      ∀ j < n, f.coeff j = g.coeff j := by
  simp only [AdjoinRoot.mk_eq_mk, X_pow_dvd_iff, coeff_sub, sub_eq_zero]

/-- Coefficients of degrees zero through `r` uniquely represent the truncation. -/
noncomputable def truncateCoeffsEquiv (k : Type*) [Field k] (r : ℕ) :
    (Fin (r + 1) → k) ≃ TruncatedCoefficients k r :=
  Equiv.ofBijective (fun c => AdjoinRoot.mk (X ^ (r + 1)) (ofFn (r + 1) c)) (by
    constructor
    · intro a b hab
      funext j
      have hj := (truncated_mk_eq_iff (r + 1)).mp hab j j.isLt
      simpa only [ofFn_coeff_eq_val_of_lt _ j.isLt] using hj
    · intro x
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
      exact ⟨toFn (r + 1) f, (truncated_mk_eq_iff _).mpr
        (fun j hj => by rw [ofFn_coeff_eq_val_of_lt _ hj]; rfl)⟩)

private theorem truncatedConstant_vector (r : ℕ) (c : Fin (r + 1) → k) :
    truncatedConstant k r (truncateCoeffsEquiv k r c) = c 0 := by
  change truncatedConstant k r (AdjoinRoot.mk _ (ofFn _ c)) = c 0
  rw [truncatedConstant_mk]
  simp

/-- Choose the invertible constant coefficient and then the other `r` slots
freely to obtain every unit of the local factor exactly once. -/
noncomputable def truncatedUnitsEquiv (k : Type*) [Field k] (r : ℕ) :
    kˣ × (Fin r → k) ≃ (TruncatedCoefficients k r)ˣ :=
  Equiv.ofBijective
    (fun x =>
      (isUnit_truncated_mk r (f := ofFn (r + 1) (Fin.cons (x.1 : k) x.2))
        (by simp)).unit)
    (by
      constructor
      · rintro ⟨a, b⟩ ⟨a', b'⟩ hab
        have h := congrArg Units.val hab
        have heq := (truncateCoeffsEquiv k r).injective h
        apply Prod.ext
        · exact Units.ext (by simpa using congrFun heq 0)
        · funext i
          simpa using congrFun heq i.succ
      · intro u
        let c := (truncateCoeffsEquiv k r).symm (u : TruncatedCoefficients k r)
        have hcu : (truncateCoeffsEquiv k r) c = u := (truncateCoeffsEquiv k r).apply_symm_apply _
        have h0 : c 0 ≠ 0 := by
          rw [← truncatedConstant_vector r c, hcu]
          exact (u.isUnit.map (truncatedConstant k r)).ne_zero
        refine ⟨⟨Units.mk0 (c 0) h0, Fin.tail c⟩, Units.ext ?_⟩
        change (truncateCoeffsEquiv k r) (Fin.cons (c 0) (Fin.tail c)) = u
        rwa [Fin.cons_self_tail])

/-- With monic normalization the leading constant coefficient is fixed to one. -/
noncomputable def principalTruncatedUnitsEquiv (k : Type*) [Field k] (l : ℕ) :
    (Fin l → k) ≃ (Units.map (truncatedConstant k l).toMonoidHom).ker :=
  Equiv.ofBijective (fun b =>
    ⟨truncatedUnitsEquiv k l (1, b), by
      apply Units.ext
      change truncatedConstant k l (truncateCoeffsEquiv k l (Fin.cons 1 b)) = 1
      rw [truncatedConstant_vector, Fin.cons_zero]⟩)
    (by
      constructor
      · intro b b' h
        have heq := (truncatedUnitsEquiv k l).injective (congrArg Subtype.val h)
        exact congrArg Prod.snd heq
      · intro u
        obtain ⟨⟨a, b⟩, h⟩ := (truncatedUnitsEquiv k l).surjective u.val
        have hu := congrArg Units.val u.property
        have hconst : a = 1 := by
          apply Units.ext
          change (a : k) = 1
          change truncatedConstant k l (u.val : TruncatedCoefficients k l) = 1 at hu
          rw [← h] at hu
          change truncatedConstant k l (truncateCoeffsEquiv k l (Fin.cons (a : k) b)) = 1 at hu
          rwa [truncatedConstant_vector, Fin.cons_zero] at hu
        exact ⟨b, Subtype.ext (hconst ▸ h)⟩)

/-- The exact group order used in Hsu's normalization when the finite
modulus is `X^(r+1)`. -/
theorem natCard_hayesClassGroup (k : Type*) [Field k] [Fintype k] (l r : ℕ) :
    Nat.card (HayesClassGroup k l r) = (Fintype.card k) ^ l *
      ((Fintype.card k) ^ r * (Fintype.card k - 1)) := by
  rw [Nat.card_congr ((principalTruncatedUnitsEquiv k l).prodCongr
    (truncatedUnitsEquiv k r)).symm, Nat.card_eq_fintype_card]
  simp [Fintype.card_units, Nat.mul_comm]

/-- For polynomials of the same degree, equality in the Hayes class group
means exactly that all prescribed high and low coefficients agree. -/
theorem hayesClass_eq_iff_matches {N l r : ℕ} (hl : l ≤ N) (f g : k[X])
    (hf : f.Monic) (hg : g.Monic) (hfd : f.natDegree = N) (hgd : g.natDegree = N)
    (hfc : f.coeff 0 ≠ 0) (hgc : g.coeff 0 ≠ 0) :
    hayesClass l r g hg hgc = hayesClass l r f hf hfc ↔
      MatchesCoefficients N (fun j : Fin l => f.coeff (N - (j.val + 1)))
        (fun j : Fin (r + 1) => f.coeff j) g := by
  have heq : hayesClass l r g hg hgc = hayesClass l r f hf hfc ↔
      AdjoinRoot.mk (X ^ (l + 1)) g.reverse = AdjoinRoot.mk (X ^ (l + 1)) f.reverse ∧
      AdjoinRoot.mk (X ^ (r + 1)) g = AdjoinRoot.mk (X ^ (r + 1)) f := by
    constructor
    · intro h
      exact ⟨congrArg (fun a : HayesClassGroup k l r => ((a.1.val : _) : TruncatedCoefficients k l)) h,
        congrArg (fun a : HayesClassGroup k l r => (a.2 : TruncatedCoefficients k r)) h⟩
    · rintro ⟨ht, hb⟩
      exact Prod.ext (Subtype.ext (Units.ext ht)) (Units.ext hb)
  rw [heq, truncated_mk_eq_iff, truncated_mk_eq_iff]
  constructor
  · rintro ⟨ht, hb⟩
    refine ⟨fun j => ?_, fun j => hb _ j.isLt⟩
    have hj := j.isLt
    simpa only [coeff_reverse, hfd, hgd, revAt_le (by omega : j.val + 1 ≤ N)] using
      ht (j.val + 1) (by omega)
  · rintro ⟨ht, hb⟩
    refine ⟨?_, fun j hj => hb ⟨j, hj⟩⟩
    intro j hj
    cases j with
    | zero => simp [hf.leadingCoeff, hg.leadingCoeff]
    | succ j =>
      simpa only [coeff_reverse, hfd, hgd, revAt_le (by omega : j + 1 ≤ N)] using
        ht ⟨j, by omega⟩

/-- Every invertible Hayes class has a monic representative of each degree
large enough for the leading and trailing windows to be disjoint. -/
theorem exists_monic_of_hayesClass {N l r : ℕ} (hfit : l + (r + 1) ≤ N)
    (a : HayesClassGroup k l r) :
    ∃ (f : k[X]) (hm : f.Monic) (_ : f.natDegree = N) (hc : f.coeff 0 ≠ 0),
      hayesClass l r f hm hc = a := by
  obtain ⟨top, ht⟩ := (principalTruncatedUnitsEquiv k l).surjective a.1
  obtain ⟨⟨c, tail⟩, hb⟩ := (truncatedUnitsEquiv k r).surjective a.2
  let bottom : Fin (r + 1) → k := Fin.cons (c : k) tail
  obtain ⟨f, hm, hdeg, htop, hbot⟩ := exists_monic_matching_coefficients hfit top bottom
  have hc : f.coeff 0 ≠ 0 := (hbot 0).trans_ne (by simp [bottom])
  refine ⟨f, hm, hdeg, hc, Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    apply Units.ext
    rw [← ht]
    change AdjoinRoot.mk (X ^ (l + 1)) f.reverse =
      AdjoinRoot.mk _ (ofFn (l + 1) (Fin.cons 1 top))
    apply (truncated_mk_eq_iff _).mpr
    intro j hj
    rw [ofFn_coeff_eq_val_of_lt _ hj]
    cases j with
    | zero =>
      change f.reverse.coeff 0 = Fin.cons (α := fun _ : Fin (l+1) => k) 1 top (0 : Fin (l + 1))
      rw [coeff_zero_reverse, hm.leadingCoeff, Fin.cons_zero]
    | succ i =>
      have hi : i < l := by omega
      change f.reverse.coeff (i + 1) = Fin.cons (α := fun _ : Fin (l+1) => k) 1 top (⟨i, hi⟩ : Fin l).succ
      rw [Fin.cons_succ, coeff_reverse, hdeg, revAt_le (by omega : i + 1 ≤ N)]
      exact htop ⟨i, hi⟩
  · apply Units.ext
    rw [← hb]
    change AdjoinRoot.mk (X ^ (r + 1)) f = AdjoinRoot.mk _ (ofFn (r + 1) bottom)
    apply (truncated_mk_eq_iff _).mpr
    intro j hj
    rw [ofFn_coeff_eq_val_of_lt _ hj]
    exact hbot ⟨j, hj⟩

end HereditaryAtomicity.PrimeCounterexample

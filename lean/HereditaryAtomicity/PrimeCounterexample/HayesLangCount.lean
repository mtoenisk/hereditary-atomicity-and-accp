import HereditaryAtomicity.PrimeCounterexample.HayesTotalRoots
import HereditaryAtomicity.PrimeCounterexample.HayesLangNorm
import HereditaryAtomicity.PrimeCounterexample.HayesLangMap
import HereditaryAtomicity.PrimeCounterexample.HayesFixedDescent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Point counts on the pullback of the Hayes Lang map -/

namespace HereditaryAtomicity.PrimeCounterexample

open Finset
open scoped Classical

/-- Rational point count of the pullback of the Hayes Lang map along the
linear-point class, with the geometric Hayes group taken over `F`'s algebraic closure. -/
noncomputable def hayesLangPointCount (k F : Type*) [Field k] [Fintype k] [Field F]
    [Fintype F] [Algebra k F] (N l r : ℕ) : ℕ :=
  let Ω := AlgebraicClosure F
  let σ := hayesClassMap (FiniteField.frobeniusAlgHom k Ω).toRingHom l r
  Nat.card ((t : Fˣ) × {x : HayesClassGroup Ω l r // σ^[N] x = x ∧
    langHom σ x = hayesLinearPointClass l r (Units.map (algebraMap F Ω).toMonoidHom t)})

/-- Each extension point of identity Hayes class contributes the full group
of rational translations of the Lang cover. All other fibres are empty. -/
theorem hayesLangPointCount_eq_identityClassMass (k F : Type*) [Field k] [Fintype k]
    [Field F] [Fintype F] [Algebra k F] {N : ℕ} (hcard : Fintype.card F = Fintype.card k ^ N)
    (l r : ℕ) : hayesLangPointCount k F N l r = hayesIdentityClassMass k F N l r := by
  classical
  let Ω := AlgebraicClosure F
  let σ := hayesClassMap (FiniteField.frobeniusAlgHom k Ω).toRingHom l r
  let θ := hayesClassMap (algebraMap k Ω) l r
  let a (t : Fˣ) := hayesLinearPointClass l r (Units.map (algebraMap F Ω).toMonoidHom t)
  let c := extensionPointClass k N l r (F := F)
  let D (t : Fˣ) := {x : HayesClassGroup Ω l r // σ^[N] x = x ∧ langHom σ x = a t}
  have hs : Function.Surjective (langHom σ) := hayesLang_surjective
    (Fintype.one_lt_card (α := k)) (FiniteField.frobeniusAlgHom k Ω).toRingHom (fun _ => rfl) l r
  have norm_iff (t : Fˣ) : frobeniusProduct σ N (a t) = 1 ↔ c t = 0 := by
    have hnorm : θ (c t).toMul = frobeniusProduct σ N (a t) :=
      extensionPointClass_map_eq_frobeniusProduct_overfield (Ω := Ω) k hcard l r t
    rw [← hnorm, ← map_one θ]
    exact (hayesClassMap_injective (algebraMap k Ω) l r).eq_iff
  have hfixed : Nat.card {x : HayesClassGroup Ω l r // σ x = x} = Nat.card (HayesClassGroup k l r) :=
    natCard_hayesClass_frobenius_fixed k Ω l r
  have hc (t : Fˣ) : Nat.card (D t) = if c t = 0 then Nat.card (HayesClassGroup k l r) else 0 := by
    have h := natCard_fixed_lang_fibre σ hs N (a t)
    simpa only [norm_iff t, hfixed] using h
  let (t : Fˣ) : Finite (D t) := by
    by_cases ht : c t = 0
    · apply Nat.finite_of_card_ne_zero
      rw [hc, ite_eq_left ht]
      exact Nat.card_pos.ne'
    · let _ : IsEmpty (D t) := ⟨fun x => ht ((norm_iff t).mp (by
        rw [← x.property.2, frobeniusProduct_lang, x.property.1, div_self']))⟩
      infer_instance
  have hsub : Nat.card {t : Fˣ // c t = 0} = (univ.filter fun t => c t = 0).card :=
    Nat.subtype_card _ (fun _ => by simp)
  change Nat.card ((t : Fˣ) × D t) = Nat.card (HayesClassGroup k l r) * Nat.card {t : Fˣ // c t = 0}
  rw [Nat.card_sigma]
  simp_rw [hc]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hsub, Nat.mul_comm]
  simp

end HereditaryAtomicity.PrimeCounterexample

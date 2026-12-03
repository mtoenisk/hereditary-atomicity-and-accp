import HereditaryAtomicity.PrimeCounterexample.HayesLangCount
import HereditaryAtomicity.PrimeCounterexample.HayesTranslatedUpper

namespace HereditaryAtomicity.PrimeCounterexample

open Finset
open scoped Classical

/-- Sum a translated Lang fibre over finitely many targets. Each admissible
target contributes the cardinality of the fixed group. -/
theorem natCard_translated_lang_incidence {T G : Type*} [Fintype T] [CommGroup G]
    (σ : G →* G) (hs : Function.Surjective (langHom σ))
    (hpos : 0 < Nat.card {x : G // σ x = x}) (n : ℕ) (a : T → G) (b : G) :
    Nat.card ((t : T) × {x : G // σ^[n] x = b * x ∧ langHom σ x = a t}) =
      Nat.card {x : G // σ x = x} * Nat.card {t : T // frobeniusProduct σ n (a t) = b} := by
  classical
  let D (t : T) := {x : G // σ^[n] x = b * x ∧ langHom σ x = a t}
  let good (t : T) := frobeniusProduct σ n (a t) = b
  have hc (t : T) : Nat.card (D t) = if good t then Nat.card {x : G // σ x = x} else 0 :=
    natCard_translated_lang_fibre σ hs n (a t) b
  let (t : T) : Finite (D t) := by
    by_cases ht : good t
    · exact Nat.finite_of_card_ne_zero (by rw [hc, ite_eq_left ht]; exact hpos.ne')
    · let _ : IsEmpty (D t) := ⟨fun x => ht (by
        change frobeniusProduct σ n (a t) = b
        rw [← x.property.2, frobeniusProduct_lang, x.property.1, mul_div_cancel_right])⟩
      infer_instance
  have hsub : Nat.card {t : T // good t} = (univ.filter good).card :=
    Nat.subtype_card _ (fun _ => by simp)
  change Nat.card ((t : T) × D t) = Nat.card {x : G // σ x = x} * Nat.card {t : T // good t}
  rw [Nat.card_sigma]
  simp_rw [hc]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hsub]
  simp [Nat.mul_comm]

/-- Count the fixed points of the `N`th Frobenius composed with inverse
translation by `a` on the Lang cover of the linear-point curve. -/
noncomputable def hayesTranslatedLangPointCount (k F : Type*) [Field k] [Fintype k]
    [Field F] [Fintype F] [Algebra k F] (N l r : ℕ) (a : Additive (HayesClassGroup k l r)) : ℕ :=
  let Ω := AlgebraicClosure F
  let σ := hayesClassMap (FiniteField.frobeniusAlgHom k Ω).toRingHom l r
  let θ := hayesClassMap (algebraMap k Ω) l r
  Nat.card ((t : Fˣ) × {x : HayesClassGroup Ω l r // σ^[N] x = θ a.toMul * x ∧
    langHom σ x = hayesLinearPointClass l r (Units.map (algebraMap F Ω).toMonoidHom t)})

/-- Translation by the identity recovers the untwisted Lang cover point count. -/
@[simp] theorem hayesTranslatedLangPointCount_zero (k F : Type*) [Field k] [Fintype k]
    [Field F] [Fintype F] [Algebra k F] (N l r : ℕ) :
    hayesTranslatedLangPointCount k F N l r 0 = hayesLangPointCount k F N l r := by
  simp only [hayesTranslatedLangPointCount, hayesLangPointCount, toMul_zero, map_one, one_mul]

/-- The translated Frobenius count weights the specified Hayes class by the
number of rational translations of the Lang cover. -/
theorem hayesTranslatedLangPointCount_eq_classMass (k F : Type*) [Field k] [Fintype k]
    [Field F] [Fintype F] [Algebra k F] {N : ℕ} (hcard : Fintype.card F = Fintype.card k ^ N)
    (l r : ℕ) (a : Additive (HayesClassGroup k l r)) :
    hayesTranslatedLangPointCount k F N l r a = hayesClassMass k F N l r a := by
  classical
  let Ω := AlgebraicClosure F
  let σ := hayesClassMap (FiniteField.frobeniusAlgHom k Ω).toRingHom l r
  let θ := hayesClassMap (algebraMap k Ω) l r
  let v (t : Fˣ) := hayesLinearPointClass l r (Units.map (algebraMap F Ω).toMonoidHom t)
  let c := extensionPointClass k N l r (F := F)
  have hs : Function.Surjective (langHom σ) := hayesLang_surjective
    (Fintype.one_lt_card (α := k)) (FiniteField.frobeniusAlgHom k Ω).toRingHom (fun _ => rfl) l r
  have hfixed : Nat.card {x : HayesClassGroup Ω l r // σ x = x} = Nat.card (HayesClassGroup k l r) :=
    natCard_hayesClass_frobenius_fixed k Ω l r
  have hpos : 0 < Nat.card {x : HayesClassGroup Ω l r // σ x = x} := by
    rw [hfixed]
    exact Nat.card_pos
  have hclass (t : Fˣ) : frobeniusProduct σ N (v t) = θ a.toMul ↔ c t = a := by
    have hnorm : θ (c t).toMul = frobeniusProduct σ N (v t) :=
      extensionPointClass_map_eq_frobeniusProduct_overfield (Ω := Ω) k hcard l r t
    rw [← hnorm]
    exact (hayesClassMap_injective (algebraMap k Ω) l r).eq_iff
  have hcount := natCard_translated_lang_incidence σ hs hpos N v (θ a.toMul)
  have he := Nat.card_congr (Equiv.subtypeEquivRight hclass)
  rw [hfixed, he] at hcount
  exact hcount

end HereditaryAtomicity.PrimeCounterexample

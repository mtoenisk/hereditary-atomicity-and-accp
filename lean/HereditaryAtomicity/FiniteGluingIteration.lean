import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card

/-!
# Finite iteration of a binary minimum rule

Iterating a genuine source operation with profile `d * min` costs exactly one
factor of `d` per additional input. The statement is independent of rings and
of any choice of branches or residue fields.
-/

namespace HereditaryAtomicity

/-- A binary minimum rule gives a simultaneous bound for every nonempty finite
family, with the exact cardinality-minus-one exponent. -/
theorem finite_gluing_of_binary_minimum
    {R ι : Type*} (P : R → Prop) (f : R → ι → ℝ) (d : ℝ) (hd : 1 ≤ d)
    (hnonneg : ∀ a, P a → ∀ i, 0 ≤ f a i)
    (hpair : ∀ a b, P a → P b → ∃ r, P r ∧ ∀ i, f r i = d * min (f a i) (f b i))
    (T : Finset R) (hT : T.Nonempty) (hTP : ∀ a ∈ T, P a) :
    ∃ r, P r ∧ ∀ i a, a ∈ T → f r i ≤ d ^ (T.card - 1) * f a i := by
  classical
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  revert hT hTP
  induction T using Finset.induction_on with
  | empty =>
      intro hT _
      simp at hT
  | @insert a T ha ih =>
      intro hT hTP
      have hPa := hTP a (Finset.mem_insert_self a T)
      by_cases ht : T = ∅
      · subst T
        refine ⟨a, hPa, ?_⟩
        intro i b hb
        have hb' : b = a := by simpa using hb
        subst b
        simp
      · have htne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
        have hcard : 1 ≤ T.card := Finset.card_pos.mpr htne
        obtain ⟨r, hr, hrf⟩ := ih htne (fun b hb => hTP b (Finset.mem_insert_of_mem hb))
        obtain ⟨z, hz, hzf⟩ := hpair a r hPa hr
        have hcount : (insert a T).card - 1 = T.card := by
          rw [Finset.card_insert_of_notMem ha]
          exact Nat.add_sub_cancel T.card 1
        refine ⟨z, hz, ?_⟩
        intro i b hb
        rw [hzf i, hcount]
        rcases Finset.mem_insert.mp hb with hba | hb
        · subst b
          calc
            d * min (f a i) (f r i) ≤ d * f a i :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) hd0
            _ ≤ d ^ T.card * f a i :=
              mul_le_mul_of_nonneg_right (le_self_pow₀ hd (Nat.ne_of_gt hcard))
                (hnonneg a hPa i)
        · calc
            d * min (f a i) (f r i) ≤ d * f r i :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hd0
            _ ≤ d * (d ^ (T.card - 1) * f b i) :=
              mul_le_mul_of_nonneg_left (hrf i b hb) hd0
            _ = d ^ T.card * f b i := by
              rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hcard]

end HereditaryAtomicity

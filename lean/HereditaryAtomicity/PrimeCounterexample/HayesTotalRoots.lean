import HereditaryAtomicity.PrimeCounterexample.HayesEulerIdentity

/-! # The identity-class count and the complete multiset of reciprocal roots -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial Finset

/-- The reciprocal roots of all nonprincipal Hayes characters, including multiplicities
both within one character's polynomial and across different characters. -/
noncomputable def hayesReciprocalRoots (k : Type*) [Field k] [Fintype k] (l r : ℕ) : Multiset ℂ := by
  classical
  exact ∑ χ ∈ (univ : Finset (AddChar (Additive (HayesClassGroup k l r)) ℂ)).erase 0,
    (hayesLPolynomial k l r χ).reverse.roots

theorem mem_hayesReciprocalRoots {k : Type*} [Field k] [Fintype k] {l r : ℕ} {z : ℂ} :
    z ∈ hayesReciprocalRoots k l r ↔ ∃ χ : AddChar (Additive (HayesClassGroup k l r)) ℂ,
      χ ≠ 0 ∧ z ∈ (hayesLPolynomial k l r χ).reverse.roots := by
  classical
  simp [hayesReciprocalRoots]

/-- The extension points with trivial Hayes class, weighted by the order of the class group. -/
noncomputable def hayesIdentityClassMass (k F : Type*) [Field k] [Fintype k]
    [Field F] [Fintype F] [Algebra k F] (N l r : ℕ) : ℕ :=
  Nat.card (HayesClassGroup k l r) * Nat.card {t : Fˣ // extensionPointClass k N l r t = 0}

/-- Orthogonality and the Euler identity express the identity-class mass in terms of the
entire reciprocal-root multiset. The degree can be any positive integer. -/
theorem hayesIdentityClassMass_eq_power_sum {k F : Type*} [Field k] [Fintype k]
    [Field F] [Fintype F] [Algebra k F] {N : ℕ} (hN : 0 < N)
    (hcard : Fintype.card F = Fintype.card k ^ N) (l r : ℕ) :
    (hayesIdentityClassMass k F N l r : ℂ) = (Fintype.card k : ℂ) ^ N - 1 -
      ((hayesReciprocalRoots k l r).map (fun z => z ^ N)).sum := by
  classical
  let G := Additive (HayesClassGroup k l r)
  let _ : Fintype G := Fintype.ofFinite G
  let f (t : Fˣ) : G := extensionPointClass k N l r t
  let S (χ : AddChar G ℂ) := ∑ t : Fˣ, χ (f t)
  let V := univ.filter (fun t : Fˣ => f t = 0)
  let U := (univ : Finset (AddChar G ℂ)).erase 0
  let roots (χ : AddChar G ℂ) := (hayesLPolynomial k l r χ).reverse.roots
  let powerSum : Multiset ℂ →+ ℂ :=
    { toFun := fun s => (s.map (fun z => z ^ N)).sum
      map_zero' := by simp
      map_add' := by intro s t; simp }
  have hV : Nat.card {t : Fˣ // extensionPointClass k N l r t = 0} = V.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hG : Nat.card (HayesClassGroup k l r) = Fintype.card G := by
    change Nat.card G = _
    exact Nat.card_eq_fintype_card
  have hall : ∑ χ : AddChar G ℂ, S χ = (hayesIdentityClassMass k F N l r : ℂ) := by
    calc
      _ = ∑ t : Fˣ, if f t = 0 then (Fintype.card G : ℂ) else 0 := by
        unfold S
        rw [Finset.sum_comm]
        simp_rw [AddChar.sum_apply_eq_ite]
      _ = (V.card : ℂ) * Fintype.card G := by
        rw [← Finset.sum_filter]
        simp [V]
      _ = _ := by rw [hayesIdentityClassMass, Nat.cast_mul, hG, hV, mul_comm]
  have htriv : S 0 = (Fintype.card k : ℂ) ^ N - 1 := by
    have h : S 0 = (Fintype.card Fˣ : ℂ) := by simp [S]
    rw [h, Fintype.card_units, Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card),
      hcard, Nat.cast_pow, Nat.cast_one]
  have hterm (χ : AddChar G ℂ) (hχ : χ ∈ U) : S χ = -powerSum (roots χ) :=
    (sum_extensionPointClass_eq_primePowers hN hcard l r χ).trans
      (hayesPrimePowerCoeff_eq_reverse_roots l r χ (Finset.ne_of_mem_erase hχ) hN)
  have hnontriv : ∑ χ ∈ U, S χ = -powerSum (hayesReciprocalRoots k l r) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (map_sum powerSum roots U).symm
  have hsplit : (hayesIdentityClassMass k F N l r : ℂ) = (∑ χ ∈ U, S χ) + S 0 :=
    hall.symm.trans (Finset.sum_erase_add _ S (Finset.mem_univ 0)).symm
  rw [hsplit, hnontriv, htriv]
  change -((hayesReciprocalRoots k l r).map (fun z => z ^ N)).sum + _ = _
  ring

end HereditaryAtomicity.PrimeCounterexample

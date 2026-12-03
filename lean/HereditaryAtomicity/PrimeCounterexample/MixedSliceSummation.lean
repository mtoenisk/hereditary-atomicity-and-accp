import HereditaryAtomicity.PrimeCounterexample.MixedTwistMass

/-! # Four-parameter mass from vertical curve estimates -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedSliceSummation
open MixedChebotarevTwists
open scoped Classical

/-- The two factors surrounding the square root of a finite field size. The
smaller factor exceeds any prescribed bound once the field is large enough. -/
theorem exists_factors (k : Type*) [Field k] [Fintype k] (p D : ℕ)
    [Fact p.Prime] [CharP k p] (h : p*D^2 < Fintype.card k) :
    ∃ e s : ℕ, Fintype.card k = p^e*s ∧ D < p^e ∧ p^e ≤ s ∧ s ≤ p*p^e := by
  obtain ⟨N,hp,hN⟩ := FiniteField.card k p
  let e := (N : ℕ)/2
  let a := (N : ℕ)-e
  have he : e ≤ a := by dsimp [e,a]; omega
  have hae : a ≤ e+1 := by dsimp [e,a]; omega
  have hsum : e+a = (N : ℕ) := by dsimp [e,a]; omega
  have hcard : Fintype.card k = p^e*p^a := by rw [← pow_add,hsum,hN]
  have hu : p^a ≤ p*p^e := (Nat.pow_le_pow_right hp.pos hae).trans_eq (pow_succ' p e)
  refine ⟨e,p^a,hcard,?_,Nat.pow_le_pow_right hp.pos he,hu⟩
  by_contra! hn
  have hl := Nat.mul_le_mul_left (p^e) hu
  have hh := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hn 2)
  rw [hcard] at h
  nlinarith

/-- Schwartz–Zippel bounds the number of exceptional triples of slopes. -/
theorem bad_slopes_le {k : Type*} [Field k] [Fintype k] {H : MvPolynomial (Fin 3) k}
    (hH : H ≠ 0) :
    (Finset.univ.filter fun x : Fin 3 → k => MvPolynomial.eval x H = 0).card ≤
      H.totalDegree * (Nat.card k)^2 := by
  classical
  let Q := Nat.card k
  have hq : (0 : ℚ≥0) < Q := by exact_mod_cast (Nat.card_pos (α := k))
  let Z := Finset.univ.filter fun x : Fin 3 → k => MvPolynomial.eval x H = 0
  have h := MvPolynomial.schwartz_zippel_totalDegree hH (Finset.univ : Finset k)
  simp only [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_eq_nat_card] at h
  change (Z.card : ℚ≥0) / Q^3 ≤ H.totalDegree / Q at h
  have hh := (div_le_div_iff₀ (pow_pos hq 3) hq).mp h
  have he : (H.totalDegree : ℚ≥0) * Q^3 = (H.totalDegree * Q^2) * Q := by ring
  rw [he] at hh
  exact_mod_cast (le_of_mul_le_mul_right hh hq)

/-- A principal open in four-dimensional affine parameter space contains
all but at most deg(H)·Q³ points. -/
theorem principal_open_mass {k : Type*} [Field k] [Fintype k]
    {H : MvPolynomial (Fin 4) k} (hH : H ≠ 0) :
    (Nat.card k)^4 ≤ Nat.card {x : Fin 4 → k // MvPolynomial.eval x H ≠ 0} +
      H.totalDegree*(Nat.card k)^3 := by
  classical
  let Q := Nat.card k
  let Z := Finset.univ.filter fun x : Fin 4 → k => MvPolynomial.eval x H = 0
  have hq : (0 : ℚ≥0) < Q := by exact_mod_cast (Nat.card_pos (α := k))
  have h := MvPolynomial.schwartz_zippel_totalDegree hH (Finset.univ : Finset k)
  simp only [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_eq_nat_card] at h
  change (Z.card : ℚ≥0) / Q^4 ≤ H.totalDegree / Q at h
  have hh := (div_le_div_iff₀ (pow_pos hq 4) hq).mp h
  have he : (H.totalDegree : ℚ≥0) * Q^4 = (H.totalDegree * Q^3) * Q := by ring
  rw [he] at hh
  have hbad : Z.card ≤ H.totalDegree * Q^3 := by exact_mod_cast (le_of_mul_le_mul_right hh hq)
  have htotal := Fintype.card_subtype_compl (fun x : Fin 4 → k => MvPolynomial.eval x H = 0)
  have hz : Fintype.card {x : Fin 4 → k // MvPolynomial.eval x H = 0} = Z.card :=
    Fintype.card_subtype _
  rw [Nat.card_eq_fintype_card (α := {x : Fin 4 → k // MvPolynomial.eval x H ≠ 0})]
  change Fintype.card {x : Fin 4 → k // MvPolynomial.eval x H ≠ 0} = _ at htotal
  rw [htotal, hz, Fintype.card_fun, Fintype.card_fin, Fintype.card_eq_nat_card]
  change Q^4 ≤ Q^4-Z.card + H.totalDegree*Q^3
  omega

/-- Sum a sharp bound on good lines and a finite-cover bound on the
exceptional lines. The resulting error is uniform in the number of lines. -/
theorem sum_slices_le {S : Type*} [Fintype S] (bad : Finset S) (n : S → ℕ)
    {Q r s g rank d : ℕ} (hS : Fintype.card S = Q^3) (hr : r ≤ s) (hs : 0 < s)
    (hbad : bad.card ≤ d*Q^2)
    (hgood : ∀ b ∉ bad, n b ≤ Q + 2*g*s+r) (hdeg : ∀ b ∈ bad, n b ≤ rank*Q) :
    ∑ b, n b ≤ Q^4 + (2*g+1+rank*d)*Q^3*s := by
  classical
  have hadd : ∑ b, n b ≤ ∑ b : S, ((Q+2*g*s+r) + if b ∈ bad then rank*Q else 0) := by
    apply Finset.sum_le_sum
    intro b _
    by_cases h : b ∈ bad
    · simpa [h] using (hdeg b h).trans (Nat.le_add_left (rank*Q) (Q+2*g*s+r))
    · simpa [h] using hgood b h
  rw [Finset.sum_add_distrib] at hadd
  simp [hS, Finset.sum_ite_mem, Nat.mul_comm] at hadd
  have hB := Nat.mul_le_mul_left (rank*Q) hbad
  have hs' := Nat.mul_le_mul_left (rank*d*Q^3) (show 1 ≤ s from hs)
  have hr' := Nat.mul_le_mul_left (Q^3) hr
  nlinarith

/-- Once the smaller Frobenius factor dominates the fixed error, the
unramified mass gives the half-main-term estimate for any selected twist. -/
theorem half_main_of_slices {G : Type*} [Fintype G] (a : G) (count : G → ℕ)
    {Q r s B C good : ℕ} (hQ : Q=r*s) (hs : 0<s)
    (hmass : ∑ g, count g = Fintype.card G * good)
    (hgood : Q^4 ≤ good + B*Q^3)
    (hupper : ∀ g, count g ≤ Q^4+C*Q^3*s)
    (hr : 2*Fintype.card G*(B+C) ≤ r) : Q^4 ≤ 2 * count a := by
  apply half_main_of_mass a count hmass hgood hupper
  have hB := Nat.mul_le_mul_left (Fintype.card G*B*Q^3) (show 1 ≤ s from hs)
  have hC := Nat.mul_le_mul_right (C*Q^3*s) (Nat.sub_le (Fintype.card G) 1)
  have hR := Nat.mul_le_mul_right (Q^3*s) hr
  have he : Q^4 = r*s*Q^3 := by rw [← hQ]; ring
  rw [he]
  nlinarith

end HereditaryAtomicity.PrimeCounterexample.MixedSliceSummation

import HereditaryAtomicity.PrimeCounterexample.MixedSliceSummation

/-! # Summation over slope triples in an arbitrary extension of constants -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedSlopeCounting

/-- Remove the zeros of one polynomial defined over the ground field and sum
uniform point bounds on the resulting good and exceptional lines. -/
theorem sum_le {k L : Type*} [Field k] [Field L] [Fintype L] [Algebra k L]
    (H : MvPolynomial (Fin 3) k) (hH : H ≠ 0) (count : (Fin 3 → L) → ℕ)
    {r s g rank : ℕ} (hrs : r ≤ s) (hs : 0 < s)
    (hgood : ∀ v, MvPolynomial.aeval v H ≠ 0 → count v ≤ Fintype.card L + 2*g*s+r)
    (hbad : ∀ v, count v ≤ rank*Fintype.card L) :
    ∑ v, count v ≤ (Fintype.card L)^4 + (2*g+1+rank*H.totalDegree)*(Fintype.card L)^3*s := by
  classical
  let H' := MvPolynomial.map (algebraMap k L) H
  have hH' : H' ≠ 0 := fun hz => hH ((MvPolynomial.map_injective _ (algebraMap k L).injective)
    (hz.trans (map_zero _).symm))
  let bad := Finset.univ.filter fun v : Fin 3 → L => MvPolynomial.eval v H' = 0
  have hbadsize : bad.card ≤ H.totalDegree * (Fintype.card L)^2 := by
    have hd : H'.totalDegree = H.totalDegree := by
      simp only [H', MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective H (algebraMap k L).injective]
    simpa only [hd, Nat.card_eq_fintype_card] using MixedSliceSummation.bad_slopes_le hH'
  apply MixedSliceSummation.sum_slices_le bad count (Q := Fintype.card L) (g := g) (rank := rank)
    (d := H.totalDegree) (by simp) hrs hs hbadsize
  · intro v hv
    apply hgood v
    simpa only [bad, Finset.mem_filter, Finset.mem_univ, true_and,
      H', MvPolynomial.eval_map, MvPolynomial.aeval_def] using hv
  · exact fun v _ => hbad v

end HereditaryAtomicity.PrimeCounterexample.MixedSlopeCounting

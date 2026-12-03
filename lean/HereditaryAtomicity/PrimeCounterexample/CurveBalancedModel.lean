import HereditaryAtomicity.PrimeCounterexample.CurveBalancedRound

/-! # The tracked children of a balanced schedule model -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule.BalancedRoundModel

open HereditaryAtomicity.CharTwoCounterexample

variable {p : ℕ} [hp : Fact p.Prime] {S T : Stage (CurveSeed.Ring p) (CommonField p) p}
    {a : S.Request} (M : BalancedRoundModel p S T a)

abbrev n := BalancedCover.smallExponent p M.auxPrime
abbrev m := p*M.auxPrime - M.n

/-- The surviving coordinate in the first specialization. -/
def left : T.ring := M.affine (FactorCover.B a.val M.m M.n)

/-- The surviving coordinate in the second specialization. -/
def right : T.ring := M.affine (FactorCover.C a.val M.m M.n)

/-- The exact degree, coprimality and size ratios used in descent. -/
theorem exponents : M.m+M.n=p*M.auxPrime ∧ (p*M.auxPrime).Coprime M.n ∧
    2*M.n < p*M.auxPrime ∧ p*M.auxPrime < 3*M.n ∧ ¬p ∣ M.m ∧ 0<M.m ∧ 0<M.n := by
  obtain ⟨hc,hh,ht,_⟩ := BalancedCover.smallExponent_spec hp.out M.prime M.large
  change 2*M.n < p*M.auxPrime at hh
  change p*M.auxPrime < 3*M.n at ht
  have he : M.m+M.n=p*M.auxPrime := by dsimp only [m]; omega
  have hn := hp.out.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hc).1
  exact ⟨he,hc,hh,ht,fun h => hn ((Nat.dvd_add_right h).mp (by rw [he]; exact dvd_mul_right p _)),
    by omega,by omega⟩

theorem product : (M.left : CommonField p) * (M.right : CommonField p) = (a.val : CommonField p) := by
  change (M.affine _ : CommonField p) * (M.affine _ : CommonField p) = _
  rw [← Subalgebra.coe_mul, ← map_mul, FactorCover.mul_coordinates, M.fixes]

theorem powers : M.left^M.m + M.right^M.n = 1 := by
  change (M.affine _)^M.m + (M.affine _)^M.n = 1
  rw [← map_pow, ← map_pow, ← map_add, FactorCover.add_powers, map_one]

/-- The two tracked children survive at explicit lifts of every geometric
old endpoint zero to the actual embedded prepared stage. -/
theorem survival (he : (T.endpoint : CommonField p) = S.endpoint)
    {Ω : Type*} [Field Ω] (φ : S.ring →+* Ω) (hφ : φ S.endpoint = 0) :
    ∃ l r : T.ring →+* Ω,
      (∀ b : S.ring, l (M.affine (algebraMap S.ring _ b)) = φ b ∧
        r (M.affine (algebraMap S.ring _ b)) = φ b) ∧
      l T.endpoint = 0 ∧ r T.endpoint = 0 ∧ l M.left = 1 ∧ l M.right = 0 ∧
      r M.left = 0 ∧ r M.right = 1 := by
  obtain ⟨_,_,_,_,_,hm,hn⟩ := M.exponents
  exact balanced_stage_zero_lifts a hm hn M.affine M.fixes he φ hφ

/-- The smaller-child formula exceeds one whenever the old size is at
least three, as it is for a multiple of a scheduled endpoint of size
greater than seven. -/
theorem new_size_gt_one {s : ℚ} (hs : 3 ≤ s) : 1 < (M.n:ℚ)*s/(p*M.auxPrime) :=
  balanced_size_gt_one hp.out M.prime M.large hs

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule.BalancedRoundModel

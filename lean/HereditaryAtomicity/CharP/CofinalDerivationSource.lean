import HereditaryAtomicity.CharP.FrobeniusBasis

/-!
# A source imperfection witness divisible by a prescribed element

If every source multiple of a nonzero element were an ambient pth power,
division by that element would place the entire source in the pth-power
subfield. Fraction decomposition would then make the ambient fraction field
perfect. This supplies the source element used for cofinal component escape, without a
transcendence-degree or imperfection-degree hypothesis.
-/

namespace HereditaryAtomicity.CharP.Cofinal

variable {R K : Type*} [CommRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Some source multiple of every nonzero source element lies outside the
ambient pth powers when the actual fraction field is imperfect. -/
theorem exists_mul_not_mem_pthPowers (y₀ : R) (hy₀ : y₀ ≠ 0)
    (himperfect : ¬ Function.Surjective (fun x : K => x ^ p)) :
    ∃ b : R, algebraMap R K (b * y₀) ∉ pthPowers K p := by
  classical
  by_contra! hall
  have hyK : algebraMap R K y₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hy₀
  have hyPow : algebraMap R K y₀ ∈ pthPowers K p := by
    simpa only [one_mul] using hall 1
  have hsource (b : R) : algebraMap R K b ∈ pthPowers K p := by
    have h := (pthPowers K p).div_mem (hall b) hyPow
    simpa only [map_mul, mul_div_cancel_right₀ _ hyK] using h
  apply himperfect
  intro x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  exact (mem_pthPowers K p _).mp ((pthPowers K p).div_mem (hsource a) (hsource b))

/-- A nonzero source imperfection witness can be chosen divisible in the
original source by the prescribed nonzero element. -/
theorem exists_nonzero_dvd_not_mem_pthPowers (y₀ : R) (hy₀ : y₀ ≠ 0)
    (himperfect : ¬ Function.Surjective (fun x : K => x ^ p)) :
    ∃ π : R, π ≠ 0 ∧ y₀ ∣ π ∧ algebraMap R K π ∉ pthPowers K p := by
  obtain ⟨b, hb⟩ := exists_mul_not_mem_pthPowers p y₀ hy₀ himperfect
  refine ⟨b * y₀, ?_, dvd_mul_left y₀ b, hb⟩
  intro hz
  exact hb (by simpa only [hz, map_zero] using (pthPowers K p).zero_mem)

end HereditaryAtomicity.CharP.Cofinal

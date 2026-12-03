import HereditaryAtomicity.PrimeCounterexample.DivisorCutoff

/-! # Divisor descent through contracting nonnormal affine stages -/

namespace HereditaryAtomicity.PrimeCounterexample
open CharTwoCounterexample SmallDivisorDescent StageUnion

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]

/-- Contraction to the preceding affine order in its own fraction field
composes across any finite interval. -/
theorem finite_stage_contraction (A : ℕ →o Subalgebra k K)
    (hstep : ∀ n x, x ∈ Subfield.closure (A n : Set K) → x ∈ A (n+1) → x ∈ A n)
    {i j : ℕ} (hij : i ≤ j) {x : K} (hF : x ∈ Subfield.closure (A i : Set K)) :
    x ∈ A j → x ∈ A i := by
  induction j, hij using Nat.le_induction with
  | base => exact id
  | succ j hij ih =>
    exact fun h => ih (hstep j x (Subfield.closure_mono (A.monotone hij) hF) h)

/-- Every actual element of the union in an earlier fraction field
belongs to that earlier affine order. -/
theorem stage_union_contraction (A : ℕ →o Subalgebra k K)
    (hstep : ∀ n x, x ∈ Subfield.closure (A n : Set K) → x ∈ A (n+1) → x ∈ A n)
    (i : ℕ) {x : K} (hx : x ∈ ring A) (hF : x ∈ Subfield.closure (A i : Set K)) :
    x ∈ A i := by
  obtain ⟨j,hj⟩ := (mem_ring A).mp hx
  exact finite_stage_contraction A hstep (Nat.le_max_left i j) hF
    (A.monotone (Nat.le_max_right i j) hj)

/-- Reflection of divisibility depends on contraction in the old field.
It applies also at the singular stages of the pure tower. -/
theorem stage_dvd_iff_union_dvd_of_contraction (A : ℕ →o Subalgebra k K)
    (hstep : ∀ n x, x ∈ Subfield.closure (A n : Set K) → x ∈ A (n+1) → x ∈ A n)
    (i : ℕ) (g f : A i) : g ∣ f ↔ inclusion A i g ∣ inclusion A i f := by
  refine ⟨map_dvd (inclusion A i),?_⟩
  rintro ⟨c,hc⟩
  have he : (f : K) = (g : K)*(c : K) := congrArg Subtype.val hc
  by_cases hg : (g : K)=0
  · exact ⟨0,Subtype.ext (by change (f : K)=(g : K)*0; simpa [hg] using he)⟩
  have hquot : (c : K)=(f : K)/(g : K) := (eq_div_iff hg).mpr ((mul_comm ..).trans he.symm)
  have hF : (c : K) ∈ Subfield.closure (A i : Set K) :=
    hquot ▸ div_mem (Subfield.subset_closure f.property) (Subfield.subset_closure g.property)
  have hm := stage_union_contraction A hstep i c.property hF
  exact ⟨⟨c,hm⟩,Subtype.ext he⟩

/-- The signed ordinary stages and the inserted gap covers therefore
give bounded-exponent blocks in the known stage of the divisor. The
cofactor may occur arbitrarily far into the union. -/
theorem stage_divisor_form_of_contracting_tower (A : ℕ →o Subalgebra k K) (c n : ℕ)
    (f : A c) (hf : f ≠ 0) (ordinary : ℕ → Prop)
    (t : ∀ i, A (i+1)) (size : K → ℝ) (R : ℕ)
    (steps : InterleavedDivisorSteps (afterCutoff A c) f (fun i => ordinary (c+i))
      (fun i => t (c+i)) size R)
    (hstep : ∀ i x, x ∈ Subfield.closure (A i : Set K) → x ∈ A (i+1) → x ∈ A i)
    (g : A (c+n)) (hg : inclusion A (c+n) g ∣ inclusion A c f) (hsmall : size g < 1) :
    ∃ (b : A c) (s : Finset ℕ) (a : ℕ → ℕ), b ∣ f ∧ size b ≤ size g ∧
      (∀ i ∈ s, i<n ∧ ordinary (c+i) ∧ 0<a i ∧ a i≤R) ∧
      (g : K) = b*∏ i ∈ s, (t (c+i) : K)^a i := by
  let f' : A (c+n) := Subalgebra.inclusion (A.monotone (Nat.le_add_right c n)) f
  have hdiv : g ∣ f' := (stage_dvd_iff_union_dvd_of_contraction A hstep _ g f').mpr hg
  exact steps.stage_divisor_form hf n g hdiv hsmall

end HereditaryAtomicity.PrimeCounterexample

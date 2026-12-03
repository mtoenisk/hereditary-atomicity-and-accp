import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorCutoff

/-! # Intrinsic norm length on a finite stage with its arithmetic boundary -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial CharTwoCounterexample
open scoped Polynomial RatFunc WithZero

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k⟮X⟯ Ω]

/-- The weight is the scale recorded on the arithmetic field. This also
handles zero when a gap certificate ranges over the entire affine order. -/
theorem completeSize_eq_scale_log (F : IntermediateField k⟮X⟯ Ω) [FiniteDimensional k⟮X⟯ F]
    (v : Valuation F ℤᵐ⁰) (hf : RealizesSeedNorm (k := k) v) (s : ℚ)
    (scale : s=8/(Module.finrank k⟮X⟯ F : ℚ)) (a : F) :
    completeSize k (a:Ω) = ((s*(v a).log:ℚ):ℝ) := by
  change 8*(seedPoleSize (k := k) (a:Ω):ℝ)=_
  by_cases h : a=0
  · subst a
    rw [seedPoleSize_on_field F (0:F)]
    simp [OnePole.poleSize]
  rw [seedPoleSize_eq_normalized_log F v hf a h,scale]
  push_cast
  ring

/-- Every arithmetic realization of the original seed coordinate has
weighted size eight, including after a change of finite field model. -/
theorem complete_seed_normalization (F : IntermediateField k⟮X⟯ Ω) [FiniteDimensional k⟮X⟯ F]
    (v : Valuation F ℤᵐ⁰) (hf : RealizesSeedNorm (k := k) v) (s : ℚ)
    (scale : s=8/(Module.finrank k⟮X⟯ F : ℚ)) (a : F)
    (coordinate : (a:Ω)=algebraMap k⟮X⟯ Ω RatFunc.X) : s*(v a).log=8 := by
  have h := (completeSize_eq_scale_log F v hf s scale a).symm
  have e : completeSize k (a:Ω)=8 := by
    rw [coordinate]
    change 8*(seedPoleSize (k := k) (algebraMap k⟮X⟯ Ω RatFunc.X) : ℝ)=8
    rw [seedPoleSize_coordinate]
    norm_num
  exact_mod_cast h.trans e

/-- A zero-size integral arithmetic function is a literal constant of
the seed when the arithmetic boundary has its prescribed residue field. -/
theorem constant_of_completeSize_zero [Algebra k[X] Ω] [Algebra k Ω] [IsScalarTower k k[X] Ω]
    [IsScalarTower k k⟮X⟯ Ω]
    (F : IntermediateField k⟮X⟯ Ω) [FiniteDimensional k⟮X⟯ F]
    (v : Valuation F ℤᵐ⁰) (hf : RealizesSeedNorm (k := k) v) {s : ℚ} (hs : 0<s)
    (scale : s=8/(Module.finrank k⟮X⟯ F : ℚ))
    (residue : ∀ a : F, v a=1 → ∃ c : k,v (a-algebraMap k F c)<1)
    (pos : ∀ a : F, IsIntegral k[X] (a:Ω) → 0≤(v a).log)
    (a : F) (nz : a≠0) (integral : IsIntegral k[X] (a:Ω)) (hz : completeSize k (a:Ω)=0) :
    ∃ c : k, algebraMap k Ω c=(a:Ω) := by
  let : IsScalarTower k F Ω := IsScalarTower.to₁₃₄ k k⟮X⟯ F Ω
  rw [completeSize_eq_scale_log F v hf s scale a] at hz
  have hq : s*(v a).log=0 := by exact_mod_cast hz
  have hl : (v a).log=0 := by exact_mod_cast (mul_eq_zero.mp hq).resolve_left hs.ne'
  have hv : v a=1 := by rw [← WithZero.exp_log (v.ne_zero_iff.mpr nz),hl,WithZero.exp_zero]
  obtain ⟨c,hc⟩ := residue a hv
  let b := a-algebraMap k F c
  have hmem : IsIntegral k[X] (b:Ω) := by
    change IsIntegral k[X] ((a:Ω)-algebraMap F Ω (algebraMap k F c))
    rw [← IsScalarTower.algebraMap_apply k F Ω,IsScalarTower.algebraMap_apply k k[X] Ω]
    exact integral.sub isIntegral_algebraMap
  have hb : b=0 := by
    by_contra hn
    exact (not_lt_of_ge ((WithZero.log_le_log one_ne_zero (v.ne_zero_iff.mpr hn)).mp
      (by simpa only [WithZero.log_one] using pos b hmem))) hc
  refine ⟨c,?_⟩
  exact (IsScalarTower.algebraMap_apply k F Ω c).trans (congrArg Subtype.val (sub_eq_zero.mp hb).symm)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

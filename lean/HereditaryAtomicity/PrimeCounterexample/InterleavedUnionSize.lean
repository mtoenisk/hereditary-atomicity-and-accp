import HereditaryAtomicity.PrimeCounterexample.InterleavedRawPole

/-! # Norm length and constants in the interleaved directed union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial CharTwoCounterexample StageUnion
open scoped Polynomial RatFunc

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k⟮X⟯ Ω] [Algebra k[X] Ω]
    [IsScalarTower k[X] k⟮X⟯ Ω] (A : ℕ →o Subalgebra k[X] Ω)
    (integral : ∀ i, Algebra.IsIntegral k[X] (A i))

/-- A single function of the ambient element measures size in every stage.
The construction allows a different number of pure and cover steps in each round. -/
def interleavedUnionLength : NonnegativeAdditiveLength (ring A) := by
  let : Algebra.IsIntegral k[X] (ring A) := StageUnion.integral A integral
  exact seedNormLength (ring A)

theorem interleavedUnionLength_at (i : ℕ) (a : A i) :
    letI := integral i
    (interleavedUnionLength A integral).degree (inclusion A i a) = (seedNormLength (A i)).degree a := rfl

/-- At a cutoff with finite field F every positive size in the raw order
is at least eight divided by the full degree of F over the original seed. -/
theorem interleavedUnionLength_floor (i : ℕ) (F : IntermediateField k⟮X⟯ Ω)
    [FiniteDimensional k⟮X⟯ F] (mem : (A i : Set Ω) ⊆ F) (a : A i)
    (hp : 0 < (interleavedUnionLength A integral).degree (inclusion A i a)) :
    8 / (Module.finrank k⟮X⟯ F : ℝ) ≤ (interleavedUnionLength A integral).degree (inclusion A i a) := by
  let t := seedPoleSize (k := k) (a : Ω)
  change 0 < 8*(t : ℝ) at hp
  have ht : (0:ℚ)<t := by exact_mod_cast (pos_of_mul_pos_right hp (by norm_num : (0:ℝ)≤8))
  have h := seedPoleSize_floor F (⟨(a:Ω),mem a.property⟩ : F) ht
  change (1:ℚ) / (Module.finrank k⟮X⟯ F : ℚ) ≤ t at h
  change 8 / _ ≤ 8*(t : ℝ)
  have low : (1:ℝ) / (Module.finrank k⟮X⟯ F : ℝ) ≤ (t : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr h
  simpa only [mul_div_assoc',mul_one] using mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ)≤8)

/-- The same finite-field norm gives the exact integer lattice required
for the block-divisor cutoff on any raw stage, including inseparable ones. -/
theorem interleavedUnionLength_lattice (i : ℕ) (F : IntermediateField k⟮X⟯ Ω)
    [FiniteDimensional k⟮X⟯ F] (mem : (A i : Set Ω) ⊆ F) (a : A i) :
    ∃ n : ℤ, (interleavedUnionLength A integral).degree (inclusion A i a) =
      8 / (Module.finrank k⟮X⟯ F : ℝ) * n := by
  let b : F := ⟨(a:Ω),mem a.property⟩
  refine ⟨(Algebra.norm k⟮X⟯ b).intDegree,?_⟩
  change 8 * (seedPoleSize (k := k) (b:Ω) : ℝ) = _
  rw [seedPoleSize_on_field F b,OnePole.poleSize,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast]
  ring

variable [Algebra k Ω] [IsScalarTower k k[X] Ω]

/-- Constant terms computed at the cutoff are constants in the actual
affine union, including at ramified pure stages. -/
theorem interleavedUnionLength_zero_constant
    (constants : ∀ i, letI := integral i
      ∀ a : A i, a≠0 → (seedNormLength (A i)).degree a=0 → ∃ c : k, algebraMap k (A i) c=a)
    (x : ring A) (hx : x≠0) (hz : (interleavedUnionLength A integral).degree x=0) :
    ∃ c : k, algebraMap k (ring A) c=x := by
  obtain ⟨i,hi⟩ := (mem_ring A).mp x.property
  let a : A i := ⟨x,hi⟩
  let := integral i
  obtain ⟨c,hc⟩ := constants i a (fun h => hx (Subtype.ext (congrArg (fun b : A i => (b : Ω)) h)))
    ((interleavedUnionLength_at A integral i a).symm.trans hz)
  let f := (inclusion A i).restrictScalars k
  exact ⟨c,(f.commutes c).symm.trans (congrArg f hc)⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

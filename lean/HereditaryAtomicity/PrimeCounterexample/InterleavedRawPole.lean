import HereditaryAtomicity.PrimeCounterexample.InterleavedBoundaryNorm
import HereditaryAtomicity.PrimeCounterexample.InterleavedPoleData

/-! # The raw affine order has the required pole length over the original seed -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial CharTwoCounterexample InterleavedBlockReturn
open scoped Polynomial RatFunc WithZero

variable {k Ω : Type*} [Field k] [Field Ω]

private local instance : DecidableEq (RatFunc k) := Classical.decEq _

/-- The starting infinity on the rational seed realizes its norm degree. -/
theorem rationalSeed_realizesNorm : RealizesSeedNorm (k := k) (RatFunc.inftyValuation k) := by
  intro x hx
  simp [RatFunc.inftyValuation_apply,RatFunc.inftyValuationDef,hx,Algebra.norm_self]

variable [Algebra k⟮X⟯ Ω] [Algebra k[X] Ω] [IsScalarTower k[X] k⟮X⟯ Ω]
    (D : Subalgebra k[X] Ω) [Algebra.IsIntegral k[X] D]
    (F : IntermediateField k⟮X⟯ Ω) [FiniteDimensional k⟮X⟯ F]
    [Algebra D F] [IsFractionRing D F]
    (embed : ∀ a : D, ((algebraMap D F a : F) : Ω)=(a : Ω))
    (v : Valuation F ℤᵐ⁰) (agree : RealizesSeedNorm (k := k) v)

include embed agree in
/-- The raw order uses the same number whether it is computed on the
union using norms or on this finite field using its boundary. -/
theorem seedNormLength_degree (a : D) (ha : a≠0) :
    (seedNormLength D).degree a =
      8 * ((((v (algebraMap D F a)).log : ℚ) / Module.finrank k⟮X⟯ F : ℚ) : ℝ) := by
  change 8 * (seedPoleSize (k := k) (a : Ω) : ℝ) = _
  rw [← embed a,seedPoleSize_eq_normalized_log F v agree _
    ((map_ne_zero_iff _ (IsFractionRing.injective D F)).mpr ha)]

include embed agree in
private theorem rawPole_nonnegative (a : D) (ha : a≠0) : 0 ≤ (v (algebraMap D F a)).log := by
  have n := (seedNormLength D).nonneg a ha
  rw [seedNormLength_degree D F embed v agree a ha] at n
  have nonneg : (0 : ℚ) ≤ ((v (algebraMap D F a)).log : ℚ) / Module.finrank k⟮X⟯ F := by
    exact_mod_cast (nonneg_of_mul_nonneg_right n (by norm_num : (0:ℝ)<8))
  have hpos : (0 : ℚ) < Module.finrank k⟮X⟯ F := by exact_mod_cast Module.finrank_pos
  have num := (le_div_iff₀ hpos).mp nonneg
  rw [zero_mul] at num
  exact_mod_cast num

variable [Algebra k Ω] [IsScalarTower k k[X] Ω] [Algebra k F] [IsScalarTower k D F]
  (cancel : ∀ x y : F, y≠0 → v x=v y → ∃ c : k, v (x-algebraMap k F c*y)<v x)

include embed agree cancel in
/-- The finite pole data for the projected first block now come from
norm-integrality and the rational residue, also on singular affine orders. -/
def rawPoleData : PoleData k D :=
  PoleData.ofBoundary v (rawPole_nonnegative D F embed v agree) cancel

include embed agree cancel in
/-- Size zero inside the raw order forces the element itself to be a
constant, which gives the scalar condition in its strict-chain subrings. -/
theorem seedNormLength_zero_constant (a : D) (ha : a≠0) (hz : (seedNormLength D).degree a=0) :
    ∃ c : k, algebraMap k D c=a := by
  rw [seedNormLength_degree D F embed v agree a ha] at hz
  have nz : (Module.finrank k⟮X⟯ F : ℚ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hdiv : ((v (algebraMap D F a)).log : ℚ) / Module.finrank k⟮X⟯ F=0 := by
    exact_mod_cast (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have hl : (v (algebraMap D F a)).log=0 := by exact_mod_cast (div_eq_zero_iff.mp hdiv).resolve_right nz
  have hn := (v.ne_zero_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective D F)).mpr ha))
  have val : v (algebraMap D F a)=1 := by rw [← WithZero.exp_log hn,hl,WithZero.exp_zero]
  obtain ⟨c,hc⟩ := cancel _ 1 one_ne_zero (val.trans v.map_one.symm)
  rw [val,mul_one,IsScalarTower.algebraMap_apply k D F,←map_sub] at hc
  refine ⟨c,Eq.symm (sub_eq_zero.mp ?_)⟩
  by_contra ne
  have hn' := v.ne_zero_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective D F)).mpr ne)
  have nonneg := rawPole_nonnegative D F embed v agree _ ne
  have val_le := (WithZero.log_le_log one_ne_zero hn').mp (by simpa only [WithZero.log_one] using nonneg)
  exact val_le.not_gt hc

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

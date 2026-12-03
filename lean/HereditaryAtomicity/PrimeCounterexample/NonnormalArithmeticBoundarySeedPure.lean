import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryResidue
import HereditaryAtomicity.PrimeCounterexample.InterleavedRawPole

/-! # Rational residue at the arithmetic seed and after a pure extension -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open scoped WithZero RatFunc

variable {k K L : Type*} [Field k] [Field K] [Field L]

private local instance seedResidueDecidableEq : DecidableEq k⟮X⟯ := Classical.decEq _

/-- Infinity of the rational function seed has rational residues. -/
theorem rationalSeed_residue (a : k⟮X⟯) (ha : RatFunc.inftyValuation k a=1) :
    ∃ c : k, RatFunc.inftyValuation k (a-algebraMap k k⟮X⟯ c)<1 := by
  let V := FunctionField.Chart.inftyValuationSubring k
  have hc := CurveRationalResidue.exists_cancel_of_surjective_residue
    (RatFunc.inftyValuation k) (algebraMap k V) (fun _ => rfl)
    (FunctionField.Chart.inftyValuationSubring.residue_algebraMap_surjective k)
    (x := a) (y := 1) one_ne_zero (ha.trans (map_one _).symm)
  simpa only [mul_one,ha] using hc

/-- The actual bottom arithmetic field inherits the seed norm and the
rational residue via its equivalence with the rational function field. -/
theorem rationalSeed_transport [Algebra k K] [Algebra k⟮X⟯ K] [IsScalarTower k k⟮X⟯ K]
    (v : Valuation K ℤᵐ⁰) (e : K ≃ₐ[k⟮X⟯] k⟮X⟯)
    (hv : ∀ a, v a=RatFunc.inftyValuation k (e a)) :
    RealizesSeedNorm (k := k) v ∧ ∀ a : K, v a=1 → ∃ c : k, v (a-algebraMap k K c)<1 := by
  have hsur : Function.Surjective (algebraMap k⟮X⟯ K) := fun a => ⟨e a,e.injective (e.commutes _)⟩
  have hdim : Module.finrank k⟮X⟯ K=1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ⟨(algebraMap k⟮X⟯ K).injective,hsur⟩
  constructor
  · intro a ha
    obtain ⟨b,rfl⟩ := hsur a
    rw [hv,e.commutes,Algebra.norm_algebraMap,hdim,pow_one]
    simpa only [Algebra.norm_self,MonoidHom.id_apply,Algebra.algebraMap_self_apply] using
      rationalSeed_realizesNorm b ((map_ne_zero_iff _ (algebraMap k⟮X⟯ K).injective).mp ha)
  · intro a ha
    obtain ⟨c,hc⟩ := rationalSeed_residue (e a) ((hv a).symm.trans ha)
    exact ⟨c,by rwa [hv,map_sub,IsScalarTower.algebraMap_apply k k⟮X⟯ K,e.commutes]⟩

/-- Full degree scaling of the actual boundary on a purely inseparable
arithmetic extension carries the seed norm irrespective of the chosen power map. -/
theorem realizesSeedNorm_of_scaled_pure [Algebra k⟮X⟯ K] [Algebra k⟮X⟯ L] [Algebra K L]
    [IsScalarTower k⟮X⟯ K L] [FiniteDimensional k⟮X⟯ K] [FiniteDimensional K L]
    (p d : ℕ) [Fact p.Prime] [CharP K p] (degree : Module.finrank K L=p^d)
    (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰)
    (scale : ∀ b : K, w (algebraMap K L b)=(v b)^(p^d))
    (power : ∀ a : L, ∃ b : K, algebraMap K L b=a^(p^d))
    (old : RealizesSeedNorm (k := k) v) : RealizesSeedNorm (k := k) w := by
  intro a ha
  obtain ⟨b,hb⟩ := power a
  have norm := norm_eq_full_pure_power p d degree a b hb
  have he := scale b
  rw [hb,map_pow] at he
  have hval := (pow_left_inj₀ zero_le zero_le (pow_ne_zero d (Fact.out : p.Prime).ne_zero)).mp he
  rw [hval,← norm,old _ (Algebra.norm_ne_zero_iff.mpr ha),Algebra.norm_norm]

/-- Rationality of the old residue passes through a purely inseparable
extension over perfect constants with the indicated restriction of valuations. -/
theorem rational_residue_of_scaled_pure (p d : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰) {n : ℕ} (hn : n≠0)
    (scale : ∀ b : K, w (algebraMap K L b)=(v b)^n)
    (power : ∀ a : L, ∃ b : K, algebraMap K L b=a^(p^d))
    (old : ∀ a : K, v a=1 → ∃ c : k, v (a-algebraMap k K c)<1)
    (a : L) (ha : w a=1) : ∃ c : k, w (a-algebraMap k L c)<1 := by
  have : CharP L p := charP_of_injective_algebraMap' k p
  obtain ⟨b,hb⟩ := power a
  have hu : v b=1 := (pow_eq_one_iff_of_nonneg zero_le hn).mp (by rw [← scale,hb,map_pow,ha,one_pow])
  obtain ⟨c,hc⟩ := old b hu
  obtain ⟨t,ht⟩ := (iterateFrobeniusEquiv k p d).surjective c
  change t^(p^d)=c at ht
  refine ⟨t,(pow_lt_one_iff_of_nonneg zero_le (pow_ne_zero d (Fact.out : p.Prime).ne_zero)).mp ?_⟩
  rw [← map_pow,sub_pow_char_pow,← hb,← map_pow,ht,IsScalarTower.algebraMap_apply k K L,← map_sub,scale]
  exact pow_lt_one₀ zero_le hc hn

/-- A rational residue representative cancels the leading term in any
pair with equal valuation. -/
theorem cancel_of_rational_residue [Algebra k K] (v : Valuation K ℤᵐ⁰)
    (rat : ∀ a : K, v a=1 → ∃ c : k, v (a-algebraMap k K c)<1)
    {x y : K} (hy : y≠0) (hxy : v x=v y) : ∃ c : k, v (x-algebraMap k K c*y)<v x := by
  have hy' := v.ne_zero_iff.mpr hy
  obtain ⟨c,hc⟩ := rat (x/y) (by rw [map_div₀,hxy,div_self hy'])
  refine ⟨c,?_⟩
  rw [show x-algebraMap k K c*y=(x/y-algebraMap k K c)*y by
    rw [sub_mul,div_mul_cancel₀ x hy],map_mul,hxy]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hc (pos_iff_ne_zero.mpr hy')

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

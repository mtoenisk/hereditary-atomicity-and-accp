import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryPrime
import HereditaryAtomicity.PrimeCounterexample.CurveRationalResidue

/-! # Relative residue and norm at the unique arithmetic prime -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain CharTwoCounterexample.SmallDivisorDescent
open scoped WithZero RatFunc

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

private theorem approximate_from_residue {V W : Type*} [CommRing V] [IsDedekindDomain V]
    [CommRing W] [IsDedekindDomain W] [Algebra V W] [Module.Finite V W] [FaithfulSMul V W] [Algebra W L] [IsFractionRing W L]
    (P : HeightOneSpectrum V) (q : P.asIdeal.primesOver W) (hf : q.1.inertiaDeg V=1)
    {z : L} (hz : (above P q).valuation L z ≤ 1) :
    ∃ b : V, (above P q).valuation L (z-algebraMap W L (algebraMap V W b)) < 1 := by
  let Q := above P q
  let : q.1.LiesOver P.asIdeal := q.2.2
  let : q.1.IsMaximal := Q.isMaximal
  let : Field (V ⧸ P.asIdeal) := Ideal.Quotient.field _
  let : Field (W ⧸ q.1) := Ideal.Quotient.field _
  have dim : Module.finrank (V ⧸ P.asIdeal) (W ⧸ q.1)=1 :=
    (Ideal.inertiaDeg_eq_of_isMaximal P.asIdeal q.1).symm.trans hf
  have sur := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp dim).2
  obtain ⟨a,ha⟩ := Q.exists_valuation_sub_lt_of_integer hz 1
  obtain ⟨b₀,hb₀⟩ := sur (Ideal.Quotient.mk _ a)
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b₀
  have hm : a-algebraMap V W b ∈ q.1 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,sub_eq_zero]
    exact hb₀.symm
  have hb := (Q.valuation_lt_one_iff_mem (K := L) _).mpr hm
  change Q.valuation L (algebraMap W L (a-algebraMap V W b))<1 at hb
  rw [map_sub] at hb
  have ha' : Q.valuation L (algebraMap W L a-z) < 1 := ha
  rw [(Q.valuation L).map_sub_swap] at ha'
  refine ⟨b,?_⟩
  rw [show z-algebraMap W L (algebraMap V W b)=
    (z-algebraMap W L a)+(algebraMap W L a-algebraMap W L (algebraMap V W b)) by abel]
  exact ((Q.valuation L).map_add _ _).trans_lt (max_lt ha' hb)

variable [Algebra.IsSeparable K L]

/-- Total ramification identifies the relative norm valuation and
lets every residue-unit of the new field be approximated in the old one. -/
theorem norm_and_approximation_of_scaled_separable (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰)
    (hv : Function.Surjective v) (hw : Function.Surjective w)
    (scale : ∀ a : K, w (algebraMap K L a)=(v a)^Module.finrank K L) :
    (∀ a : L, a≠0 → (v (Algebra.norm K a)).log=(w a).log) ∧
    ∀ a : L, w a=1 → ∃ b : K, v b=1 ∧ w (a-algebraMap K L b)<1 := by
  let V := v.valuationSubring
  obtain ⟨dv,P,hP⟩ := discrete_boundary_as_height_one_prime v hv
  let : IsDiscreteValuationRing V := dv
  let W := ↥(integralClosure V L)
  let : IsDedekindDomain W := integralClosure.isDedekindDomain V K L
  let : IsFractionRing W L := IsIntegralClosure.isFractionRing_of_finite_extension V K L W
  let : Module.Finite V W := IsIntegralClosure.finite V K L W
  let : Module.IsTorsionFree V L := Module.IsTorsionFree.trans_faithfulSMul V K L
  let : Module.IsTorsionFree V W := IsIntegralClosure.isTorsionFree V L
  obtain ⟨q,hq,_,hf,hu⟩ := arithmetic_boundary_prime (W := W) P w hw (hP.symm ▸ scale)
  refine ⟨fun a ha => ?_,fun a ha => ?_⟩
  · simpa only [hP,hq,hf,Nat.cast_one,one_mul] using MixedInfinityNorm.log_norm_of_unique (K := K) P q hu a ha
  · obtain ⟨c,hc⟩ := approximate_from_residue P q hf (z := a) (hq.symm ▸ ha.le)
    rw [hq,← IsScalarTower.algebraMap_apply V W L,IsScalarTower.algebraMap_apply V K L] at hc
    refine ⟨algebraMap V K c,?_,hc⟩
    have eq := w.map_eq_of_sub_lt (x := a) (y := algebraMap K L (algebraMap V K c))
      (by rwa [w.map_sub_swap,ha])
    rw [scale,ha] at eq
    exact (pow_eq_one_iff_of_nonneg zero_le (Module.finrank_pos (R := K) (M := L)).ne').mp eq

variable {k : Type*} [Field k]

/-- Agreement with the seed norm is preserved on the selected arithmetic
fields, independently of their ambient geometric coefficient extension. -/
theorem realizesSeedNorm_of_scaled_separable [Algebra k⟮X⟯ K] [Algebra k⟮X⟯ L] [IsScalarTower k⟮X⟯ K L]
    [FiniteDimensional k⟮X⟯ K] (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰)
    (hv : Function.Surjective v) (hw : Function.Surjective w)
    (scale : ∀ a : K, w (algebraMap K L a)=(v a)^Module.finrank K L)
    (old : RealizesSeedNorm (k := k) v) : RealizesSeedNorm (k := k) w := by
  intro a ha
  rw [← (norm_and_approximation_of_scaled_separable v w hv hw scale).1 a ha,
    old _ (Algebra.norm_ne_zero_iff.mpr ha),Algebra.norm_norm]

/-- Rationality of the residue over the fixed constants passes to the
arithmetic extension selected by the full valuation scaling. -/
theorem rational_residue_of_scaled_separable [Algebra k K] [Algebra k L] [IsScalarTower k K L]
    (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰)
    (hv : Function.Surjective v) (hw : Function.Surjective w)
    (scale : ∀ a : K, w (algebraMap K L a)=(v a)^Module.finrank K L)
    (old : ∀ a : K, v a=1 → ∃ c : k, v (a-algebraMap k K c)<1)
    (a : L) (ha : w a=1) : ∃ c : k, w (a-algebraMap k L c)<1 := by
  obtain ⟨b,hb,h⟩ := (norm_and_approximation_of_scaled_separable v w hv hw scale).2 a ha
  obtain ⟨c,hc⟩ := old b hb
  refine ⟨c,?_⟩
  rw [show a-algebraMap k L c=(a-algebraMap K L b)+algebraMap K L (b-algebraMap k K c) by
    rw [map_sub,← IsScalarTower.algebraMap_apply k K L]; abel]
  exact (w.map_add _ _).trans_lt (max_lt h ((scale _).trans_lt (pow_lt_one₀ zero_le hc Module.finrank_pos.ne')))

/-- Equal arithmetic poles cancel over the original constants. -/
theorem exists_cancel_of_scaled_separable [Algebra k K] [Algebra k L] [IsScalarTower k K L]
    (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰) (hv : Function.Surjective v) (hw : Function.Surjective w)
    (scale : ∀ a : K, w (algebraMap K L a)=(v a)^Module.finrank K L)
    (old : ∀ a : K, v a=1 → ∃ c : k, v (a-algebraMap k K c)<1)
    {x y : L} (hy : y≠0) (hxy : w x=w y) : ∃ c : k, w (x-algebraMap k L c*y)<w x := by
  have hy' := w.ne_zero_iff.mpr hy
  obtain ⟨c,hc⟩ := rational_residue_of_scaled_separable v w hv hw scale old (x/y)
    (by rw [map_div₀,hxy,div_self hy'])
  refine ⟨c,?_⟩
  rw [show x-algebraMap k L c*y=(x/y-algebraMap k L c)*y by
    rw [sub_mul,div_mul_cancel₀ x hy],map_mul,hxy]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hc (pos_iff_ne_zero.mpr hy')

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

import HereditaryAtomicity.PrimeCounterexample.MixedInfinityNorm
import Mathlib.RingTheory.Norm.Transitivity

/-! # Poles of affine integral elements after pure and separable steps -/

namespace HereditaryAtomicity.PrimeCounterexample

open IsDedekindDomain CharTwoCounterexample.SmallDivisorDescent
open scoped WithZero IntermediateField

/-- Each normalized field valuation produced by the pure or arithmetic
steps supplies the actual Dedekind chart and prime needed by the next
prime-degree cover. The normalized adic valuation is equal to the given one. -/
theorem discrete_boundary_as_height_one_prime {K : Type*} [Field K]
    (v : Valuation K ℤᵐ⁰) (hs : Function.Surjective v) :
    ∃ h : IsDiscreteValuationRing v.valuationSubring, letI := h
      ∃ P : HeightOneSpectrum v.valuationSubring, P.valuation K=v := by
  let V := v.valuationSubring
  obtain ⟨x,hx⟩ := hs (WithZero.exp (1:ℤ))
  let : v.IsNontrivial := ⟨x,by rw [hx]; exact WithZero.exp_ne_zero,
    by rw [hx]; exact (WithZero.one_lt_exp_iff.mpr (by decide)).ne'⟩
  let : IsDiscreteValuationRing V := inferInstanceAs (IsDiscreteValuationRing v.valuationSubring)
  let P := IsDiscreteValuationRing.maximalIdeal V
  refine ⟨inferInstance,P,?_⟩
  have h : (P.valuation K).valuationSubring = v.valuationSubring := by
    apply ValuationSubring.toSubring_injective
    rw [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring]
    ext a
    exact ⟨fun ⟨t,_,ht⟩ => ht ▸ t.property,fun ha => ⟨⟨a,ha⟩,trivial,rfl⟩⟩
  have he := (Valuation.isEquiv_iff_valuationSubring (P.valuation K) v).mpr h
  let a := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt (P.valuation K)
  let b := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v
  have H : a=he.orderMonoidIso.trans b := FunctionField.orderMonoidIso_withZeroMulInt_unique _ _
  ext y
  calc
    P.valuation K y = a ((P.valuation K).restrict y) :=
      (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
        (P.valuation_surjective K) y).symm
    _ = b (v.restrict y) := by rw [H]; exact congrArg b (he.orderMonoidIso_spec y)
    _ = v y := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective hs y

/-- The entire affine normalization after a separable cover still has
nonnegative pole orders. This uses only the separability of the current
step and its single rationally ramified boundary prime. -/
theorem integral_poles_nonnegative_of_unique_boundary
    {R V W K L : Type*} [CommRing R] [CommRing V] [IsDedekindDomain V]
    [CommRing W] [IsDedekindDomain W] [Algebra V W] [Module.Finite V W] [FaithfulSMul V W]
    [Field K] [Field L] [Algebra V K] [IsFractionRing V K] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [Algebra V L] [Algebra W L]
    [IsScalarTower V K L] [IsScalarTower V W L] [IsFractionRing W L] [IsIntegralClosure W V L]
    [Algebra R K] [Algebra R L] [IsScalarTower R K L]
    (P : HeightOneSpectrum V) (Q : P.asIdeal.primesOver W)
    (hu : ∀ q : P.asIdeal.primesOver W,q=Q) (hf : Q.val.inertiaDeg V=1)
    (hbase : ∀ a : K, a≠0 → IsIntegral R a → 0≤(P.valuation K a).log)
    (a : L) (ha : a≠0) (hi : IsIntegral R a) :
    0≤((above P Q).valuation L a).log := by
  have h := hbase (Algebra.norm K a) (Algebra.norm_ne_zero_iff.mpr ha) (Algebra.isIntegral_norm K hi)
  rwa [MixedInfinityNorm.log_norm_of_unique P Q hu a ha,hf,Nat.cast_one,one_mul] at h

/-- On a pure extension the normalized valuation can be computed directly
by raising to the pure degree. Integrality of that power descends to the
old affine normalization. -/
theorem integral_poles_nonnegative_of_pure
    {R K L : Type*} [CommRing R] [Field K] [Field L]
    [Algebra K L] [Algebra R K] [Algebra R L] [IsScalarTower R K L]
    (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰) (q : ℕ)
    (hbase : ∀ a : K, a≠0 → IsIntegral R a → 0≤(v a).log)
    (hpow : ∀ a : L, ∃ b : K, algebraMap K L b=a^q ∧ w a=v b)
    (a : L) (ha : a≠0) (hi : IsIntegral R a) : 0≤(w a).log := by
  obtain ⟨b,hb,hw⟩ := hpow a
  rw [hw]
  apply hbase
  · exact fun hz => pow_ne_zero q ha (hb.symm.trans (hz ▸ map_zero _))
  · exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K L) (algebraMap K L).injective).mp
      (hb.symm ▸ hi.pow q)

/-- A rational boundary and nonnegative poles on the affine ring force
every nonconstant affine function to have a strictly positive pole. -/
theorem positive_pole_of_rational_residue {k K : Type*} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) (v : Valuation K ℤᵐ⁰)
    (hres : ∀ a : K, v a=1 → ∃ c : k, v (a-algebraMap k K c)<1)
    (hpos : ∀ a ∈ A, a≠0 → 0≤(v a).log)
    (a : K) (ha : a ∈ A) (hnew : a ∉ (algebraMap k K).range) : 0<(v a).log := by
  have ha₀ : a≠0 := fun h => hnew ⟨0,(map_zero _).trans h.symm⟩
  refine lt_of_le_of_ne (hpos a ha ha₀) fun hz => ?_
  have hu : v a=1 := by rw [← WithZero.exp_log (v.ne_zero_iff.mpr ha₀),← hz,WithZero.exp_zero]
  obtain ⟨c,hc⟩ := hres a hu
  have hn : a-algebraMap k K c≠0 := fun he => hnew ⟨c,(sub_eq_zero.mp he).symm⟩
  have h := hpos _ (A.sub_mem ha (A.algebraMap_mem c)) hn
  have hneg := (WithZero.log_lt_log (v.ne_zero_iff.mpr hn) one_ne_zero).mpr hc
  simp only [WithZero.log_one,not_lt_of_ge h] at hneg

/-- Rational residue also rules out new algebraic constants in the whole
fraction field, independently of a presentation of its affine order. -/
theorem full_constants_of_rational_boundary {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    (v : Valuation K ℤᵐ⁰) (hres : ∀ a : K, v a=1 → ∃ c : k, v (a-algebraMap k K c)<1)
    (a : K) (ha : IsAlgebraic k a) : a ∈ (algebraMap k K).range := by
  classical
  have unit_value (x : K) (hx : x≠0) (hi : IsIntegral k x) : v x=1 := by
    let L := k⟮x⟯
    let : FiniteDimensional k L := IntermediateField.adjoin.finiteDimensional hi
    let : Finite L := Module.finite_of_finite k
    let u := IntermediateField.AdjoinSimple.gen k x
    have hu : u≠0 := fun h => hx (congrArg Subtype.val h)
    obtain ⟨n,hn,hpow⟩ := (isUnit_iff_ne_zero.mpr hu).isOfFinOrder.exists_pow_eq_one
    apply (pow_eq_one_iff_of_nonneg zero_le hn.ne').mp
    change (v ((u:L):K))^n=1
    have hpow' : L.val u ^ n=(1:K) := (map_pow L.val u n).symm.trans ((congrArg L.val hpow).trans L.val.map_one)
    exact (map_pow v (L.val u) n).symm.trans ((congrArg v hpow').trans v.map_one)
  by_cases h : a=0
  · exact ⟨0,(map_zero _).trans h.symm⟩
  obtain ⟨c,hc⟩ := hres a (unit_value a h ha.isIntegral)
  refine ⟨c,?_⟩
  by_contra hn
  have hdiff := unit_value _ (sub_ne_zero.mpr (Ne.symm hn))
    (ha.isIntegral.sub (isIntegral_algebraMap (x := c)))
  exact hc.ne hdiff

end HereditaryAtomicity.PrimeCounterexample

import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedStage
import HereditaryAtomicity.PrimeCounterexample.BalancedInfinity

/-! # Balanced splits on actual mixed affine stages

A full generic field model of the factor cover gives normality of the entire affine
presentation, in arbitrary dimension. Both factors then lie in the same common overfield.
For a polynomial seed the prime-to-characteristic total-degree branch of the boundary
calculation survives all changes of constants.
-/

noncomputable section
open scoped Polynomial TensorProduct WithZero
namespace HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedBalanced

open CharTwoCounterexample IsDedekindDomain

variable {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  {p : ℕ} [Fact p.Prime] [CharP A p]

/-- Transfer the actual generic field model across the presentation isomorphism of the generic
fibre. This proves both properties of the affine algebra in every dimension. -/
theorem normalDomain_of_generic_model (f : A) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hpm : ¬p ∣ m) (hsum : p ∣ m+n)
    {E : Type*} [Field E] [Algebra (FractionRing A) E]
    (φ : FactorCover.Ring (algebraMap A (FractionRing A) f) m n ≃ₐ[FractionRing A] E) :
    IsDomain (FactorCover.Ring f m n) ∧ IsIntegrallyClosed (FactorCover.Ring f m n) := by
  let q := (FactorCover.baseChangeEquiv (FractionRing A) f m n).trans φ
  exact MixedNormality.normalDomain_balanced_of_genericFibre p f hm hn hpm hsum
    (q.injective.isDomain _)

/-- Both balanced factors are realized inside the prescribed common field over the old
embedding. An explicit field model is the input supplied by the boundary calculation. -/
theorem embed_balanced {U : Type*} [Field U] [IsAlgClosed U]
    (i : A →+* U) (hi : Function.Injective i) (f : A) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hpm : ¬p ∣ m) (hsum : p ∣ m+n)
    {E : Type*} [Field E] [Algebra (FractionRing A) E]
    (φ : FactorCover.Ring (algebraMap A (FractionRing A) f) m n ≃ₐ[FractionRing A] E) :
    let T := FactorCover.Ring f m n
    ∃ g : T →+* U, Function.Injective g ∧ g.comp (algebraMap A T) = i ∧ i.range ≤ g.range ∧
      (let b := g (FactorCover.B f m n)
       let c := g (FactorCover.C f m n)
       b*c = i f ∧ b^m + c^n = 1) := by
  let T := FactorCover.Ring f m n
  obtain ⟨_, _⟩ := normalDomain_of_generic_model f hm hn hpm hsum φ
  obtain ⟨_, _, _, _⟩ := BalancedCover.finite_free_etale p f hm hn hpm hsum
  obtain ⟨g, hg, hc, hi'⟩ := MixedEmbeddedStage.extend_embedding (algebraMap A T)
    (FaithfulSMul.algebraMap_injective A T) (algebraMap_isIntegral_iff.mpr inferInstance) i hi
  exact ⟨g, hg, hc, hi', by rw [← map_mul, FactorCover.mul_coordinates]; exact RingHom.congr_fun hc f,
    by rw [← map_pow, ← map_pow, ← map_add, FactorCover.add_powers, map_one]⟩

/-- If the geometric pole order is positive and prime to the characteristic, its primitive
denominator produces the full normal balanced cover of the old affine stage. -/
theorem normalDomain_of_primitive_pole {V : Type*} [CommRing V] [IsDedekindDomain V]
    [Algebra V (FractionRing A)] [IsFractionRing V (FractionRing A)]
    (v : HeightOneSpectrum V) (f : A) (L : ℕ) (hL : L.Prime) (hlarge : 6 < L)
    (hpos : 1 < v.valuation (FractionRing A) (algebraMap A _ f))
    (hprim : ¬p ∣ (v.valuation (FractionRing A) (algebraMap A _ f)).log.natAbs)
    (hlt : (v.valuation (FractionRing A) (algebraMap A _ f)).log.natAbs < L) :
    let n := BalancedCover.smallExponent p L
    let B := FactorCover.Ring f (p*L-n) n
    IsDomain B ∧ IsIntegrallyClosed B := by
  let K := FractionRing A
  let n := BalancedCover.smallExponent p L
  obtain ⟨E, _, _, ⟨φ⟩, _⟩ :=
    BalancedCover.exists_branch_of_pole_order (Ω := AlgebraicClosure K) p v hpos L hL hlarge hprim hlt
  obtain ⟨hcop, hhalf, hthird, _⟩ := BalancedCover.smallExponent_spec (Fact.out : p.Prime) hL hlarge
  change (p*L).Coprime n at hcop
  change 2*n < p*L at hhalf
  change p*L < 3*n at hthird
  have hsum : p*L-n+n = p*L := by omega
  have hp : p.Prime := Fact.out
  have hpm : ¬p ∣ p*L-n := by
    intro hd
    apply hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hcop).1
    apply (Nat.dvd_add_right hd).mp
    rw [hsum]
    exact dvd_mul_right p L
  exact normalDomain_of_generic_model f (by omega : 0 < p*L-n) (by omega : 0 < n) hpm
    (by rw [hsum]; exact dvd_mul_right p L) φ

open AffinePerfection
variable {ι k : Type*} [Nonempty ι] [Field k] [CharP k p]

/-- A genuine balanced split on the affine polynomial seed in any dimension. The choice of
auxiliary prime depends only on the original total degree. -/
theorem seed_normalDomain (f : MvPolynomial ι k) (L : ℕ) (hL : L.Prime) (hlarge : 6 < L)
    (hpos : 0 < f.totalDegree) (hprim : ¬p ∣ f.totalDegree) (hlt : f.totalDegree < L) :
    let n := BalancedCover.smallExponent p L
    let B := FactorCover.Ring f (p*L-n) n
    IsDomain B ∧ IsIntegrallyClosed B := by
  let R := MvPolynomial ι k
  let K := FractionRing R
  let V := MixedInfinityNorm.BoundaryBase ι k (K := K)
  let v := IsDiscreteValuationRing.maximalIdeal V
  have hf : f ≠ 0 := fun h => by simp [h] at hpos
  have h : v.valuation K (algebraMap R K f) = WithZero.exp (f.totalDegree : ℤ) := by
    rw [MixedInfinityNorm.boundary_valuation_eq_degreeInfinity, degreeInfinity,
      Valuation.extendToLocalization_apply_map_apply, polynomialDegreeValuation_apply_of_ne_zero _ _ hf]
  apply normalDomain_of_primitive_pole v f L hL hlarge
  · change 1 < v.valuation K (algebraMap R K f)
    rw [h, WithZero.one_lt_exp_iff]
    exact_mod_cast hpos
  · change ¬p ∣ (v.valuation K (algebraMap R K f)).log.natAbs
    simpa only [h, WithZero.log_exp, Int.natAbs_natCast] using hprim
  · change (v.valuation K (algebraMap R K f)).log.natAbs < L
    simpa only [h, WithZero.log_exp, Int.natAbs_natCast] using hlt

omit [CharP k p] in
attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- The arithmetic seed split above is geometrically normal and integral, even after an
infinite extension of constants. The exponents and auxiliary prime stay fixed. -/
theorem seed_geometric_normalDomain (l : Type*) [Field l] [Algebra k l] [CharP l p]
    (f : MvPolynomial ι k) (L : ℕ) (hL : L.Prime) (hlarge : 6 < L)
    (hpos : 0 < f.totalDegree) (hprim : ¬p ∣ f.totalDegree) (hlt : f.totalDegree < L) :
    let n := BalancedCover.smallExponent p L
    let B := FactorCover.Ring f (p*L-n) n
    IsDomain (l ⊗[k] B) ∧ IsIntegrallyClosed (l ⊗[k] B) := by
  let R := MvPolynomial ι k
  let R' := MvPolynomial ι l
  let i := algebraMap R R'
  let n := BalancedCover.smallExponent p L
  let B := FactorCover.Ring f (p*L-n) n
  have hd : (i f).totalDegree = f.totalDegree :=
    MixedGeometricSeed.totalDegree_change ι (algebraMap k l) f
  obtain ⟨_, _⟩ := seed_normalDomain (i f) L hL hlarge (hd ▸ hpos) (hd ▸ hprim) (hd ▸ hlt)
  let s := FactorCover.baseChangeEquiv R' f (p*L-n) n
  let g := (Algebra.IsPushout.cancelBaseChangeAlg k l R R' B).symm.toRingEquiv.trans s.toRingEquiv
  exact ⟨g.injective.isDomain _, IsIntegrallyClosed.of_equiv g.symm⟩

end HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedBalanced

import HereditaryAtomicity.PrimeCounterexample.NonnormalPairedFrobenius
import HereditaryAtomicity.PrimeCounterexample.NonnormalRequestTransport
import HereditaryAtomicity.PrimeCounterexample.NonnormalPureNormalization
import HereditaryAtomicity.AffinePerfection.GeometricProlongation
import HereditaryAtomicity.CharTwoCounterexample.OnePole

/-! # Arithmetic and geometric fields through a full pure step -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial
open scoped Polynomial IntermediateField WithZero

noncomputable section

private local instance (L : Type*) [CommRing L] [IsDomain L] : DecidableEq (RatFunc L) := Classical.decEq _

/-- The arithmetic and geometric rational seeds have a separable relative
field extension and precisely the same normalization of the pole order. -/
theorem rational_seed_geometric_pair (p : ℕ) [Fact p.Prime] (C : Type*) [Field C]
    [Algebra (ZMod p) C] [Algebra.IsSeparable (ZMod p) C] :
    let i := CharTwoCounterexample.OnePole.rationalConstantMap (algebraMap (ZMod p) C)
    letI := i.toAlgebra
    Algebra.IsSeparable (RatFunc (ZMod p)) (RatFunc C) ∧
      ∀ x : RatFunc (ZMod p), RatFunc.inftyValuation C (i x)=RatFunc.inftyValuation (ZMod p) x := by
  let k := ZMod p
  let K := RatFunc k
  let F := RatFunc C
  let i := CharTwoCounterexample.OnePole.rationalConstantMap (algebraMap k C)
  let := i.toAlgebra
  let : IsScalarTower k K F := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let S := separableClosure K F
  have hpol (f : k[X]) : i (algebraMap k[X] K f)=algebraMap C[X] F (f.map (algebraMap k C)) := by
    let φ := Polynomial.mapRingHom (algebraMap k C)
    have hj := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ
      (Polynomial.map_injective _ (algebraMap k C).injective)
    have h := RatFunc.map_apply_div φ hj f 1
    simp only [map_one,div_one] at h
    change (RatFunc.map φ hj) ((algebraMap k[X] (RatFunc k)) f)=(algebraMap C[X] (RatFunc C)) (φ f)
    exact h
  have hvar : (RatFunc.X : F) ∈ S := by
    have h := S.algebraMap_mem (RatFunc.X : K)
    change i (RatFunc.X : K) ∈ S at h
    rw [← RatFunc.algebraMap_X,hpol,Polynomial.map_X,RatFunc.algebraMap_X] at h
    exact h
  have hSP (f : C[X]) : algebraMap C[X] F f ∈ S := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => exact (map_add (algebraMap C[X] F) f g).symm ▸ S.add_mem hf hg
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_X]
      apply S.mul_mem _ (S.pow_mem hvar n)
      change algebraMap C F c ∈ separableClosure K F
      exact mem_separableClosure_iff.mpr (IsSeparable.tower_top K
        ((isSeparable_map_iff (IsScalarTower.toAlgHom k C F) (algebraMap C F).injective).mpr
          (Algebra.IsSeparable.isSeparable k c)))
  refine ⟨⟨fun x => mem_separableClosure_iff.mp ?_⟩,fun x => ?_⟩
  · induction x using RatFunc.induction_on with
    | f f g _ => exact S.div_mem (hSP f) (hSP g)
  · by_cases hz : x=0
    · simp [hz]
    change RatFunc.inftyValuationDef C (i x)=RatFunc.inftyValuationDef k x
    rw [RatFunc.inftyValuation_of_nonzero C ((map_ne_zero_iff _ i.injective).mpr hz),
      RatFunc.inftyValuation_of_nonzero k hz,CharTwoCounterexample.OnePole.intDegree_constantMap]

/-- The very same weighted parameter chosen from the arithmetic raw
order generates the entire geometric root field. Relative separability
of constants preserves the obstruction to being a pth power. -/
theorem pure_parameter_generates_both_root_fields {k C K F Ω : Type*}
    [Field k] [PerfectField k] [Field C] [PerfectField C] [Field K] [Field F] [Field Ω]
    [Algebra k K] [Algebra C F] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType C F]
    [Algebra K F] [Algebra.IsSeparable K F] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP C p] [CharP K p] [CharP F p] [CharP Ω p]
    (hk : Algebra.trdeg k K=1) (hC : Algebra.trdeg C F=1)
    (v : Valuation K ℤᵐ⁰) (w : K) (hprim : ¬(p:ℤ) ∣ (v w).log)
    (u : Ω) (d : ℕ) (hu : u^(p^d)=algebraMap K Ω w) :
    K⟮u⟯.toSubfield=(algebraMap K Ω).fieldRange.comap (iterateFrobenius Ω p d) ∧
    F⟮u⟯.toSubfield=(algebraMap F Ω).fieldRange.comap (iterateFrobenius Ω p d) ∧
    Module.finrank K K⟮u⟯=p^d ∧ Module.finrank F F⟮u⟯=p^d := by
  have hn : w ∉ HereditaryAtomicity.CharP.pthPowers K p := by
    rintro ⟨x,hx⟩
    change x^p=w at hx
    exact hprim ⟨(v x).log,by rw [← hx,map_pow,WithZero.log_pow,Int.nsmul_eq_mul]⟩
  have hnF := CommonDivisorCover.nonpower_after_separable_extension (L := F) p hn
  have huF := hu.trans (IsScalarTower.algebraMap_apply K F Ω w)
  exact ⟨curve_root_field_eq_adjoin k hp.out hk hn d hu,curve_root_field_eq_adjoin C hp.out hC hnF d huF,
    finrank_adjoin_coordinate_root hp.out hn d hu,finrank_adjoin_coordinate_root hp.out hnF d huF⟩

section Normalization
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [Algebra k[X] Ω] [IsScalarTower k k[X] Ω]
variable (F : IntermediateField k Ω) [Algebra k[X] F] [IsScalarTower k[X] F Ω]

/-- A seed-algebra model of the normalization on the embedded function field. -/
noncomputable def embeddedNormalOrder : Subalgebra k[X] Ω :=
  (integralClosure k[X] F).map (IsScalarTower.toAlgHom k[X] F Ω)

omit [IsScalarTower k k[X] Ω] in
theorem mem_embeddedNormalOrder {a : Ω} :
    a ∈ embeddedNormalOrder F ↔ a ∈ F ∧ IsIntegral k[X] a := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b.property,(show IsIntegral k[X] b from hb).map (IsScalarTower.toAlgHom k[X] F Ω)⟩
  · rintro ⟨ha,hi⟩
    exact ⟨⟨a,ha⟩,(isIntegral_algHom_iff (IsScalarTower.toAlgHom k[X] F Ω) Subtype.val_injective).mp hi,rfl⟩

theorem embeddedNormalOrder_restrict :
    (embeddedNormalOrder F).restrictScalars k=normalizedInField F := by
  ext a
  exact mem_embeddedNormalOrder F

omit [IsScalarTower k k[X] Ω] in
/-- Even if the seed map is inseparable, normalization is finite and
Dedekind. This uses finite Frobenius on the polynomial seed. -/
theorem embeddedNormalOrder_finite_dedekind (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F] [FiniteDimensional (RatFunc k) F] :
    Module.Finite k[X] (embeddedNormalOrder F) ∧ IsDedekindDomain (embeddedNormalOrder F) := by
  let C := integralClosure k[X] F
  let A := embeddedNormalOrder F
  let φ := IsScalarTower.toAlgHom k[X] F Ω
  let e : C ≃ₐ[k[X]] A := Subalgebra.equivMapOfInjective C φ φ.injective
  let : Module.Finite k[X] C := AffinePerfection.finite_integralClosure_of_finite_frobenius
    (K := RatFunc k) p (AffinePerfection.finite_over_frobenius_range k k[X] p)
  let : Module.Finite k[X] A := Module.Finite.of_surjective e.toLinearMap e.surjective
  let : IsFractionRing C F := IsIntegralClosure.isFractionRing_of_finite_extension k[X] (RatFunc k) F C
  let : IsIntegrallyClosed C := integralClosure.isIntegrallyClosedOfFiniteExtension (RatFunc k)
  exact ⟨inferInstance,{
    __ := IsNoetherianRing.of_finite k[X] A
    __ := Ring.DimensionLEOne.of_isIntegral k[X] A
    __ := IsIntegrallyClosed.of_equiv e.toRingEquiv }⟩

end Normalization
end
end HereditaryAtomicity.PrimeCounterexample

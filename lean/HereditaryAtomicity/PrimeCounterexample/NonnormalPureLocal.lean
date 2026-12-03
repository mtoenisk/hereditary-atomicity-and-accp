import HereditaryAtomicity.PrimeCounterexample.NonnormalPureTower
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.Integral

/-! # Smooth marked branches of weighted pure stages

An Eisenstein generator over the old geometric discrete valuation ring
generates the full affine normalization there. A unit weight and a lift
of the residue root recover that generator from the weighted coordinate.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial Algebra
open scoped Polynomial nonZeroDivisors

variable {V K E : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Field E] [Algebra V K] [IsFractionRing V K] [Algebra K E] [Algebra V E]
    [IsScalarTower V K E]

/-- Over the old DVR one denominator for the power-basis coordinates is
associated to a power of the uniformizer, so the Eisenstein order is
already the complete integral closure inside the root field. -/
theorem integralClosure_eq_adjoin_eisenstein (B : PowerBasis K E) {t : V} (ht : Prime t)
    (hi : IsIntegral V B.gen) (he : (minpoly V B.gen).IsEisensteinAt (Ideal.span {t})) :
    integralClosure V E = Algebra.adjoin V {B.gen} := by
  apply le_antisymm _ (adjoin_le_integralClosure hi)
  intro z hz
  obtain ⟨f,hf⟩ := B.exists_eq_aeval' z
  obtain ⟨a,ha,heq⟩ := IsLocalization.integerNormalization_spec V⁰ f
  let g := IsLocalization.integerNormalization V⁰ f
  have hclear : a • z ∈ Algebra.adjoin V {B.gen} := by
    have h := congrArg (aeval B.gen : K[X] →ₐ[K] E) heq
    rw [aeval_map_algebraMap,AlgHom.map_smul_of_tower,← hf] at h
    rw [← h]
    exact Polynomial.aeval_mem_adjoin_singleton (p := g) V B.gen
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero ha) ht.irreducible
  apply mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B := B) ht hi (n := n) hz _ he
  have h := (Algebra.adjoin V ({B.gen} : Set E)).smul_mem hclear (↑(u⁻¹) : V)
  rwa [hu,← mul_smul,← mul_assoc,u.inv_mul,one_mul] at h

/-- At a marked branch the residue lift is a constant and the weight is a
unit. The weighted generator then yields the same entire normalized DVR
as its translated Eisenstein parameter. -/
theorem weighted_root_order_eq_integralClosure (B : PowerBasis K E) {t : V} (ht : Prime t)
    (hi : IsIntegral V B.gen) (he : (minpoly V B.gen).IsEisensteinAt (Ideal.span {t}))
    (b : Vˣ) (r : V) (u : E) (hu : B.gen = u - algebraMap V E r) :
    Algebra.adjoin V {algebraMap V E (b : V)*u} = integralClosure V E := by
  rw [integralClosure_eq_adjoin_eisenstein B ht hi he]
  apply le_antisymm <;> apply Algebra.adjoin_le <;> apply Set.singleton_subset_iff.mpr
  · have hag : B.gen ∈ Algebra.adjoin V ({B.gen} : Set E) := Algebra.self_mem_adjoin_singleton V B.gen
    have hr := (Algebra.adjoin V ({B.gen} : Set E)).algebraMap_mem r
    have hmem := (Algebra.adjoin V ({B.gen} : Set E)).add_mem hag hr
    rw [show B.gen+algebraMap V E r=u by rw [hu,sub_add_cancel]] at hmem
    exact (Algebra.adjoin V ({B.gen} : Set E)).mul_mem ((Algebra.adjoin V _).algebraMap_mem _) hmem
  · let C := Algebra.adjoin V ({algebraMap V E (b : V)*u} : Set E)
    have hw : algebraMap V E (b : V)*u ∈ C := Algebra.self_mem_adjoin_singleton V _
    have h := C.mul_mem (C.algebraMap_mem (↑(b⁻¹) : V)) hw
    rw [← mul_assoc,← map_mul,b.inv_mul,map_one,one_mul] at h
    exact hu ▸ C.sub_mem h (C.algebraMap_mem r)

/-- A simple residue jet supplies the Eisenstein minimal polynomial
`X^Q-t` itself. This statement allows inseparable power bases. -/
theorem weighted_root_order_eq_integralClosure_of_uniformizer
    (B : PowerBasis K E) {t : V} (ht : Prime t) (Q : ℕ) (hQ : 0 < Q)
    (hdeg : B.dim = Q) (hr : B.gen^Q = algebraMap V E t)
    (b : Vˣ) (r : V) (u : E) (hu : B.gen = u-algebraMap V E r) :
    Algebra.adjoin V {algebraMap V E (b : V)*u} = integralClosure V E := by
  let P : V[X] := X^Q-C t
  let : Module.IsTorsionFree V E := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (by rw [IsScalarTower.algebraMap_eq V K E]; exact (algebraMap K E).injective.comp (IsFractionRing.injective V K))
  have hmon : P.Monic := monic_X_pow_sub_C _ hQ.ne'
  have hvan : P.aeval B.gen = 0 := by simp [P,hr]
  have hint : IsIntegral V B.gen := ⟨P,hmon,hvan⟩
  have hP : P = minpoly V B.gen := by
    apply minpoly.IsIntegrallyClosed.unique_of_degree_le_degree_minpoly hmon hvan
    have hnat : (minpoly V B.gen).natDegree = Q := calc
      _ = ((minpoly V B.gen).map (algebraMap V K)).natDegree :=
        ((minpoly.monic hint).natDegree_map (algebraMap V K)).symm
      _ = (minpoly K B.gen).natDegree := by rw [← minpoly.isIntegrallyClosed_eq_field_fractions' K hint]
      _ = _ := B.natDegree_minpoly.trans hdeg
    rw [degree_eq_natDegree hmon.ne_zero,degree_eq_natDegree (minpoly.ne_zero hint),hnat]
    simp [P]
  have hp : (Ideal.span ({t} : Set V)).IsPrime := (Ideal.span_singleton_prime ht.ne_zero).mpr ht
  apply weighted_root_order_eq_integralClosure B ht hint _ b r u hu
  rw [← hP]
  apply hmon.isEisensteinAt_of_mem_of_notMem hp.ne_top
  · intro j hj
    have hj' : j < Q := by simpa [P] using hj
    by_cases hz : j = 0
    · subst j
      simpa only [P,coeff_sub,coeff_X_pow,ite_eq_right hQ.ne,coeff_C_zero,zero_sub] using
        (Ideal.span ({t} : Set V)).neg_mem (Ideal.subset_span (Set.mem_singleton t))
    · simp [P,coeff_X_pow,hj'.ne,coeff_C,hz]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    simp only [P,coeff_sub,coeff_X_pow,ite_eq_right (Ne.symm hQ.ne'),coeff_C_zero,zero_sub,dvd_neg]
    rintro ⟨c,hc⟩
    have h : t*1=t*(t*c) := by simpa [pow_two,mul_assoc] using hc
    exact ht.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c,(mul_left_cancel₀ ht.ne_zero h).symm⟩)

open scoped IntermediateField

omit [Algebra V E] [IsScalarTower V K E] in

/-- The simple marked zero supplies the full pure degree in the actual
generated field. Its weighted coordinate alone generates the normalized
local order for every depth. -/
theorem weighted_pure_simple_zero_order (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : ℕ) (w : V) (hw : Prime w) (b : Vˣ) (u : E)
    (hu : u^(p^d) = algebraMap K E (algebraMap V K w)) :
    let F := K⟮u⟯
    letI : Algebra V F := ((algebraMap K F).comp (algebraMap V K)).toAlgebra
    Algebra.adjoin V {algebraMap V F (b : V)*IntermediateField.AdjoinSimple.gen K u} =
      integralClosure V F := by
  let F := K⟮u⟯
  let : Algebra V F := ((algebraMap K F).comp (algebraMap V K)).toAlgebra
  let : IsScalarTower V K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hnp : algebraMap V K w ∉ CharP.pthPowers K p := by
    rintro ⟨a,ha⟩
    have hi : IsIntegral V a := (ha ▸ isIntegral_algebraMap (x := w)).of_pow (Fact.out : p.Prime).pos
    obtain ⟨a',he⟩ := (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed V) hi
    have he' : a'^p=w := (IsFractionRing.injective V K) ((map_pow _ _ _).trans (he ▸ ha))
    exact not_prime_pow (Fact.out : p.Prime).ne_one (he' ▸ hw)
  have hi : IsIntegral K u := (hu ▸ isIntegral_algebraMap (x := algebraMap V K w)).of_pow
    (pow_pos (Fact.out : p.Prime).pos d)
  let B := IntermediateField.adjoin.powerBasis hi
  have hd : B.dim = p^d := B.finrank.symm.trans (finrank_adjoin_coordinate_root (Fact.out : p.Prime) hnp d hu)
  have hb : B.gen^(p^d) = algebraMap V F w := Subtype.ext hu
  exact weighted_root_order_eq_integralClosure_of_uniformizer B hw _ (pow_pos (Fact.out : p.Prime).pos d)
    hd hb b 0 (IntermediateField.AdjoinSimple.gen K u) (by simp [B,IntermediateField.adjoin.powerBasis_gen])

end HereditaryAtomicity.PrimeCounterexample

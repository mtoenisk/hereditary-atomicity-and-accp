import HereditaryAtomicity.PrimeCounterexample.NonnormalRootBoundary
import HereditaryAtomicity.PrimeCounterexample.NonnormalAffineBoundary
import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticDescent
import HereditaryAtomicity.PrimeCounterexample.CurveFirstStep

/-! # One corrected ordinary equation on the arithmetic and geometric fields -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial OrdinaryPresentation OrdinaryInfinity IsDedekindDomain CommonDivisorCover
open scoped Polynomial WithZero IntermediateField

/-- The corrected one-side inequalities survive enlargement of constants
whenever the two old discrete valuations agree exactly. -/
theorem ordinary_side_on_geometric_field {K F : Type*} [Field K] [Field F] (j : K →+* F)
    (v : Valuation F ℤᵐ⁰) {e w : K} {G : K[X]} {m n : ℕ}
    (h : CoefficientSide (v.comap j) e w G m n) :
    CoefficientSide v (j e) (j w) (G.map j) m n := by
  have hg : G.map j-C (j w)=(G-C w).map j := by simp
  intro b hb
  rw [hg,support_map_of_injective _ j.injective] at hb
  rw [hg,coeff_map,← map_pow j e m]
  exact h b hb

/-- The corrected ordinary coordinates can be chosen once in the
fixed closure. Both field degrees are the prescribed prime and the
geometric normalized boundary restricts to the arithmetic one; the
arithmetic ratio has the nondivisible pole giving full value group. -/
theorem exists_paired_ordinary_root {K F Ω V R : Type*} [Field K] [Field F] [Field Ω] [IsAlgClosed Ω]
    [Algebra K F] [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω]
    [CommRing V] [IsDedekindDomain V] [Algebra V F] [IsFractionRing V F]
    [CommRing R] [Algebra R F] [Algebra R Ω] [IsScalarTower R F Ω]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [CharP F p]
    (P : HeightOneSpectrum V) (e : K) (G : K[X]) {m n : ℕ} (hm : 0<m)
    (hG : G.natDegree<n) (hL : (m+n).Prime) (hne : p≠m+n)
    (hpole : 0<(P.valuation F (algebraMap K F e)).log)
    (hcut : m*(P.valuation F (algebraMap K F e)).log.natAbs<m+n)
    (hs : CoefficientSide ((P.valuation F).comap (algebraMap K F)) e 0 G m n)
    (hpos : ∀ a : F, IsIntegral R a → 0≤(P.valuation F a).log) :
    ∃ x y : Ω,x*y=algebraMap K Ω e ∧ x^m+y^n+aeval y G=0 ∧
      Module.finrank K K⟮y⟯=m+n ∧ Algebra.IsSeparable K K⟮y⟯ ∧
      Module.finrank F F⟮y⟯=m+n ∧ Algebra.IsSeparable F F⟮y⟯ ∧
      ∃ (μ : Valuation F⟮y⟯ ℤᵐ⁰) (ν : Valuation K⟮y⟯ ℤᵐ⁰),
        Function.Surjective μ ∧ (∀ b : F,μ (algebraMap F F⟮y⟯ b)=(P.valuation F b)^(m+n)) ∧
        (∀ b : F⟮y⟯, IsIntegral R (b:Ω) → 0≤(μ b).log) ∧
        (∀ (a : K⟮y⟯) (b : F⟮y⟯), (a:Ω)=(b:Ω) → ν a=μ b) ∧
        (∀ a : K,ν (algebraMap K K⟮y⟯ a)=(P.valuation F (algebraMap K F a))^(m+n)) ∧
        (ν (IntermediateField.AdjoinSimple.gen K y)).log=m*(P.valuation F (algebraMap K F e)).log ∧
        (Function.Surjective ((P.valuation F).comap (algebraMap K F)) → Function.Surjective ν) := by
  let j := algebraMap K F
  let g := G.map j
  let a := j e
  let v := P.valuation F
  let f := ratioEliminant a 0 g m n
  let E := AdjoinRoot f
  let y := AdjoinRoot.root f
  have hgf : g.natDegree<n := natDegree_map_le.trans_lt hG
  have he : a≠0 := fun h => hpole.ne' (by change (v a).log=0; rw [h,map_zero,WithZero.log_zero])
  have hcop := coprime_constant_pole_of_prime v hL hm (Int.natAbs_pos.mpr hpole.ne') hcut
  have hside : CoefficientSide v a 0 g m n := by
    simpa only [map_zero] using (ordinary_side_on_geometric_field j v hs)
  have hf : Irreducible f := irreducible_ratioEliminant v hm hgf he hcop hside
  let : Fact (Irreducible f) := ⟨hf⟩
  obtain ⟨hsep,hd,q,hfull,hresdeg,huniq⟩ := generic_field_at_infinity hp.out P hm hgf he
    (Int.natAbs_pos.mpr hpole.ne') hL hne hcut hside
  let : Algebra.IsSeparable F E := hsep
  let : FiniteDimensional F E := Module.finite_of_finrank_pos (hd ▸ hL.pos)
  let μ₀ := rootBoundaryVal (K := F) P q
  have nonneg (b : E) (hb : IsIntegral R b) : 0≤(μ₀ b).log := by
    by_cases h₀ : b=0
    · simp [h₀]
    let W := integralClosure V E
    let : IsDedekindDomain W := integralClosure.isDedekindDomain V F E
    let : IsFractionRing W E := IsIntegralClosure.isFractionRing_of_finite_extension V F E W
    let : Module.Finite V W := IsIntegralClosure.finite V F E W
    let : Module.IsTorsionFree V E := Module.IsTorsionFree.trans_faithfulSMul V F E
    let : Module.IsTorsionFree V W := IsIntegralClosure.isTorsionFree V E
    exact integral_poles_nonnegative_of_unique_boundary P q huniq hresdeg (fun a _ => hpos a) b h₀ hb
  have hμ (b : F) : μ₀ (algebraMap F E b)=(v b)^(m+n) := by
    rw [show μ₀=rootBoundaryVal (K := F) P q from rfl,rootBoundaryVal_restricts,hfull]
  obtain ⟨x,hxy,hrel,_,_⟩ := exists_comparison_endpoint a 0 g m n he hm hgf
  let i := IsAlgClosed.lift (R := F) (S := E) (M := Ω)
  let ik := i.restrictScalars K
  have hfm : (ratioEliminant e 0 G m n).map j=f := by
    rw [CurveFirstStep.map_ratioEliminant,map_zero]
  let f₀ := ratioEliminant e 0 G m n
  have hf₀ := isMonicOfDegree_ratioEliminant e 0 G (m := m) hG
  have her : Irreducible f₀ := hf₀.monic.irreducible_of_irreducible_map j _ (hfm ▸ hf)
  have hyd : aeval y f₀=0 := by
    rw [← aeval_map_algebraMap F y f₀,hfm,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  have hym : aeval (ik y) f₀=0 := (aeval_algHom_apply ik y f₀).trans ((congrArg ik hyd).trans ik.map_zero)
  have hyi : IsIntegral K (ik y) := ⟨f₀,hf₀.monic,hym⟩
  have hmin := minpoly.eq_of_irreducible_of_monic her hym hf₀.monic
  have hsepK : IsSeparable K (ik y) := by
    change (minpoly K (ik y)).Separable
    rw [←hmin]
    apply separable_of_not_dvd_natDegree her
    rw [hf₀.natDegree_eq]
    exact fun h => ((Nat.dvd_prime hL).mp h).elim hp.out.ne_one hne
  obtain ⟨ε,hε⟩ := embedded_root_field_equiv f i
  let μ := μ₀.comap ε.toRingHom
  let sub : K⟮i y⟯ ≤ (F⟮i y⟯).restrictScalars K := IntermediateField.adjoin_simple_le_iff.mpr
    (IntermediateField.mem_adjoin_simple_self F _)
  let inc : K⟮i y⟯ →+* F⟮i y⟯ := Subfield.inclusion (show K⟮i y⟯.toSubfield ≤ F⟮i y⟯.toSubfield from sub)
  let ν := μ.comap inc
  have hν (b : K) : ν (algebraMap K K⟮i y⟯ b)=(v (j b))^(m+n) := by
    change μ₀ (ε (inc (algebraMap K K⟮i y⟯ b)))=_
    rw [show inc (algebraMap K K⟮i y⟯ b)=algebraMap F F⟮i y⟯ (j b) from Subtype.ext (IsScalarTower.algebraMap_apply K F Ω b),ε.commutes,hμ]
  have nativeY : (μ₀ y).log=m*(v a).log := by
    have h := (coordinate_values v μ₀ hL.pos hμ hm hgf he hcop hside hxy hrel).1
    rw [hμ] at h
    have hl := congrArg WithZero.log h
    simp only [WithZero.log_pow,Int.nsmul_eq_mul] at hl
    nlinarith [show (0:ℤ)<(m+n:ℕ) by exact_mod_cast hL.pos]
  have νY : (ν (IntermediateField.AdjoinSimple.gen K (i y))).log=m*(v a).log := by
    change (μ₀ (ε (inc (IntermediateField.AdjoinSimple.gen K (i y))))).log=_
    have H : ε (inc (IntermediateField.AdjoinSimple.gen K (i y)))=y := i.injective (hε _)
    rw [H]
    exact nativeY
  refine ⟨i x,i y,?_,?_,?_,(IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K Ω).mpr hsepK,
    ε.toLinearEquiv.finrank_eq.trans hd,(IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F Ω).mpr
      ((isSeparable_map_iff i i.injective).mpr (Algebra.IsSeparable.isSeparable F y)),
    μ,ν,(rootBoundaryVal_surjective (K := F) P q).comp ε.surjective,?_,?_,?_,hν,νY,?_⟩
  · exact (map_mul i x y).symm.trans ((congrArg i hxy).trans (ik.commutes e))
  · have h := congrArg i hrel
    simpa only [map_add,map_pow,← aeval_map_algebraMap F (i y) G,← aeval_algHom_apply,
      map_zero] using h
  · change Module.finrank K K⟮ik y⟯=m+n
    rw [IntermediateField.adjoin.finrank hyi,←hmin,hf₀.natDegree_eq]
  · intro b
    exact (congrArg μ₀ (ε.commutes b)).trans (hμ b)
  · intro b hb
    exact nonneg (ε b) ((isIntegral_algHom_iff (i.restrictScalars R) i.injective).mp
      ((hε b).symm ▸ hb))
  · intro b c heq
    exact congrArg μ (Subtype.ext heq)
  · intro hv
    have hY : IntermediateField.AdjoinSimple.gen K (i y)≠0 := by
      intro z
      rw [z,map_zero,WithZero.log_zero] at νY
      exact (mul_ne_zero (by exact_mod_cast hm.ne') hpole.ne') νY.symm
    apply surjective_restricted_boundary ((P.valuation F).comap j) ν hv (m+n) hν _ hY
    rw [νY,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast]
    exact hL.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hm (Int.natAbs_pos.mpr hpole.ne')) hcut)

end HereditaryAtomicity.PrimeCounterexample

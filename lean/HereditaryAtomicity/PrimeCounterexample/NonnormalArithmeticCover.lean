import HereditaryAtomicity.PrimeCounterexample.NonnormalCoverPoleWitness
import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticDescent
import HereditaryAtomicity.PrimeCounterexample.CurveFirstStep

/-! # Realizing the prescribed prime common-divisor cover in the arithmetic closure -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation IsDedekindDomain OrdinaryInfinity
open scoped Polynomial IntermediateField WithZero

/-- A firing request on the normalized geometric curve produces actual
arithmetic coordinates in a fixed closure, a prime extension of the
prescribed arithmetic old field, and its discrete boundary. Every integral
arithmetic function below the pole cutoff belongs to the arithmetic old
field. Its integrality is tested against the original seed ring R. -/
theorem exists_arithmetic_cover_with_small_pole_gap {k A F V K Ω R : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDedekindDomain A] [CommRing V] [IsDedekindDomain V]
    [Field F] [Algebra A F] [IsFractionRing A F] [Algebra V F] [IsFractionRing V F]
    [Algebra k A] [Algebra k F] [IsScalarTower k A F] [Algebra.EssFiniteType k F]
    [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K F] [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω]
    [CommRing R] [Algebra R A] [Algebra R F] [Algebra R Ω] [IsScalarTower R A F] [IsScalarTower R F Ω]
    {p : ℕ} [hp : Fact p.Prime] [CharP k p] [CharP F p]
    (hdim : Algebra.trdeg k F=1) {g : F} (hg : g ∉ HereditaryAtomicity.CharP.pthPowers F p)
    {s d : ℕ} (hs : 0<s) (hd : 0<d) (T H z : A) (hT : T≠0) (hz : z≠0)
    (t h : K) (hT' : algebraMap K F t=algebraMap A F T) (hH' : algebraMap K F h=algebraMap A F H)
    (hbad : ∀ Q : HeightOneSpectrum A, T ∈ Q.asIdeal → z ∈ Q.asIdeal ∧ H-1 ∈ Q.asIdeal)
    (htrans : algebraMap A F H=1+g^(p^s)-g)
    (v : HeightOneSpectrum V) (hpole : 0 < (v.valuation F (algebraMap A F T)).log)
    (hold : ∀ a : A, a≠0 → 0 ≤ (v.valuation F (algebraMap A F a)).log)
    (c : ℚ) (hc : 0<c) (hfire : 6<c*(v.valuation F (algebraMap A F T)).log) (cut : ℕ) :
    ∃ m n N : ℕ, (m+n).Prime ∧ cut<m+n ∧ p<m+n ∧ n=p^d*N ∧ ¬p ∣ m ∧ ¬p ∣ N ∧
      ∃ u w : Ω, u*w=algebraMap K Ω t ∧ u^m+w^n=algebraMap K Ω h ∧
        Module.finrank K K⟮u⟯=m+n ∧ Algebra.IsSeparable K K⟮u⟯ ∧
        Module.finrank F F⟮u⟯=m+n ∧ Algebra.IsSeparable F F⟮u⟯ ∧
        ∃ (μ : Valuation F⟮u⟯ ℤᵐ⁰) (ν : Valuation K⟮u⟯ ℤᵐ⁰),
          Function.Surjective μ ∧ (∀ a : F,μ (algebraMap F F⟮u⟯ a)=(v.valuation F a)^(m+n)) ∧
          (∀ a : F⟮u⟯, IsIntegral R (a:Ω) → 0≤(μ a).log) ∧
          (∀ (a : K⟮u⟯) (b : F⟮u⟯), (a:Ω)=(b:Ω) → ν a=μ b) ∧
          (Function.Surjective ((v.valuation F).comap (algebraMap K F)) → Function.Surjective ν) ∧
          (∀ a : K,ν (algebraMap K K⟮u⟯ a)=(v.valuation F (algebraMap K F a))^(m+n)) ∧
          (ν (IntermediateField.AdjoinSimple.gen K u)).log=(n:ℤ)*(v.valuation F (algebraMap A F T)).log ∧
          ∀ a : K⟮u⟯, IsIntegral R (a:Ω) → c*(ν a).log≤((m+n:ℕ):ℚ) → (a:Ω) ∈ (algebraMap K Ω).range := by
  obtain ⟨m,n,N,hL,hcut,hpL,hn,hpm,hpN,hP,hsep,hfd,hdeg,y,hxy,hadd,_,q,hfull,_,_,_,hx,_,hgap⟩ :=
    exists_prime_cover_with_small_pole_gap hdim hg hs hd T H z hT hz hbad htrans v hpole hold c hc hfire
      (cut+(v.valuation F (algebraMap A F T)).log.natAbs+1)
  let P := ratioEliminant (algebraMap A F T) (algebraMap A F H) 0 n m
  let P₀ := ratioEliminant t h 0 n m
  let E := AdjoinRoot P
  let x := AdjoinRoot.root P
  let : Fact (Irreducible P) := ⟨hP⟩
  let : Algebra.IsSeparable F E := hsep
  let : FiniteDimensional F E := hfd
  have hmap : P₀.map (algebraMap K F)=P := by
    rw [show P₀=ratioEliminant t h 0 n m from rfl,CurveFirstStep.map_ratioEliminant,Polynomial.map_zero,hT',hH']
  have hm : 0<m := Nat.pos_of_ne_zero (fun h => hpm (h ▸ dvd_zero p))
  have hmon := isMonicOfDegree_ratioEliminant t h 0 (m := n) (by simpa using hm)
  have haz : aeval x P₀=0 := by
    rw [← aeval_map_algebraMap F x P₀,hmap,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  let μ := rootBoundaryVal (K := F) v q
  obtain ⟨j,u,w,hju,hjw,huw,hsum,hr,φ,ν,hφ,hν,hsmall⟩ :=
    exists_realized_cover_boundary (F := F) (Ω := Ω) (A := A) t h m n P₀ hmon.monic (hmap ▸ hP)
      x y haz (by rw [IsScalarTower.algebraMap_apply K F E,hT']; exact hxy)
      (by rw [IsScalarTower.algebraMap_apply K F E,hH']; exact hadd) μ
      (fun a => c*a.log≤((m+n:ℕ):ℚ)) (fun a ha hsma => by
        obtain ⟨b,hb⟩ := hgap a ha hsma
        exact ⟨algebraMap A F b,(IsScalarTower.algebraMap_apply A F E b).symm.trans hb⟩)
  subst u
  have hμ (a : F) : μ (algebraMap F E a)=(v.valuation F a)^(m+n) := by
    rw [show μ=rootBoundaryVal (K := F) v q from rfl,rootBoundaryVal_restricts,hfull]
  obtain ⟨eg,heg⟩ := embedded_root_field_equiv P j
  let μg := μ.comap eg.toRingHom
  have hP₀ : aeval (j x) P₀=0 :=
    (aeval_algHom_apply (j.restrictScalars K) x P₀).trans ((congrArg j haz).trans j.map_zero)
  have hiK := hmon.monic.irreducible_of_irreducible_map (algebraMap K F) P₀ (hmap ▸ hP)
  let : CharP K p := (algebraMap K F).charP (algebraMap K F).injective p
  have hsepK : IsSeparable K (j x) := by
    change (minpoly K (j x)).Separable
    rw [← minpoly.eq_of_irreducible_of_monic hiK hP₀ hmon.monic]
    apply separable_of_not_dvd_natDegree hiK
    rw [hmon.natDegree_eq,Nat.add_comm n m]
    exact fun h => ((Nat.dvd_prime hL).mp h).elim hp.out.ne_one (fun e => hpL.ne e)
  have hsν (a : K) : ν (algebraMap K K⟮j x⟯ a)=(v.valuation F (algebraMap K F a))^(m+n) := by
    rw [hν,φ.commutes]
    change μ (algebraMap K E a)=_
    rw [IsScalarTower.algebraMap_apply K F E,hμ]
  have hgν : (ν (IntermediateField.AdjoinSimple.gen K (j x))).log =
      (n:ℤ)*(v.valuation F (algebraMap A F T)).log := by
    rw [hν]
    have h := j.injective (hφ (IntermediateField.AdjoinSimple.gen K (j x)))
    rw [h]
    exact hx
  refine ⟨m,n,N,hL,by omega,hpL,hn,hpm,hpN,j x,w,huw,hsum,
    hr.trans (hmon.natDegree_eq.trans (Nat.add_comm n m)),
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K Ω).mpr hsepK,
    eg.toLinearEquiv.finrank_eq.trans hdeg,
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F Ω).mpr
      ((isSeparable_map_iff j j.injective).mpr (Algebra.IsSeparable.isSeparable F x)),
    μg,ν,?_,?_,?_,?_,?_,hsν,hgν,?_⟩
  · exact (rootBoundaryVal_surjective (K := F) v q).comp eg.surjective
  · intro a
    exact (congrArg μ (eg.commutes a)).trans (hμ a)
  · intro a ha
    by_contra! hn'
    have hsmall' : c*(μ (eg a)).log≤((m+n:ℕ):ℚ) :=
      (mul_nonpos_of_nonneg_of_nonpos hc.le (by exact_mod_cast hn'.le)).trans (by positivity)
    have haR : IsIntegral R (eg a) := (isIntegral_algHom_iff (j.restrictScalars R) j.injective).mp
      ((heg a).symm ▸ ha)
    obtain ⟨b,hb⟩ := hgap (eg a) haR.tower_top hsmall'
    have hb₀ : b≠0 := fun h => hn'.ne (by change (μ (eg a)).log=0; rw [← hb,h,map_zero,map_zero,WithZero.log_zero])
    have hnon := hold b hb₀
    change (μ (eg a)).log<0 at hn'
    rw [← hb,IsScalarTower.algebraMap_apply A F E,hμ,WithZero.log_pow,nsmul_eq_mul] at hn'
    exact hn'.not_ge (mul_nonneg (Int.natCast_nonneg _) hnon)
  · intro a b hab
    exact (hν a).trans (congrArg μ (j.injective ((hφ a).trans (hab.trans (heg b).symm))))
  · intro hv
    have hn₀ : n≠0 := by
      intro h
      have hN : N≠0 := fun e => hpN (e ▸ dvd_zero p)
      exact (Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hN) (hn.symm.trans h)
    have hroot₀ : IntermediateField.AdjoinSimple.gen K (j x)≠0 := by
      intro h
      rw [h,map_zero,WithZero.log_zero] at hgν
      exact (Int.mul_ne_zero (by exact_mod_cast hn₀) hpole.ne') hgν.symm
    apply surjective_restricted_boundary ((v.valuation F).comap (algebraMap K F)) ν hv
      (m+n) hsν _ hroot₀
    rw [hgν]
    apply IsCoprime.mul_right
    · exact (hL.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn₀)
        (by omega))).isCoprime
    · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
      exact hL.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
        (Int.natAbs_pos.mpr hpole.ne') (by omega))
  · intro a ha hνa
    apply hsmall a _ hνa
    have hR : IsIntegral R (φ a : E) := (isIntegral_algHom_iff (j.restrictScalars R) j.injective).mp
      ((hφ a).symm ▸ ha)
    exact hR.tower_top

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

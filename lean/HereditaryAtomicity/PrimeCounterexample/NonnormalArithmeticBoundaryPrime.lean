import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundary
import HereditaryAtomicity.PrimeCounterexample.InterleavedBoundaryNorm
import Mathlib.RingTheory.Valuation.AlgebraInstances

/-! # Total ramification at the arithmetic boundary -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain CharTwoCounterexample SmallDivisorDescent
open scoped WithZero

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {V W : Type*} [CommRing V] [IsDedekindDomain V] [CommRing W] [IsDedekindDomain W]
  [Algebra V W] [Module.Finite V W] [FaithfulSMul V W] [Algebra V K] [IsFractionRing V K]
  [Algebra V L] [Algebra W L] [IsScalarTower V K L] [IsScalarTower V W L] [IsFractionRing W L]

/-- If the normalized valuation on the larger field scales the old prime
by the entire relative degree, it equals the adic valuation of the unique
prime over that old prime, and the residue extension has degree one. -/
theorem arithmetic_boundary_prime (P : HeightOneSpectrum V) (w : Valuation L ℤᵐ⁰)
    (hw : Function.Surjective w)
    (scale : ∀ a : K, w (algebraMap K L a) = P.valuation K a ^ Module.finrank K L) :
    ∃ q : P.asIdeal.primesOver W, (above P q).valuation L = w ∧
      q.1.ramificationIdx V = Module.finrank K L ∧ q.1.inertiaDeg V=1 ∧
      ∀ t : P.asIdeal.primesOver W, t=q := by
  classical
  have dim : 0 < Module.finrank K L := Module.finrank_pos
  have s (a : V) : w (algebraMap V L a) = P.valuation K (algebraMap V K a) ^ Module.finrank K L := by
    rw [IsScalarTower.algebraMap_apply V K L,scale]
  let j := (algebraMap V L).codRestrict w.valuationSubring.toSubring (fun a => (s a).trans_le
    (pow_le_one₀ zero_le (P.valuation_le_one a)))
  let := j.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := V) (S := w.valuationSubring) (A := L) fun _ => rfl
  have bounded (b : W) : w (algebraMap W L b) ≤ 1 := by
    have hi : IsIntegral V (algebraMap W L b) :=
      (Algebra.IsIntegral.isIntegral (R := V) b).map (IsScalarTower.toAlgHom V W L)
    obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff L).mp
      (inferInstance : IsIntegrallyClosed w.valuationSubring) hi.tower_top
    exact ha ▸ a.property
  obtain ⟨a,ha,ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
  have mem (a : V) : w (algebraMap W L (algebraMap V W a)) < 1 ↔ a ∈ P.asIdeal := by
    rw [← IsScalarTower.algebraMap_apply V W L,s]
    exact (pow_lt_one_iff_of_nonneg zero_le dim.ne').trans (P.valuation_lt_one_iff_mem (K := K) a)
  obtain ⟨Q,hQ⟩ := exists_adic_prime_of_bounded w hw bounded
    ⟨algebraMap V W a,(map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective V W)).mpr ha0,(mem a).mpr ha⟩
  have lies : Q.asIdeal.LiesOver P.asIdeal := ⟨by
    ext b
    change b ∈ P.asIdeal ↔ algebraMap V W b ∈ Q.asIdeal
    rw [← Q.valuation_lt_one_iff_mem (K := L),hQ,mem]⟩
  let q : P.asIdeal.primesOver W := ⟨Q.asIdeal,Q.isPrime,lies⟩
  have eq : (above P q).valuation L = w := hQ
  have index : q.1.ramificationIdx V = Module.finrank K L := by
    obtain ⟨t,ht⟩ := P.valuation_surjective K (WithZero.exp (1:ℤ))
    have he := OrdinaryBasisSize.valuation_restricts_of_ramificationIdx (K := K) (L := L)
      P Q (rfl : Q.asIdeal.ramificationIdx V = q.1.ramificationIdx V) t
    rw [hQ,scale,ht] at he
    have hlog := congrArg WithZero.log he
    simpa [WithZero.log_pow] using hlog.symm
  let := Fintype.ofFinite (P.asIdeal.primesOver W)
  have rank := IsFractionRing.finrank_eq V K W L
  obtain ⟨_,hf,_,hu⟩ := OrdinaryCover.totally_ramified_of_index_dvd_and_rank_le
    P.asIdeal q (dvd_of_eq index.symm) rank.symm.le
  exact ⟨q,eq,index,hf,hu⟩

/-- The actual valuation ring of the old valuation and its actual integral
closure realize both prescribed normalized valuations. -/
theorem arithmetic_boundary_of_scaled_separable [Algebra.IsSeparable K L]
    (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰) (hv : Function.Surjective v) (hw : Function.Surjective w)
    (scale : ∀ a : K, w (algebraMap K L a)=(v a)^Module.finrank K L) :
    ∃ d : IsDiscreteValuationRing v.valuationSubring, letI := d
      ∃ P : HeightOneSpectrum v.valuationSubring, P.valuation K = v ∧
        ∃ q : P.asIdeal.primesOver (integralClosure v.valuationSubring L),
          rootBoundaryVal (K := K) P q = w ∧
          q.1.ramificationIdx v.valuationSubring = Module.finrank K L ∧
          q.1.inertiaDeg v.valuationSubring = 1 ∧ ∀ t : P.asIdeal.primesOver _, t=q := by
  let A := v.valuationSubring
  obtain ⟨dv,P,hP⟩ := discrete_boundary_as_height_one_prime v hv
  let : IsDiscreteValuationRing A := dv
  let B := ↥(integralClosure A L)
  let : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
  let : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  let : Module.Finite A B := IsIntegralClosure.finite A K L B
  let : Module.IsTorsionFree A L := Module.IsTorsionFree.trans_faithfulSMul A K L
  let : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A L
  obtain ⟨q,hq,he,hf,hu⟩ := arithmetic_boundary_prime (W := B) P w hw (hP.symm ▸ scale)
  exact ⟨dv,P,hP,q,hq,he,hf,hu⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

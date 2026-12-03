import Mathlib.RingTheory.DedekindDomain.Factorization
import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverModel
import HereditaryAtomicity.CharP.FrobeniusBasis
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.Finite.Basic

/-! # A single separating parameter with prescribed values on the seed fibre -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain
open HereditaryAtomicity.CharP

/-- A common positive Frobenius period of a finite family of finite
fields is the product of their degrees over the prime field. -/
theorem exists_joint_field_frobenius_period (p : ℕ) [Fact p.Prime] {ι : Type*} [Finite ι]
    (k : ι → Type*) [∀ i, Field (k i)] [∀ i, Finite (k i)] [∀ i, CharP (k i) p] :
    ∃ s : ℕ, 0<s ∧ ∀ i (a : k i), a^(p^s)=a := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  let (i : ι) : Fintype (k i) := Fintype.ofFinite _
  let (i : ι) : Algebra (ZMod p) (k i) := ZMod.algebra _ _
  let d (i : ι) := Module.finrank (ZMod p) (k i)
  refine ⟨∏ i, d i,Finset.prod_pos (fun i _ => Module.finrank_pos),?_⟩
  intro i a
  obtain ⟨n,hn⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  have hc : Fintype.card (k i)=p^d i := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := k i),ZMod.card]
  rw [hn,pow_mul,← hc]
  exact FiniteField.pow_card_pow n a

/-- For the actual zero locus of a nonzero function on the normalized
affine curve, choose a single Artin–Schreier correction fixing every
residue point. The resulting parameter remains primitive in the preceding
field and its Frobenius powers give the raw eliminant coefficients. -/
theorem exists_separating_parameter_at_zeros {A K : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] (p : ℕ) [Fact p.Prime] [CharP A p] [CharP K p]
    [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A] (T g : A) (hT : T ≠ 0)
    (hg : algebraMap A K g ∉ pthPowers K p) :
    ∃ s : ℕ, 0<s ∧ let H := 1+g^(p^s)-g
      (∀ P : HeightOneSpectrum A, T ∈ P.asIdeal → H-1 ∈ P.asIdeal) ∧
      algebraMap A K H ∉ pthPowers K p ∧
      ∀ d : ℕ, H^(p^d) = 1+(g^(p^d))^(p^s)-g^(p^d) := by
  classical
  let Z := {P : HeightOneSpectrum A // T ∈ P.asIdeal}
  have hz : {P : HeightOneSpectrum A | T ∈ P.asIdeal}.Finite := by
    have hi : Ideal.span ({T} : Set A) ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hT
    simpa only [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] using Ideal.finite_factors hi
  let : Finite Z := hz
  let k (P : Z) := A ⧸ P.val.asIdeal
  let (P : Z) : Field (k P) := Ideal.Quotient.field _
  let (P : Z) : CharP (k P) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    simpa only [map_natCast,map_zero] using congrArg (Ideal.Quotient.mk P.val.asIdeal) (CharP.cast_eq_zero A p))
  let (P : Z) : Finite (k P) := by
    let : Module.Finite (ZMod p) (k P) := finite_of_finite_type_of_isJacobsonRing _ _
    exact Module.finite_of_finite (ZMod p)
  obtain ⟨s,hs,hfix⟩ := exists_joint_field_frobenius_period p k
  refine ⟨s,hs,?_,?_,?_⟩
  · intro P hP
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := hfix ⟨P,hP⟩ (Ideal.Quotient.mk P.asIdeal g)
    change (Ideal.Quotient.mk P.asIdeal g)^(p^s) = _ at h
    simp only [map_sub,map_add,map_pow,map_one,h,add_sub_cancel_right,sub_self]
  · intro h
    let F := pthPowers K p
    have hpow : (algebraMap A K g)^(p^s) ∈ F := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      rw [pow_succ,pow_mul]
      exact ⟨_,rfl⟩
    have h' := F.sub_mem (F.add_mem F.one_mem hpow) h
    apply hg
    simpa only [map_sub,map_add,map_one,map_pow,sub_sub_cancel] using h'
  · intro d
    change iterateFrobenius A p d (1+g^(p^s)-g) = _
    simp only [map_sub,map_add,map_one,map_pow,iterateFrobenius_def]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

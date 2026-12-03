import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibres
import HereditaryAtomicity.CharTwoCounterexample.AffineDivisorDegree
import Mathlib.RingTheory.TensorProduct.Quotient

/-! # Ramification and multiplicities at a separable ordinary fibre -/

namespace HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreRamification

open IsDedekindDomain Polynomial OrdinaryPresentation
open CharTwoCounterexample.SmallDivisorDescent CharTwoCounterexample.AffineDivisorDegree
open scoped TensorProduct Polynomial

/-- The ordinary specialization is reduced on both kinds of protected fibre. -/
theorem reduced_specialization {A k : Type*} [CommRing A] [Field k] [Algebra A k]
    (e w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hF : F.natDegree < n)
    (hzero : algebraMap A k e = 0 →
      algebraMap A k w - (F.map (algebraMap A k)).coeff 0 ≠ 0 ∧ (m : k) ≠ 0 ∧
      (endpointZeroPolynomial (algebraMap A k w) (F.map (algebraMap A k)) n).Separable)
    (hnonzero : algebraMap A k e ≠ 0 →
      (ratioEliminant (algebraMap A k e) (algebraMap A k w) (F.map (algebraMap A k)) m n).Separable) :
    IsReduced (k ⊗[A] Ring e w F m n) := by
  let u := baseChangeEquiv k e w F m n
  have hdeg : (F.map (algebraMap A k)).natDegree < n := natDegree_map_le.trans_lt hF
  by_cases he : algebraMap A k e = 0
  · obtain ⟨hc, hm', hsep⟩ := hzero he
    rw [he] at u
    let := endpointFibre_isReduced (algebraMap A k w) (F.map (algebraMap A k)) hdeg hc hm' hsep
    exact isReduced_of_injective u u.injective
  · let φ := nonzeroEndpointFibreEquiv (algebraMap A k e) (algebraMap A k w)
      (F.map (algebraMap A k)) he hm hdeg
    let : IsReduced (AdjoinRoot (ratioEliminant (algebraMap A k e) (algebraMap A k w)
        (F.map (algebraMap A k)) m n)) := (Ideal.isRadical_iff_quotient_reduced _).mp
      (isRadical_iff_span_singleton.mp (hnonzero he).squarefree.isRadical)
    exact isReduced_of_injective (u.trans φ) (u.trans φ).injective

/-- A reduced fibre over a quotient field makes the extended prime radical.
The statement can be applied to ordinary specializations and balanced stages. -/
theorem radical_map_of_reduced_fibre {A B k : Type*} [CommRing A] [CommRing B] [Field k]
    [Algebra A B] [Algebra A k] (hs : Function.Surjective (algebraMap A k))
    (hred : IsReduced (k ⊗[A] B)) :
    ((RingHom.ker (algebraMap A k)).map (algebraMap A B)).IsRadical := by
  let K := RingHom.ker (algebraMap A k)
  let u : (A ⧸ K) ≃ₐ[A] k := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A k) hs
  let ψ := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B K
  let φ : (A ⧸ K) ⊗[A] B ≃ₐ[A] k ⊗[A] B := Algebra.TensorProduct.congr u (AlgEquiv.refl : B ≃ₐ[A] B)
  apply (Ideal.isRadical_iff_quotient_reduced _).mpr
  exact isReduced_of_injective (ψ.toRingEquiv.trans φ.toRingEquiv)
    (ψ.toRingEquiv.trans φ.toRingEquiv).injective

/-- A reduced fibre in a finite Dedekind extension has ramification index
one at every lift, independently of the residue degree. -/
theorem ramification_one_of_radical_map {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B]
    (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B)
    (hrad : (P.asIdeal.map (algebraMap A B)).IsRadical) : Q.val.ramificationIdx A = 1 := by
  let I := P.asIdeal.map (algebraMap A B)
  have hI : I ≠ 0 := Ideal.map_ne_bot_of_ne_bot P.ne_bot
  have har : IsRadical I := by
    intro n J h
    rw [Ideal.dvd_iff_le] at h ⊢
    exact fun z hz => hrad ⟨n, h (Ideal.pow_mem_pow hz _)⟩
  have hsq : Squarefree I := har.squarefree hI
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx P.asIdeal Q.val P.ne_bot]
  by_contra h
  have hle : I ≤ Q.val := Ideal.map_le_of_le_comap (Q.val.over_def P.asIdeal).le
  have hpow := (Ideal.ramificationIdx'_ne_one_iff hle).mp h
  exact (Ideal.IsPrime.ne_top (inferInstance : Q.val.IsPrime)) (Ideal.isUnit_iff.mp
    (hsq Q.val (Ideal.dvd_iff_le.mpr (by simpa only [← sq] using hpow))))

/-- Every divisor multiplicity of an old element is unchanged at a lift
over a reduced fibre. -/
theorem ord_eq_of_radical_map {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]
    (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B)
    (hrad : (P.asIdeal.map (algebraMap A B)).IsRadical) (a : A) :
    ord (above P Q) (algebraMap A B a) = ord P a := by
  rw [ord_algebraMap P (above P Q), show (above P Q).asIdeal.ramificationIdx A = 1 from
    ramification_one_of_radical_map P Q hrad, Nat.cast_one, one_mul]

end HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreRamification

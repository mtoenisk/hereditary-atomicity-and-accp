import HereditaryAtomicity.PrimeCounterexample.NonnormalOrdinaryChoice
import HereditaryAtomicity.PrimeCounterexample.NonnormalOrdinarySmooth
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryGeometry
import HereditaryAtomicity.PrimeCounterexample.HayesHsuTheorem
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # Protecting the critical fibres of a nonnormal ordinary successor -/

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open Polynomial IsDedekindDomain OrdinaryPresentation
open scoped Polynomial WithZero

/-- Add all critical fibres of the pure generator and all endpoint zeroes
to a finite protection set on the raw input. One derivation nonzero at a
simple marked jet cuts out a finite set containing the critical locus on
the normalized curve. Contract those actual height-one primes to the order. -/
theorem exists_finite_protection_of_pure_jet {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [IsDedekindDomain B] [Algebra k B] [Algebra.FormallySmooth k B]
    [Algebra A B] [Algebra.IsIntegral A B] (e U : B) (he : e≠0)
    (β : B →ₐ[k] AlgebraicClosure k) (hβ : ¬ CriticalAt β U)
    (M : Finset (Ideal A)) (hM : ∀ P ∈ M,P.IsMaximal) :
    ∃ S : Finset (Ideal A), M ⊆ S ∧ (∀ P ∈ S,P.IsMaximal) ∧
      ∀ α : B →ₐ[k] AlgebraicClosure k, α e=0 ∨ CriticalAt α U →
        RingHom.ker (α.toRingHom.comp (algebraMap A B)) ∈ S := by
  classical
  let := β.toRingHom.toAlgebra
  obtain ⟨D,hD⟩ := (noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) U).mp hβ
  have hD₀ : D U≠0 := fun h => hD (by simp [h])
  let t := e*D U
  have ht : t≠0 := mul_ne_zero he hD₀
  have htfin : {Q : HeightOneSpectrum B | t ∈ Q.asIdeal}.Finite := by
    simpa only [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] using
      (Ideal.finite_factors (I := Ideal.span {t}) (by simpa using ht))
  let C := htfin.toFinset.image (fun Q => Q.asIdeal.under A)
  refine ⟨M∪C,Finset.subset_union_left,?_,?_⟩
  · intro P hP
    obtain h|h := Finset.mem_union.mp hP
    · exact hM P h
    obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp h
    exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q.asIdeal
  · intro α h
    have hm : α t=0 := by
      rcases h with h|h
      · simp [t,h]
      have hd : α (D U)=0 := by
        let := α.toRingHom.toAlgebra
        by_contra hne
        exact ((noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) U).mpr ⟨D,hne⟩) h
      simp [t,hd]
    let Q : HeightOneSpectrum B := ⟨RingHom.ker α.toRingHom,RingHom.ker_isPrime _,fun h =>
      ht (show t ∈ (⊥ : Ideal B) from h ▸ hm)⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Q,htfin.mem_toFinset.mpr hm,rfl⟩)

/-- The realized pure-slot specialization on the smooth normalization.
The finite raw residue tests can be chosen before taking the normalization
and yield all the geometric separability conditions there. -/
theorem smooth_corrected_ordinary_on_normalization {p : ℕ} [Fact p.Prime] {A B K ι : Type*}
    [CommRing A] [CommRing B] [Field K] [Algebra A K] [Algebra A B]
    [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A] [Algebra (ZMod p) B]
    [Algebra.Smooth (ZMod p) B] [CharP B p] [Fintype ι]
    {e U : A} {v : Valuation K ℤᵐ⁰} {I : ι ↪ Ideal A}
    {twists : Finset (AlgebraicClosure (ZMod p))ˣ} {r : ℕ}
    (Q : CurveEquation p e v I twists r) (G : A[X])
    (hG : ∀ j, ∃ a : A, G.coeff j=a^p) (he : ∃ a : B, algebraMap A B e=a^p)
    (hfib : ∀ i, (G+C U*X).map (Ideal.Quotient.mk (I i))=Q.lower.map (Ideal.Quotient.mk (I i)))
    (hI : ∀ i, (I i).IsMaximal)
    (hcover : ∀ α : B →ₐ[ZMod p] AlgebraicClosure (ZMod p),
      α (algebraMap A B e)=0 ∨ CriticalAt α (algebraMap A B U) →
        ∃ i, RingHom.ker (α.toRingHom.comp (algebraMap A B))=I i) :
    Algebra.Smooth (ZMod p) (Ring (algebraMap A B e) 0
      ((G+C U*X).map (algebraMap A B)) Q.m Q.n) := by
  let π := algebraMap A B
  have hn : 0<Q.n := (Nat.zero_le _).trans_lt Q.degree_lt
  have hsep (α : B →ₐ[ZMod p] AlgebraicClosure (ZMod p))
      (h : α (π e)=0 ∨ CriticalAt α (π U)) :
      (ordinarySpecialization (α (π e)) ((G.map π+C (π U)*X^1).map α.toRingHom) Q.m Q.n).Separable := by
    let φ := α.toRingHom.comp π
    obtain ⟨i,hi⟩ := hcover α h
    have H := congrArg (Polynomial.map (pointResidueHom φ hi)) (hfib i)
    simp only [map_pointResidueHom_map_quotient φ hi] at H
    have heq : (G.map π+C (π U)*X^1).map α.toRingHom=Q.lower.map φ := by
      simpa [φ,Polynomial.map_map] using H
    rw [heq]
    exact Q.specialize_separable φ (hI i) hi
  suffices HH : Algebra.Smooth (ZMod p)
      (Ring (π e) 0 (G.map π+C (π U)*X^1) Q.m Q.n) by
    have hpol : (G+C U*X).map π=G.map π+C (π U)*X^1 := by
      simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,pow_one]
    exact (congrArg (fun f : Polynomial B => Algebra.Smooth (ZMod p) (Ring (π e) 0 f Q.m Q.n))
      hpol).mpr HH
  apply smooth_of_protected_pure_slot (k := ZMod p) p (π e) 0 (π U) (G.map π) 1 Q.m_pos hn
    (fun h => Q.tame ((ZMod.natCast_eq_zero_iff _ _).mp h))
  · intro i
    obtain ⟨a,ha⟩ := hG i
    exact ⟨π a,by rw [Polynomial.coeff_map,ha,map_pow]⟩
  · obtain ⟨a,ha⟩ := he
    intro D
    simp [π,ha,Derivation.leibniz_pow,nsmul_eq_mul]
  · exact fun D => D.map_zero
  · intro α hz
    have hs := hsep α (Or.inl hz)
    obtain ⟨i,hi⟩ := hcover α (Or.inl hz)
    have h := congrArg (fun F => F.coeff 0) (hfib i)
    have h₀ : α (π (G.coeff 0))=1 := by
      let φ := α.toRingHom.comp π
      have H := congrArg (pointResidueHom φ hi) h
      change φ (G.coeff 0)=1
      simpa [Q.constant,coeff_C_mul] using H
    refine ⟨?_,?_⟩
    · simp [← coeff_zero_eq_eval_zero,h₀]
    · simpa only [ordinarySpecialization,ite_eq_left hz,map_zero,sub_zero] using hs
  · intro α hnz hc
    have hs := hsep α (Or.inr hc)
    simpa only [ordinarySpecialization,ite_eq_right hnz,map_zero] using hs

/-- The unconditional counting theorem applies to each protected closed point
of the finite-type raw order, including its singular points. -/
theorem closedPointHsuEstimate_nonnormal (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A] (I : Ideal A) (hI : I.IsMaximal) :
    ClosedPointHsuEstimate p I hI := by
  let := hI
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  let : Module.Finite (ZMod p) (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing (ZMod p) _
  let : Finite (A ⧸ I) := Module.finite_of_finite (ZMod p)
  let : Fintype (A ⧸ I) := Fintype.ofFinite _
  exact hsuCoefficientEstimate (A ⧸ I)

/-- Given the marked pure input, a single finite choice supplies the prime
ordinary equation on the raw order and its smooth presentation on the
normalization. The arithmetic input is the unconditional Hayes–Hsu theorem.
Extra closed fibres and forbidden twists can be specified anew each round. -/
theorem exists_smooth_protected_ordinary_of_pure_jet {p : ℕ} [Fact p.Prime] {A B K : Type*}
    [CommRing A] [CommRing B] [IsDedekindDomain B] [Field K] [Algebra A K]
    [Algebra A B] [Algebra.IsIntegral A B] [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A]
    [CharP A p] [Algebra (ZMod p) B] [Algebra.Smooth (ZMod p) B] [CharP B p]
    (e U : A) (v : Valuation K ℤᵐ⁰) (hpole : 0<(v (algebraMap A K e)).log)
    (he : algebraMap A B e≠0) (hep : ∃ a : B, algebraMap A B e=a^p)
    (β : B →ₐ[ZMod p] AlgebraicClosure (ZMod p)) (hβ : ¬ CriticalAt β (algebraMap A B U))
    (M : Finset (Ideal A)) (hM : ∀ q ∈ M,q.IsMaximal)
    (twists : Finset (AlgebraicClosure (ZMod p))ˣ) (hFrob : ∀ x ∈ twists,x^p ∈ twists)
    (hinv : ∀ x ∈ twists,x⁻¹ ∈ twists) (round : ℕ) :
    ∃ S : Finset (Ideal A), M ⊆ S ∧ (∀ P ∈ S,P.IsMaximal) ∧
      ∃ r ≥ round, ∃ Q : CurveEquation p e v (Function.Embedding.subtype (· ∈ S)) twists r,
      ∃ G : A[X], (∀ j, ∃ a : A,G.coeff j=a^p) ∧
        (G+C U*X).natDegree<Q.n ∧ (G+C U*X).coeff 0=1 ∧
        (∀ i : S, (G+C U*X).map (Ideal.Quotient.mk i.val)=Q.lower.map (Ideal.Quotient.mk i.val)) ∧
        OrdinaryInfinity.CoefficientSide v (algebraMap A K e) 0 ((G+C U*X).map (algebraMap A K)) Q.m Q.n ∧
        Algebra.Smooth (ZMod p) (Ring (algebraMap A B e) 0 ((G+C U*X).map (algebraMap A B)) Q.m Q.n) := by
  classical
  obtain ⟨S,hMS,hS,hgeo⟩ := exists_finite_protection_of_pure_jet (algebraMap A B e) (algebraMap A B U) he β hβ M hM
  let I : S ↪ Ideal A := Function.Embedding.subtype (· ∈ S)
  have hI (i : S) : (I i).IsMaximal := hS _ i.property
  have hsu (i : S) := closedPointHsuEstimate_nonnormal p (I i) (hI i)
  obtain ⟨r,hr,Q,G,hG,hdeg,h₀,hfib,hside⟩ :=
    exists_protected_pure_slot e U v hpole I hI hsu twists hFrob hinv round
  refine ⟨S,hMS,hS,r,hr,Q,G,hG,hdeg,h₀,hfib,hside,
    smooth_corrected_ordinary_on_normalization Q G hG hep hfib hI ?_⟩
  intro α hα
  exact ⟨⟨_,hgeo α hα⟩,rfl⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

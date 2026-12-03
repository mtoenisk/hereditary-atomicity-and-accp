import HereditaryAtomicity.PrimeCounterexample.HypersurfaceJacobian
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNormalOpen
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointMonogenic

/-! # Smooth principal neighborhoods of nonzero-ratio divisors

The old affine coefficient stage may be singular outside the smooth patch.
Localizing the ambient polynomial ring and then cutting out the eliminant
computes the same chart as localizing its quotient. A derivation of the
localized ambient ring with nonzero value on the eliminant therefore
certifies the actual local normalization condition.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointNormal

open Polynomial IdealEndpointGluing AffinePerfection
open scoped Polynomial

variable {S : Type*} [CommRing S]

/-- Quotient by a single equation commutes with restriction to a principal open. -/
def quotientOpenEquiv (h a : S) :
    Localization.Away (Ideal.Quotient.mk (Ideal.span {h}) a) ≃+*
      (Localization.Away a ⧸ Ideal.span {algebraMap S (Localization.Away a) h}) := by
  let V := Localization.Away a
  let I : Ideal S := Ideal.span {h}
  let T := S ⧸ I
  let B := V ⧸ I.map (algebraMap S V)
  let : IsLocalization.Away (Ideal.Quotient.mk I a) B := by
    simpa only [IsLocalization.Away,Algebra.algebraMapSubmonoid,Submonoid.map_powers, T, Ideal.Quotient.algebraMap_eq] using
      (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid T (.powers a)) B)
  let e := IsLocalization.algEquiv (.powers (Ideal.Quotient.mk I a))
    (Localization.Away (Ideal.Quotient.mk I a)) B
  exact e.toRingEquiv.trans (Ideal.quotEquivOfEq (by simp [I,V,Ideal.map_span]))

/-- The base-changed prime on the explicitly localized hypersurface. -/
def primeOnQuotientOpen (h a : S) (P : Ideal (S ⧸ Ideal.span {h})) :
    Ideal (Localization.Away a ⧸ Ideal.span {algebraMap S (Localization.Away a) h}) :=
  (P.map (algebraMap _ (Localization.Away (Ideal.Quotient.mk _ a)))).comap
    (quotientOpenEquiv h a).symm.toRingHom

set_option backward.isDefEq.respectTransparency false in
theorem normal_on_smooth_open {k : Type*} [Field k] [Algebra k S] (h a : S)
    [IsDomain (S ⧸ Ideal.span {h})] [Algebra.Smooth k (Localization.Away a)]
    (P : Ideal (S ⧸ Ideal.span {h})) [P.IsPrime] (ha : Ideal.Quotient.mk _ a ∉ P)
    (d : Derivation k (Localization.Away a) (Localization.Away a))
    (hd : Ideal.Quotient.mk _ (d (algebraMap S (Localization.Away a) h)) ∉ primeOnQuotientOpen h a P) :
    IsIntegrallyClosed (Localization.AtPrime P) := by
  let I : Ideal S := Ideal.span {h}
  let R := S ⧸ I
  let f := Ideal.Quotient.mk I a
  let B := Localization.Away f
  let Q := P.map (algebraMap R B)
  let e := quotientOpenEquiv h a
  let C := (Localization.Away a ⧸ Ideal.span {algebraMap S (Localization.Away a) h})
  let U := Q.comap e.symm.toRingHom
  have hdis := (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr ha
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) B P inferInstance hdis
  have hU : U.IsPrime := hQ.comap _
  have hf : f ≠ 0 := by
    intro he
    apply ha
    change f ∈ P
    rw [he]
    exact P.zero_mem
  let : IsDomain B := IsLocalization.Away.isDomain B hf
  let : IsDomain C := e.isDomain_iff.mp inferInstance
  have hn : IsIntegrallyClosed (Localization.AtPrime U) :=
    HypersurfaceJacobian.isIntegrallyClosed_atPrime_of_derivative _ d U hd
  have : IsIntegrallyClosed (Localization.AtPrime Q) := IsIntegrallyClosed.of_equiv
    (R := Localization.AtPrime U) (Localization.localRingEquiv U Q e.symm rfl)
  have H : IsIntegrallyClosed (Localization.AtPrime (Q.under R)) :=
    IsIntegrallyClosed.of_equiv (R := Localization.AtPrime Q)
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (.powers f) Q).symm.toRingEquiv
  let N (q : PrimeSpectrum R) := IsIntegrallyClosed (Localization.AtPrime q.asIdeal)
  have he : (⟨Q.under R,inferInstance⟩ : PrimeSpectrum R) = ⟨P,inferInstance⟩ :=
    PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint (.powers f) B inferInstance hdis)
  exact (congrArg N he).mp H

/-- A protected zero test and a smooth principal-open Jacobian test at
every nonzero-ratio prime divisor imply that the global weighted chart
is normal. Neither test uses normality of the successor. -/
theorem normal_of_smooth_chart_tests {A E k : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [Field E] [Algebra A E]
    [Field k] [Algebra k A] [IsDomain S] [IsNoetherianRing S] [UniqueFactorizationMonoid S]
    (J : Ideal A) {y : E} [Module.Finite A (extension J y)] [FaithfulSMul A (extension J y)]
    [Algebra S (extension J y)] [Algebra.IsIntegral S (extension J y)] [Module.Flat S (extension J y)]
    [Module.Flat A (extension J y)] (hinj : Function.Injective (algebraMap A E))
    {H W : A} {F : A[X]} {m n q ℓ : ℕ} (hm : 0<m) (hℓ : 0<ℓ) (hmeq : m=ℓ*q)
    (hy : y ≠ 0) (hp : J^ℓ = Ideal.span {H}) (hH : H ≠ 0) (hF : F.natDegree<n)
    (he : aeval y (eliminant H W F m n q) = 0)
    (hli : LinearIndependent A (fun i : Fin (m+n) => y^i.val))
    (hzeros : ∀ P : HeightOnePoint A, H ∈ P.val.asIdeal →
      let π := algebraMap A P.val.asIdeal.ResidueField
      π W-(F.map π).coeff 0 ≠ 0 ∧ (m : P.val.asIdeal.ResidueField) ≠ 0 ∧
        (OrdinaryPresentation.endpointZeroPolynomial (π W) (F.map π) n).Separable)
    (hchart : let G := eliminant H W F m n q
      ∀ P : PrimeSpectrum (AdjoinRoot G), P.asIdeal.height=1 → AdjoinRoot.root G ∉ P.asIdeal →
        ∃ a : A[X], AdjoinRoot.mk G a ∉ P.asIdeal ∧ Algebra.Smooth k (Localization.Away a) ∧
          ∃ d : Derivation k (Localization.Away a) (Localization.Away a),
            Ideal.Quotient.mk _ (d (algebraMap A[X] (Localization.Away a) G)) ∉
              primeOnQuotientOpen G a P.asIdeal) : IsIntegrallyClosed (extension J y) := by
  apply normal_of_protected_and_nonzero_ratio (S := S) J hm he
  · intro P hP
    have hJ : J ≤ P.val.asIdeal := (Ideal.IsPrime.pow_le_iff hℓ.ne').mp
      (by rw [hp]; exact P.val.asIdeal.span_singleton_le_iff_mem.mpr hP)
    exact radical_map_at_protected_prime P.val.asIdeal J hinj H W F hy hm hℓ hmeq hp hH hF he
      (fun _ => hzeros P hP) (fun w => (w hJ).elim)
  · intro Q hQ hn
    let G := eliminant H W F m n q
    let C := Algebra.adjoin A {ratio J y}
    obtain ⟨e,heroot⟩ := eliminant_monogenic_equiv J hF he hli
    let T := Q.asIdeal.under C
    let P := T.comap e.toRingHom
    have hT : T.IsPrime := Q.isPrime.comap _
    have hP : P.IsPrime := hT.comap _
    let e₁ := Localization.localRingEquiv P T e.toRingEquiv rfl
    obtain ⟨e₂⟩ := ratio_localRingEquiv J hy Q.asIdeal hn
    let equiv := e₁.trans e₂
    have hheight := equiv.ringKrullDim
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P, IsLocalization.AtPrime.ringKrullDim_eq_height Q.asIdeal] at hheight
    have hn' : AdjoinRoot.root G ∉ P := by
      intro h
      apply hn
      change (e (AdjoinRoot.root G) : extension J y) ∈ Q.asIdeal at h
      rwa [heroot] at h
    obtain ⟨a,ha,hs,d,hd⟩ := hchart ⟨P,hP⟩ ((WithBot.coe_eq_coe.mp hheight).trans hQ) hn'
    let : IsDomain (AdjoinRoot G) := e.toRingEquiv.isDomain_iff.mpr inferInstance
    let : IsDomain (A[X] ⧸ Ideal.span {G}) := ‹IsDomain (AdjoinRoot G)›
    let : IsIntegrallyClosed (Localization.AtPrime P) :=
      @normal_on_smooth_open A[X] _ k _ _ G a _ hs P hP ha d hd
    exact IsIntegrallyClosed.of_equiv (R := Localization.AtPrime P) equiv

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointNormal

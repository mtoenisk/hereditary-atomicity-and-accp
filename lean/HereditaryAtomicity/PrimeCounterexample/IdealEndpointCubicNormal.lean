import HereditaryAtomicity.PrimeCounterexample.IdealEndpointCubicOpen
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointCoefficientOpen
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNormalOpen
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointMonogenic

/-! # Normality of the actual marked algebra on a principal open of cubics -/

noncomputable section
universe u
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointCubicOpen

open Polynomial MixedIncidence MixedOrdinary IdealEndpointNormal IdealEndpointGluing AffinePerfection
open scoped Polynomial
variable {A : Type u} {k : Type*} [CommRing A] [Field k] [Algebra k A]

/-- Apply the coefficient-open Jacobian result at the residue point of a prime
of the monogenic quotient. Monicity gives going down to the old stage. -/
theorem properties_atPrime_of_open (G : A[X]) [IsDomain (AdjoinRoot G)] (hG : G.Monic)
    (hopen : ∀ {K : Type u} [Field K] (α : A →+* K) (y : K), (RingHom.ker α).height ≤ 1 →
      y ≠ 0 → G.eval₂ α y = 0 → OnCoefficientOpen (k := k) G α y)
    (P : PrimeSpectrum (AdjoinRoot G)) (hP : P.asIdeal.height ≤ 1)
    (hn : AdjoinRoot.root G ∉ P.asIdeal) :
    Algebra.IsSmoothAt k P.asIdeal ∧ IsIntegrallyClosed (Localization.AtPrime P.asIdeal) := by
  let π := algebraMap (AdjoinRoot G) P.asIdeal.ResidueField
  let α := π.comp (AdjoinRoot.of G)
  let z := π (AdjoinRoot.root G)
  have hker : RingHom.ker α = P.asIdeal.under A := by
    change (RingHom.ker π).comap (AdjoinRoot.of G) = P.asIdeal.under A
    exact congrArg (Ideal.comap (AdjoinRoot.of G)) P.asIdeal.ker_algebraMap_residueField
  let : Module.Free A (AdjoinRoot G) := hG.free_adjoinRoot
  have hdim : (RingHom.ker α).height ≤ 1 := by
    rw [hker]
    exact under_height_le_of_goingDown (A := A) 1 P hP
  have hr : G.eval₂ α z = 0 := by
    rw [show G.eval₂ α z = π (G.eval₂ (AdjoinRoot.of G) (AdjoinRoot.root G)) from
      (Polynomial.hom_eval₂ ..).symm, AdjoinRoot.eval₂_root, map_zero]
  obtain ⟨t,ht,hs,D,hD⟩ := hopen α z hdim
    (fun he => hn (Ideal.algebraMap_residueField_eq_zero.mp he)) hr
  exact ⟨smooth_of_coefficient_derivative G P.asIdeal t ht D hD,
    normal_of_coefficient_derivative G P.asIdeal t ht D hD⟩

/-- On the ratio open the monogenic prime has the same height and local
ring as the actual marked prime. Its distinguished root remains nonzero. -/
theorem monogenic_local_data {E : Type*} [Field E] [Algebra A E]
    (J : Ideal A) {y : E} (hy : y ≠ 0) (Q : PrimeSpectrum (extension J y))
    (hn : ratio J y ∉ Q.asIdeal) {G : A[X]}
    (e : AdjoinRoot G ≃ₐ[A] Algebra.adjoin A {ratio J y})
    (heroot : (e (AdjoinRoot.root G) : extension J y) = ratio J y) :
    let T := Q.asIdeal.under (Algebra.adjoin A {ratio J y})
    let P := T.comap e.toRingHom
    P.height = Q.asIdeal.height ∧ AdjoinRoot.root G ∉ P ∧
      Nonempty (Localization.AtPrime P ≃+* Localization.AtPrime Q.asIdeal) := by
  let T := Q.asIdeal.under (Algebra.adjoin A {ratio J y})
  let P := T.comap e.toRingHom
  have hT : T.IsPrime := Q.isPrime.comap _
  have hP : P.IsPrime := hT.comap _
  let e₁ := Localization.localRingEquiv P T e.toRingEquiv rfl
  obtain ⟨e₂⟩ := ratio_localRingEquiv J hy Q.asIdeal hn
  let f := e₁.trans e₂
  have hheight := f.ringKrullDim
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P,
    IsLocalization.AtPrime.ringKrullDim_eq_height Q.asIdeal] at hheight
  refine ⟨WithBot.coe_eq_coe.mp hheight, ?_, ⟨f⟩⟩
  intro hr
  apply hn
  change (e (AdjoinRoot.root G) : extension J y) ∈ Q.asIdeal at hr
  rwa [heroot] at hr

/-- A single cubic principal open suffices for the actual extension. The
remaining inputs concern the old stage, the generic degree, finite flatness,
and the separability tests at the protected divisors. -/
theorem exists_normal_extension_open {E S ι : Type*} [Field E] [Algebra A E]
    [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra.FinitePresentation k A]
    [Fintype ι] [CommRing S] [IsDomain S] [IsNoetherianRing S] [UniqueFactorizationMonoid S]
    (hinf : ¬ Module.Finite k A)
    (hold : ∀ p : PrimeSpectrum A, p.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k p.asIdeal)
    (J : Ideal A) (H W : A) (m n q ℓ : ℕ) (hm : 0 < m) (hℓ : 0 < ℓ) (hmq : m = ℓ*q)
    (hp : J^ℓ = Ideal.span {H}) (hH : H ≠ 0) (hinj : Function.Injective (algebraMap A E))
    (h : ι → A) (hgen : Algebra.adjoin k (Set.range h) = ⊤)
    (slot : ι → ℕ) (hs : Function.Injective slot) (hpos : ∀ j, 0 < slot j) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      let F := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
      ∀ (y : E) [Module.Finite A (extension J y)] [FaithfulSMul A (extension J y)]
        [Algebra S (extension J y)] [Algebra.IsIntegral S (extension J y)] [Module.Flat S (extension J y)]
        [Module.Flat A (extension J y)], y ≠ 0 → F.natDegree < n →
        aeval y (eliminant H W F m n q) = 0 →
        LinearIndependent A (fun i : Fin (m+n) => y^i.val) →
        (∀ P : HeightOnePoint A, H ∈ P.val.asIdeal →
          let π := algebraMap A P.val.asIdeal.ResidueField
          π W - (F.map π).coeff 0 ≠ 0 ∧ (m : P.val.asIdeal.ResidueField) ≠ 0 ∧
            (OrdinaryPresentation.endpointZeroPolynomial (π W) (F.map π) n).Separable) →
        IsIntegrallyClosed (extension J y) := by
  obtain ⟨a,ha,ho⟩ := exists_cubic_open hinf hold (H^q) W m n hm h hgen slot hs hpos
  refine ⟨a,ha,?_⟩
  intro c hc
  let F := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
  let G := eliminant H W F m n q
  dsimp only
  intro y _ _ _ _ _ _ hy hF he hi hz
  apply normal_of_protected_and_nonzero_ratio (S := S) J hm he
  · intro P hP
    have hJ : J ≤ P.val.asIdeal := (Ideal.IsPrime.pow_le_iff hℓ.ne').mp
      (by rw [hp]; exact P.val.asIdeal.span_singleton_le_iff_mem.mpr hP)
    exact radical_map_at_protected_prime P.val.asIdeal J hinj H W F hy hm hℓ hmq hp hH hF he
      (fun _ => hz P hP) (fun w => (w hJ).elim)
  · intro Q hQ hn
    let C := Algebra.adjoin A {ratio J y}
    obtain ⟨e,heroot⟩ := eliminant_monogenic_equiv J hF he hi
    let T := Q.asIdeal.under C
    let P := T.comap e.toRingHom
    obtain ⟨hheight,hn',⟨equiv⟩⟩ := monogenic_local_data J hy Q hn e heroot
    let : IsDomain (AdjoinRoot G) := e.toRingEquiv.isDomain_iff.mpr inferInstance
    have hmono : G.Monic := monic_eliminant H W F hF
    let : IsIntegrallyClosed (Localization.AtPrime P) :=
      (properties_atPrime_of_open G hmono (ho c hc) ⟨P,inferInstance⟩
        (hheight.trans hQ).le hn').2
    exact IsIntegrallyClosed.of_equiv equiv

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointCubicOpen

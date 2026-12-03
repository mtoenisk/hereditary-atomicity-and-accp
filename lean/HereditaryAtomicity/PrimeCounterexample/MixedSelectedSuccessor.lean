import HereditaryAtomicity.PrimeCounterexample.MixedBoundaryChoice
import HereditaryAtomicity.PrimeCounterexample.MixedExceptionalDescent
import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedStage
import Mathlib.RingTheory.IsTensorProduct

/-!
# A single arithmetic cubic realizing the geometric mixed successor

The finite-field selection uses the exceptional equation produced on the
geometric model. Base change identifies the selected two-relation quotient
with that model, and faithful flatness descends normality.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrdinarySuccessor.Data

open scoped TensorProduct WithZero Polynomial IntermediateField
open Polynomial OrdinaryPresentation MixedOrdinary IsDedekindDomain

/-- The exponents chosen on the geometric model can be used over the
selected arithmetic constants before extending scalars again. -/
@[simp] theorem map_withExponents {A B ι : Type*} [CommRing A] [CommRing B]
    (D : Data A ι) (f : A →+* B) (m n : ℕ) :
    (D.withExponents m n).map f = (D.map f).withExponents m n := rfl

/-- Finite presentation over the geometric constants passes to the new
stage through its two displayed equations. -/
theorem finitePresentation_next {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [Algebra.FinitePresentation k A] [Fintype ι] (D : Data A ι) (c : Fin 4 → k) :
    Algebra.FinitePresentation k (D.Next c) := by
  have : Algebra.FinitePresentation k (MvPolynomial (Fin 2) A) :=
    Algebra.FinitePresentation.mvPolynomial_of_finitePresentation _
  exact Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))

/-- Transport height-one smoothness between two models over the same
geometric constant field, including their local rings at the corresponding primes. -/
theorem smooth_height_one_of_equiv {k R S : Type*} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S)
    (h : ∀ Q : PrimeSpectrum R, Q.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k Q.asIdeal) :
    ∀ P : PrimeSpectrum S, P.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k P.asIdeal := by
  intro P hp
  let Q := PrimeSpectrum.comap e.toRingHom P
  have hq : Q.asIdeal.height ≤ 1 := by
    change (P.asIdeal.comap e.toRingEquiv).height ≤ 1
    rwa [RingEquiv.height_comap]
  let E := IsLocalization.algEquivOfAlgEquiv (M := Q.asIdeal.primeCompl) (T := P.asIdeal.primeCompl)
    (Localization.AtPrime Q.asIdeal) (Localization.AtPrime P.asIdeal) e (e.toRingEquiv.map_primeCompl_comap_eq P.asIdeal)
  exact (Algebra.FormallySmooth.iff_of_equiv E).mp (h Q hq)

section Change

variable {k Ω A G ι : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing A] [Algebra k A] [CommRing G] [Algebra k G] [Algebra Ω G] [Algebra A G]
    [IsScalarTower k A G] [IsScalarTower k Ω G] [Fintype ι] (D : Data A ι)

theorem tail_map_constants (c : Fin 4 → k) :
    (D.tail c).map (algebraMap A G) =
      (D.map (algebraMap A G)).tail (algebraMap k Ω ∘ c) := by
  simp [tail, Data.map, taggedTail, cubic, Polynomial.map_sum, ← IsScalarTower.algebraMap_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Extension of constants of the actual raw ring, across any specified
pushout of the old affine stage. -/
def geometricEquiv [Algebra.IsPushout k Ω A G] (c : Fin 4 → k) :
    Ω ⊗[k] D.Next c ≃ₐ[Ω] (D.map (algebraMap A G)).Next (algebraMap k Ω ∘ c) := by
  let i := algebraMap A G
  change _ ≃ₐ[Ω] Ring (i D.e) ((i D.b)^D.N) _ D.m D.n
  rw [← map_pow, ← D.tail_map_constants (Ω := Ω) (G := G)]
  exact (Algebra.IsPushout.cancelBaseChangeAlg k Ω A G (D.Next c)).symm.trans
    ((baseChangeEquiv G D.e (D.b^D.N) (D.tail c) D.m D.n).restrictScalars Ω)

end Change

/-- The arithmetic finite free normal domain, in the actual quotient. -/
structure ArithmeticStep {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] [Fintype ι]
    (D : Data A ι) (c : Fin 4 → k) : Prop where
  domain : IsDomain (D.Next c)
  normal : IsIntegrallyClosed (D.Next c)
  finite : Module.Finite A (D.Next c)
  free : Module.Free A (D.Next c)
  rank : Module.finrank A (D.Next c) = D.m+D.n

theorem arithmeticStep_of_geometric {k Ω A G ι K V : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing A] [IsDomain A] [Algebra k A] [CommRing G] [Algebra k G] [Algebra Ω G] [Algebra A G]
    [IsScalarTower k A G] [IsScalarTower k Ω G] [Algebra.IsPushout k Ω A G] [Fintype ι]
    [Field K] [Algebra G K] [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]
    (D : Data A ι) (v : HeightOneSpectrum V) (c : Fin 4 → k)
    (hn : (D.map (algebraMap A G)).NormalStep (K := K) v (algebraMap k Ω ∘ c))
    {p : ℕ} (ha : D.Admissible p) (he : D.e ≠ 0) :
    ArithmeticStep D c ∧ IsDomain (Ω ⊗[k] D.Next c) ∧ IsIntegrallyClosed (Ω ⊗[k] D.Next c) := by
  let B := D.Next c
  let e := D.geometricEquiv (Ω := Ω) (G := G) c
  have := hn.domain
  have := hn.normal
  have hD : IsDomain (Ω ⊗[k] B) := e.injective.isDomain _
  have hC : IsIntegrallyClosed (Ω ⊗[k] B) := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  let g := Algebra.TensorProduct.comm k B Ω
  have : IsDomain (B ⊗[k] Ω) := g.injective.isDomain _
  have : IsIntegrallyClosed (B ⊗[k] Ω) := IsIntegrallyClosed.of_equiv (R := Ω ⊗[k] B) g.symm.toRingEquiv
  obtain ⟨hd,hc⟩ := MixedNormality.normalDomain_of_faithfullyFlat B (B ⊗[k] Ω)
  have hF := MixedIncidence.taggedTail_natDegree_lt D.tag D.slot c ha.six_lt ha.slot_lt
  let bas := signedBasis D.e (D.b^D.N) (D.tail c) he ha.m_pos hF
  refine ⟨⟨hd,hc,OrdinaryPresentation.finite _ _ _ ha.m_pos hF,.of_basis bas,?_⟩,hD,hC⟩
  rw [Module.finrank_eq_card_basis bas, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have := ha.m_pos
  omega

/-- Any ambient realization of the two coordinate equations identifies
the complete arithmetic quotient with its literal generated subalgebra. -/
theorem ArithmeticStep.realization {k A ι U : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Fintype ι] [Field U] [Algebra A U] [FaithfulSMul A U] {D : Data A ι}
    {c : Fin 4 → k} (S : ArithmeticStep D c) (x y : U) (hxy : x*y = algebraMap A U D.e)
    (hrel : x^D.m + y^D.n + (D.tail c).aeval y = algebraMap A U (D.b^D.N)) :
    ∃ E : D.Next c ≃ₐ[A] Algebra.adjoin A ({x,y} : Set U),
      (E (endpoint D.e (D.b^D.N) (D.tail c) D.m D.n) : U) = x ∧
      (E (ratio D.e (D.b^D.N) (D.tail c) D.m D.n) : U) = y := by
  let B := D.Next c
  have := S.domain
  have := S.finite
  let f := lift D.e (D.b^D.N) (D.tail c) D.m D.n x y hxy hrel
  have hf : Function.Injective f := MixedEmbeddedStage.injective_of_comp (algebraMap A B)
    (algebraMap_isIntegral_iff.mpr inferInstance) f.toRingHom (by
      intro a b hab
      change f (algebraMap A B a) = f (algebraMap A B b) at hab
      exact FaithfulSMul.algebraMap_injective A U ((f.commutes a).symm.trans (hab.trans (f.commutes b))))
  have hr : f.range = Algebra.adjoin A ({x,y} : Set U) := by
    rw [← Algebra.map_top, ← adjoin_coordinates D.e (D.b^D.N) (D.tail c) D.m D.n,
      AlgHom.map_adjoin, Set.image_insert_eq, Set.image_singleton]
    simp [f]
  let E := (AlgEquiv.ofInjective f hf).trans (Subalgebra.equivOfEq _ _ hr)
  exact ⟨E,lift_endpoint _ _ _ _ _ x y hxy hrel,lift_ratio _ _ _ _ _ x y hxy hrel⟩

open MixedSpecialization in
/-- A prime-degree arithmetic constant extension realizing the prescribed
Entin lower bound supplies one cubic with the required labelled fibres,
geometric normalization, unique boundary and arithmetic finite free rank.
The open `H` with its geometric implication comes from
`Data.exists_normal_step_open` before the arithmetic constants are chosen. -/
theorem exists_selected_successor {k E Ω A G ι K V I : Type*}
    [Field k] [Finite k] [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
    [Field Ω] [Algebra E Ω] [CommRing A] [IsDomain A] [Algebra E A]
    [CommRing G] [Algebra E G] [Algebra Ω G] [Algebra A G]
    [IsScalarTower E A G] [IsScalarTower E Ω G] [Algebra.IsPushout E Ω A G] [Fintype ι]
    [Field K] [Algebra G K] [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]
    [Fintype I] (L : I → Type*) [∀ i, Field (L i)] [∀ i, Algebra E (L i)]
    [∀ i, FiniteDimensional E (L i)] [∀ i, IsGalois E (L i)]
    (D : Data A ι) {p : ℕ} (ha : D.Admissible p) (he : D.e ≠ 0)
    (v : HeightOneSpectrum V) (H : MixedIncidence.Parameters Ω) (hH : H ≠ 0)
    (ho : ∀ c : Fin 4 → Ω, MvPolynomial.eval c H ≠ 0 → (D.map (algebraMap A G)).NormalStep (K := K) v c)
    (label : ∀ i, A →ₐ[E] L i) (hprime : (Module.finrank k E).Prime)
    (excluded : Finset E) (den : ℕ)
    (hsize : 2*den*(H.totalDegree + (Nat.card k + excluded.card)) < Nat.card E)
    (hEntin : (Nat.card E)^4 ≤ 2*den*(irreducibleCubics (labelOrbit (K := E) L
      (fun i => label i D.e) (fun i => label i (D.b^D.N)) (fun i j => label i (D.tag j))
      D.slot D.m D.n)).card) :
    ∃ c : MixedSpecialization.Parameters E,
      let u := coordinates c
      let g := algebraMap E Ω ∘ u
      c.1 ∉ excluded ∧ k⟮c.1⟯ = ⊤ ∧ c.2.2.2 ≠ 0 ∧ MvPolynomial.eval g H ≠ 0 ∧
        ArithmeticStep D u ∧ IsDomain (Ω ⊗[E] D.Next u) ∧ IsIntegrallyClosed (Ω ⊗[E] D.Next u) ∧
        (D.map (algebraMap A G)).NormalStep (K := K) v g ∧
        ∀ i, let φ := algebraMap E (L i)
          Irreducible (taggedFibre (label i D.e) (label i (D.b^D.N)) (fun j => label i (D.tag j)) D.slot
            (φ c.1) (φ c.2.1) (φ c.2.2.1) (φ c.2.2.2) D.m D.n) := by
  obtain ⟨c,hc,hexc,hgen,h3,hir⟩ :=
    MixedExceptionalDescent.exists_tagged_cubic_avoiding_geometric_equation (k := k) L
      (fun i => label i D.e) (fun i => label i (D.b^D.N)) (fun i j => label i (D.tag j))
      D.slot ha.six_lt ha.slot_lt hprime excluded H hH den hsize hEntin
  have hg := ho _ hc
  obtain ⟨har,hd,hn⟩ := D.arithmeticStep_of_geometric (Ω := Ω) (G := G) v (coordinates c) hg ha he
  exact ⟨c,hexc,hgen,h3,hc,har,hd,hn,hg,hir⟩

/-- In the scheduler, adjoining the chosen coordinates is literal subring
closure inside the common ambient field. This equivalence sends constants
and both coordinates to their prescribed ambient elements. -/
theorem ArithmeticStep.realization_subring {k ι U : Type*} [Field k] [Fintype ι]
    [Field U] (A : Subring U) [Algebra k A] {D : Data A ι} {c : Fin 4 → k}
    (S : ArithmeticStep D c) (x y : U) (hxy : x*y = (D.e : U))
    (hrel : x^D.m + y^D.n + (D.tail c).aeval y = ((D.b^D.N : A) : U)) :
    ∃ E : D.Next c ≃+* Subring.closure ((A : Set U) ∪ {x,y}),
      (∀ a : A, (E (algebraMap A (D.Next c) a) : U) = a) ∧
      (E (endpoint D.e (D.b^D.N) (D.tail c) D.m D.n) : U) = x ∧
      (E (ratio D.e (D.b^D.N) (D.tail c) D.m D.n) : U) = y := by
  obtain ⟨f,hx,hy⟩ := S.realization x y hxy hrel
  have he : (Algebra.adjoin A ({x,y} : Set U)).toSubring = Subring.closure ((A : Set U) ∪ {x,y}) := by
    rw [Algebra.adjoin_eq_ring_closure]
    congr 2
    exact Subtype.range_coe
  exact ⟨f.toRingEquiv.trans (RingEquiv.subringCongr he),
    fun a => congrArg Subtype.val (f.commutes a),hx,hy⟩

/-- A geometric normality check in any fixed algebraically closed field
serves every later algebraic extension of arithmetic constants, including
the infinite constant union. -/
theorem normalDomain_after_algebraic_constants {k Ω T : Type*} [Field k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] [CommRing T] [Algebra k T] (hd : IsDomain (Ω ⊗[k] T))
    (hc : IsIntegrallyClosed (Ω ⊗[k] T)) (L : Type*) [Field L] [Algebra k L]
    [Algebra.IsAlgebraic k L] : IsDomain (L ⊗[k] T) ∧ IsIntegrallyClosed (L ⊗[k] T) := by
  let f : L →ₐ[k] Ω := IsAlgClosed.lift
  let := f.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' (S := L) f.comp_algebraMap.symm
  let U := L ⊗[k] T
  let V := U ⊗[L] Ω
  let e := (Algebra.TensorProduct.comm L U Ω).trans
    ((Algebra.TensorProduct.cancelBaseChange k L Ω Ω T).restrictScalars L)
  have : IsDomain V := e.injective.isDomain _
  have : IsIntegrallyClosed V := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  exact MixedNormality.normalDomain_of_faithfullyFlat U V

end HereditaryAtomicity.PrimeCounterexample.MixedOrdinarySuccessor.Data

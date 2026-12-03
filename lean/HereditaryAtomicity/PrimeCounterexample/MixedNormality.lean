import HereditaryAtomicity.CharTwoCounterexample.StageUnion
import HereditaryAtomicity.PrimeCounterexample.MixedDimension
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import HereditaryAtomicity.PrimeCounterexample.BalancedCover
import HereditaryAtomicity.PrimeCounterexample.OrdinarySmooth

/-!
# Geometric normality of an increasing union of mixed tower stages

We test normality and integrality separately on the tensor product with each
constant field extension. Flatness preserves the stage embeddings. Every
tensor belongs to one of the extended stages, even for an infinite extension.
-/

open scoped TensorProduct
namespace HereditaryAtomicity.PrimeCounterexample

namespace MixedNormality

open CharTwoCounterexample

variable {k : Type*} [Field k]

/-- An algebra covered by an increasing sequence of domain subalgebras is a domain. -/
private theorem isDomain_of_covered {T : Type*} [CommRing T] [Algebra k T]
    (U : ℕ →o Subalgebra k T) (hcov : ∀ x : T, ∃ n, x ∈ U n)
    (hdom : ∀ n, IsDomain (U n)) : IsDomain T := by
  have : Nontrivial (U 0) := (hdom 0).toNontrivial
  have : Nontrivial T := ⟨0, 1, fun h =>
    zero_ne_one (Subtype.ext h : (0 : U 0) = 1)⟩
  have : NoZeroDivisors T := by
    constructor
    intro x y hxy
    obtain ⟨i, hi⟩ := hcov x
    obtain ⟨j, hj⟩ := hcov y
    let n := max i j
    have := hdom n
    let a : U n := ⟨x, U.monotone (Nat.le_max_left ..) hi⟩
    let b : U n := ⟨y, U.monotone (Nat.le_max_right ..) hj⟩
    have hab : a * b = 0 := Subtype.ext hxy
    exact (mul_eq_zero.mp hab).imp (congrArg Subtype.val) (congrArg Subtype.val)
  exact NoZeroDivisors.to_isDomain _

/-- A domain covered by an increasing sequence of normal subalgebras is normal.
Embed the whole diagram into the fraction field of the union so integrality of
a fraction can be tested at a common stage. -/
private theorem isIntegrallyClosed_of_covered {T : Type*} [CommRing T] [IsDomain T] [Algebra k T]
    (U : ℕ →o Subalgebra k T) (hcov : ∀ x : T, ∃ n, x ∈ U n)
    (hnorm : ∀ n, IsIntegrallyClosed (U n)) : IsIntegrallyClosed T := by
  let F := FractionRing T
  let j : T →ₐ[k] F := IsScalarTower.toAlgHom k T F
  have hj : Function.Injective j := IsFractionRing.injective T F
  let V : ℕ →o Subalgebra k F := ⟨fun n => (U n).map j,
    fun _ _ h => Subalgebra.map_mono (U.monotone h)⟩
  have hV (n : ℕ) : IsIntegrallyClosed (V n) := by
    have := hnorm n
    exact IsIntegrallyClosed.of_equiv ((U n).equivMapOfInjective j hj).toRingEquiv
  have hu : StageUnion.ring V = j.range := by
    ext x
    rw [StageUnion.mem_ring]
    constructor
    · rintro ⟨n, a, _, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨n, ha⟩ := hcov a
      exact ⟨n, a, ha, rfl⟩
  have : IsIntegrallyClosed j.range := hu ▸ StageUnion.integrallyClosed V hV
  exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective j hj).symm.toRingEquiv

variable {K : Type*} [Field K] [Algebra k K]
variable (A : ℕ →o Subalgebra k K) (L : Type*) [Field L] [Algebra k L]

/-- The comparison map of a scalar-extended stage into the scalar-extended union. -/
private noncomputable def stageMap (n : ℕ) :
    L ⊗[k] A n →ₐ[k] L ⊗[k] (StageUnion.ring A) :=
  Algebra.TensorProduct.map (AlgHom.id k L) (StageUnion.inclusion A n)

private theorem stageMap_injective (n : ℕ) : Function.Injective (stageMap A L n) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := L)
    (StageUnion.inclusion A n).toLinearMap (Subalgebra.inclusion_injective (le_iSup (fun i => A i) n))

private theorem stageMap_range_mono : Monotone (fun n => (stageMap A L n).range) := by
  intro i j hij x hx
  obtain ⟨a, rfl⟩ := hx
  let f := Subalgebra.inclusion (A.monotone hij)
  refine ⟨Algebra.TensorProduct.map (AlgHom.id k L) f a, ?_⟩
  change ((stageMap A L j).comp (Algebra.TensorProduct.map (AlgHom.id k L) f)) a = _
  rw [stageMap, ← Algebra.TensorProduct.map_comp]
  rfl

/-- Every tensor descends to one stage. Its coefficients can be arbitrary
elements of the chosen extension field. -/
private theorem exists_tensor_stage (x : L ⊗[k] (StageUnion.ring A)) :
    ∃ n, x ∈ (stageMap A L n).range := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨n, hn⟩ := (StageUnion.mem_ring A).mp b.property
    exact ⟨n, a ⊗ₜ[k] (⟨_, hn⟩ : A n), rfl⟩
  | add x y hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact ⟨max i j, ((stageMap A L _).range).add_mem
      (stageMap_range_mono A L (Nat.le_max_left ..) hi)
      (stageMap_range_mono A L (Nat.le_max_right ..) hj)⟩

/-- For each field extension, geometric integrality and normality of the
finite stages imply the same two properties of the scalar-extended union. -/
theorem normalDomain_tensor_union
    (hd : ∀ n, IsDomain (L ⊗[k] A n))
    (hc : ∀ n, IsIntegrallyClosed (L ⊗[k] A n)) :
    IsDomain (L ⊗[k] (StageUnion.ring A)) ∧ IsIntegrallyClosed (L ⊗[k] (StageUnion.ring A)) := by
  let U : ℕ →o Subalgebra k (L ⊗[k] (StageUnion.ring A)) :=
    ⟨_, stageMap_range_mono A L⟩
  let e (n : ℕ) := AlgEquiv.ofInjective (stageMap A L n) (stageMap_injective A L n)
  have : IsDomain (L ⊗[k] (StageUnion.ring A)) :=
    isDomain_of_covered U (exists_tensor_stage A L) (fun n => by
      have := hd n
      exact Function.Injective.isDomain (e n).symm (e n).symm.injective)
  refine ⟨this, isIntegrallyClosed_of_covered U (exists_tensor_stage A L) (fun n => ?_)⟩
  have := hc n
  exact IsIntegrallyClosed.of_equiv (e n).toRingEquiv

/-- Extending constants first from a stage's field to the common field and
then to a test field gives the tensor product directly over the stage's
field. The common extension can be infinite algebraic. -/
theorem normalDomain_of_constant_model
    {k₀ k L E T : Type*} [Field k₀] [Field k] [Field L]
    [CommRing E] [CommRing T] [Algebra k₀ k] [Algebra k₀ L] [Algebra k L]
    [IsScalarTower k₀ k L] [Algebra k₀ E] [Algebra k T]
    (model : T ≃ₐ[k] k ⊗[k₀] E)
    (hd : IsDomain (L ⊗[k₀] E)) (hc : IsIntegrallyClosed (L ⊗[k₀] E)) :
    IsDomain (L ⊗[k] T) ∧ IsIntegrallyClosed (L ⊗[k] T) := by
  have := hd
  have := hc
  let e := (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) model).trans
    (Algebra.TensorProduct.cancelBaseChange k₀ k L L E)
  exact ⟨Function.Injective.isDomain e e.injective, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩

/-- The actual polynomial seed remains a normal domain over every test field.
Its dimension can be any natural number. -/
theorem normalDomain_polynomial_seed (r : ℕ) :
    IsDomain (L ⊗[k] MvPolynomial (Fin r) k) ∧
      IsIntegrallyClosed (L ⊗[k] MvPolynomial (Fin r) k) := by
  let e : L ⊗[k] MvPolynomial (Fin r) k ≃ₐ[L] MvPolynomial (Fin r) L :=
    MvPolynomial.scalarRTensorAlgEquiv
  exact ⟨Function.Injective.isDomain e e.injective, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩

/-- For a flat stage over a domain, integrality of the stage is equivalent
to integrality of its generic fibre. This applies to the finite free
ordinary and balanced covers after their constants have been extended. -/
theorem isDomain_iff_genericFibre
    (R S : Type*) [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] [Module.Flat R S] :
    IsDomain S ↔ IsDomain (FractionRing R ⊗[R] S) := by
  let K := FractionRing R
  constructor
  · intro hd
    let M := Algebra.algebraMapSubmonoid S (nonZeroDivisors R)
    have hM : M ≤ nonZeroDivisors S :=
      map_le_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective R S) le_rfl
    have : IsDomain (S ⊗[R] K) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hM
    let e := Algebra.TensorProduct.comm R K S
    exact e.injective.isDomain _
  · intro hd
    let f := Algebra.TensorProduct.includeRight (R := R) (A := K) (B := S)
    have hf : Function.Injective f := Module.Flat.tensorProduct_mk_injective R S K
    exact hf.isDomain _

/-- The normality of a domain descends through a faithfully flat extension
which is itself a normal domain. Divisibility of the numerator by its
denominator descends by contraction of a principal ideal. -/
theorem normalDomain_of_faithfullyFlat
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    [IsDomain S] [IsIntegrallyClosed S] : IsDomain R ∧ IsIntegrallyClosed R := by
  let j := algebraMap R S
  have hj : Function.Injective j := FaithfulSMul.algebraMap_injective R S
  have : IsDomain R := hj.isDomain _
  refine ⟨this, (isIntegrallyClosed_iff (FractionRing R)).mpr ?_⟩
  let E := FractionRing S
  let l := algebraMap S E
  have hl : Function.Injective l := IsFractionRing.injective S E
  let g := Algebra.ofId R E
  let f : FractionRing R →ₐ[R] E := IsFractionRing.liftAlgHom (g := g) (hl.comp hj)
  intro x hx
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective R x
  have hb₀ := mem_nonZeroDivisors_iff_ne_zero.mp hb
  obtain ⟨v,hv⟩ := (isIntegrallyClosed_iff E).mp ‹IsIntegrallyClosed S›
    ((hx.map f).tower_top (A := S))
  have hm : j a = j b * v := by
    apply hl
    rw [map_mul, hv, ← hab, map_div₀, f.commutes, f.commutes]
    change l (j a) = l (j b) * (l (j a) / l (j b))
    rw [mul_div_cancel₀ _ ((map_ne_zero_iff _ hl).mpr ((map_ne_zero_iff _ hj).mpr hb₀))]
  let I : Ideal R := Ideal.span {b}
  have ha' : a ∈ (I.map j).comap j := by
    change j a ∈ (Ideal.span {b}).map j
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact ⟨v,hm⟩
  have ha : a ∈ I := (I.comap_map_eq_self_of_faithfullyFlat (B := S)) ▸ ha'
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp ha
  refine ⟨c, ?_⟩
  rw [← hab, hc, map_mul, mul_div_cancel_left₀ _ ((IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb))]

/-- Testing a stage after extension to an algebraic closure suffices for
normality and integrality over every algebraic extension, including the
infinite common field of constants used by the mixed tower. -/
theorem normalDomain_algebraic_extension_of_closure
    {S : Type*} [CommRing S] [Algebra k S] [Algebra.IsAlgebraic k L]
    (hd : IsDomain (AlgebraicClosure k ⊗[k] S))
    (hc : IsIntegrallyClosed (AlgebraicClosure k ⊗[k] S)) :
    IsDomain (L ⊗[k] S) ∧ IsIntegrallyClosed (L ⊗[k] S) := by
  let Ω := AlgebraicClosure k
  let f : L →ₐ[k] Ω := IsAlgClosed.lift
  let := f.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' (S := L) f.comp_algebraMap.symm
  let U := L ⊗[k] S
  let V := U ⊗[L] Ω
  let e := (Algebra.TensorProduct.comm L U Ω).trans
    ((Algebra.TensorProduct.cancelBaseChange k L Ω Ω S).restrictScalars L)
  have : IsDomain V := e.injective.isDomain _
  have : IsIntegrallyClosed V := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  exact normalDomain_of_faithfullyFlat U V

/-- Checking every finite stage over the algebraic closure gives a normal
domain after extending the entire union to any algebraic field. -/
theorem normalDomain_algebraic_union_of_closure [Algebra.IsAlgebraic k L]
    (hd : ∀ n, IsDomain (AlgebraicClosure k ⊗[k] A n))
    (hc : ∀ n, IsIntegrallyClosed (AlgebraicClosure k ⊗[k] A n)) :
    IsDomain (L ⊗[k] StageUnion.ring A) ∧ IsIntegrallyClosed (L ⊗[k] StageUnion.ring A) :=
  normalDomain_algebraic_extension_of_closure L
    (normalDomain_tensor_union A (AlgebraicClosure k) hd hc).1
    (normalDomain_tensor_union A (AlgebraicClosure k) hd hc).2

/-- A balanced cover can be re-presented using the image of the scheduled
input in the scalar-extended stage. Finite freeness, its rank, and étaleness
survive in all dimensions. -/
theorem balanced_cover_on_extended_stage {A : Type*} [CommRing A] [Algebra k A]
    [Nontrivial (L ⊗[k] A)] (p : ℕ) [Fact p.Prime] [CharP (L ⊗[k] A) p]
    (f : A) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hpm : ¬p ∣ m) (hsum : p ∣ m + n) :
    let E := L ⊗[k] A
    let f' := (Algebra.TensorProduct.includeRight : A →ₐ[k] E) f
    Module.Finite E (FactorCover.Ring f' m n) ∧ Module.Free E (FactorCover.Ring f' m n) ∧
      Module.finrank E (FactorCover.Ring f' m n) = m + n ∧ Algebra.Etale E (FactorCover.Ring f' m n) :=
  BalancedCover.finite_free_etale p _ hm hn hpm hsum

/-- Any ordinary two-equation chart certified smooth by its geometric
Jacobian minors stays smooth after arbitrary extension of its constants. -/
theorem ordinary_chart_smooth_after_baseChange {S : Type*} [CommRing S]
    [Algebra k S] [Algebra.Smooth k S] (f g : S)
    (hjac : ∀ φ : S →ₐ[k] AlgebraicClosure k, φ f = 0 → φ g = 0 →
      ∃ d d' : Derivation k S S, φ (OrdinaryPresentation.jacobianMinor f g d d') ≠ 0) :
    Algebra.Smooth L (L ⊗[k] (S ⧸ Ideal.span ({f,g} : Set S))) := by
  have := OrdinaryPresentation.smooth_quotient_pair_of_geometric_minors f g hjac
  infer_instance

/-- An étale algebra which is a domain over a normal domain is normal.
Its generic fibre is a localization and a finite-dimensional domain over
the base fraction field. The smooth base-change theorem for integral
closure can therefore be applied in its fraction field. -/
theorem isIntegrallyClosed_of_etale
    (R S : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra.Etale R S] : IsIntegrallyClosed S := by
  let K := FractionRing R
  let T := S ⊗[R] K
  let M := Algebra.algebraMapSubmonoid S (nonZeroDivisors R)
  have hM : M ≤ nonZeroDivisors S :=
    map_le_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective R S) le_rfl
  have : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hM
  let e := Algebra.TensorProduct.comm R S K
  have : IsDomain (K ⊗[R] S) := e.symm.injective.isDomain _
  have : Module.Finite K (K ⊗[R] S) := Algebra.FormallyUnramified.finite_of_free _ _
  have hfld : IsField T := e.toRingEquiv.toMulEquiv.isField
    (isField_of_isIntegral_of_isField' (R := K) (Field.toIsField K))
  have hi : Function.Injective (algebraMap S T) := IsLocalization.injective T hM
  have : IsFractionRing S T := IsLocalization.of_le M (nonZeroDivisors S) hM fun a ha => by
    let := hfld.toField
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hi).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha))
  apply (isIntegrallyClosed_iff T).mpr
  intro x hx
  obtain ⟨z,hz⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S)
    (B := K)).surjective ⟨x,hx⟩
  let F := TensorProduct.toIntegralClosure R S K
  have hz' : ∀ t, (F t : T) ∈ Set.range (algebraMap S T) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul s c =>
      obtain ⟨r,hr⟩ := (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed R› c.property
      refine ⟨s * algebraMap R S r, ?_⟩
      change algebraMap S T (s * algebraMap R S r) = s ⊗ₜ[R] (c : K)
      rw [← hr]
      change (s * algebraMap R S r) ⊗ₜ[R] (1 : K) = s ⊗ₜ[R] (algebraMap R K) r
      rw [Algebra.algebraMap_eq_smul_one (A := K), TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
    | add u v hu hv =>
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      exact ⟨a+b, by rw [map_add, ha, hb, map_add]; rfl⟩
  obtain ⟨a,ha⟩ := hz' z
  exact ⟨a, ha.trans (congrArg Subtype.val hz)⟩

/-- On the actual balanced cover of a normal stage, generic-fibre
integrality is the remaining input for normality of the whole cover. -/
theorem normalDomain_balanced_of_genericFibre
    {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (f : R) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hpm : ¬p ∣ m) (hsum : p ∣ m+n)
    (hd : IsDomain (FractionRing R ⊗[R] FactorCover.Ring f m n)) :
    IsDomain (FactorCover.Ring f m n) ∧ IsIntegrallyClosed (FactorCover.Ring f m n) := by
  obtain ⟨_, _, _, _⟩ := BalancedCover.finite_free_etale p f hm hn hpm hsum
  have := (isDomain_iff_genericFibre R (FactorCover.Ring f m n)).mpr hd
  exact ⟨this, isIntegrallyClosed_of_etale R _⟩

/-- The scalar extension of an existing balanced cover is a normal domain
when the changed base is normal and the new generic fibre is integral. -/
theorem normalDomain_balanced_baseChange
    {R E : Type*} [CommRing R] [CommRing E] [Algebra R E] [IsDomain E] [IsIntegrallyClosed E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (f : R) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hpm : ¬p ∣ m) (hsum : p ∣ m+n)
    (hd : IsDomain (FractionRing E ⊗[E] FactorCover.Ring (algebraMap R E f) m n)) :
    IsDomain (E ⊗[R] FactorCover.Ring f m n) ∧ IsIntegrallyClosed (E ⊗[R] FactorCover.Ring f m n) := by
  obtain ⟨_,_⟩ := normalDomain_balanced_of_genericFibre p (algebraMap R E f) hm hn hpm hsum hd
  let e := FactorCover.baseChangeEquiv E f m n
  exact ⟨e.injective.isDomain _, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩

/-- A prime localization on a smooth chart of a finite-presentation domain
over a field is normal. Standard étale coordinates reduce this to the
normality of a polynomial algebra. -/
theorem isIntegrallyClosed_atPrime_of_isSmoothAt
    {S : Type*} [CommRing S] [IsDomain S] [Algebra k S] [Algebra.FinitePresentation k S]
    (Q : Ideal S) [Q.IsPrime] [Algebra.IsSmoothAt k Q] :
    IsIntegrallyClosed (Localization.AtPrime Q) := by
  obtain ⟨f,hf,n,_,_,_⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := Q)
  let B := Localization.Away f
  have hf₀ : f ≠ 0 := fun h => hf (by rw [h]; exact Q.zero_mem)
  have : IsDomain B := IsLocalization.Away.isDomain B hf₀
  have : IsIntegrallyClosed B := isIntegrallyClosed_of_etale (MvPolynomial (Fin n) k) B
  let P := Q.map (algebraMap S B)
  have hdis := (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hf
  have : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) B Q ‹_› hdis
  have hP : P.comap (algebraMap S B) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers f) B ‹_› hdis
  have := isIntegrallyClosed_of_isLocalization (Localization.AtPrime P) P.primeCompl
    P.primeCompl_le_nonZeroDivisors
  have H := IsIntegrallyClosed.of_equiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (.powers f) P).symm.toRingEquiv
  let v : PrimeSpectrum S := ⟨P.comap (algebraMap S B), inferInstance⟩
  let q : PrimeSpectrum S := ⟨Q, inferInstance⟩
  let N (p : PrimeSpectrum S) := IsIntegrallyClosed (Localization.AtPrime p.asIdeal)
  have hv : v = q := PrimeSpectrum.ext hP
  exact (congrArg N hv).mp H

/-- A codimension-one test for a finite-stage domain. The depth input supplies
a regular pair in every proper nonzero ideal supported in codimension at least
two. Applying it to the denominator ideal proves integral closure. -/
theorem isIntegrallyClosed_of_heightOne_and_regularPairs
    {R : Type*} [CommRing R] [IsDomain R]
    (h₁ : ∀ Q : PrimeSpectrum R, Q.asIdeal.height = 1 →
      IsIntegrallyClosed (Localization.AtPrime Q.asIdeal))
    (h₂ : ∀ I : Ideal R, I ≠ ⊥ → I ≠ ⊤ →
      (∀ Q : PrimeSpectrum R, Q.asIdeal.height = 1 → ¬ I ≤ Q.asIdeal) →
      ∃ a ∈ I, a ≠ 0 ∧ ∃ b ∈ I, IsSMulRegular (R ⧸ Ideal.span {a}) b) :
    IsIntegrallyClosed R := by
  let F := FractionRing R
  let j := algebraMap R F
  have hj : Function.Injective j := IsFractionRing.injective R F
  apply (isIntegrallyClosed_iff F).mpr
  intro x hx
  let I : Ideal R := (Algebra.linearMap R F).range.comap (LinearMap.toSpanSingleton R F x)
  have hmem (s : R) : s ∈ I ↔ j s * x ∈ Set.range j := by
    change s • x ∈ Set.range j ↔ _
    rw [Algebra.smul_def]
  by_cases ht : I = ⊤
  · have ho : (1 : R) ∈ I := ht ▸ Submodule.mem_top
    simpa [j] using (hmem 1).mp ho
  have hbot : I ≠ ⊥ := by
    obtain ⟨a,b,hb,hx'⟩ := IsFractionRing.div_surjective R x
    have hb₀ : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hb' : j b ≠ 0 := fun h => hb₀ (hj (h.trans (map_zero j).symm))
    change j a / j b = x at hx'
    have hbi : b ∈ I := (hmem b).mpr ⟨a, by rw [← hx', mul_div_cancel₀ _ hb']⟩
    exact fun heq => hb₀ (Ideal.mem_bot.mp (heq ▸ hbi))
  have hheight (Q : PrimeSpectrum R) (hQ : Q.asIdeal.height = 1) : ¬ I ≤ Q.asIdeal := by
    intro hIQ
    let M := Q.asIdeal.primeCompl
    let U := Localization.subalgebra F M Q.asIdeal.primeCompl_le_nonZeroDivisors
    have := h₁ Q hQ
    have : IsIntegrallyClosed U :=
      IsIntegrallyClosed.of_equiv (IsLocalization.algEquiv M (Localization.AtPrime Q.asIdeal) U).toRingEquiv
    obtain ⟨u, hu⟩ := (isIntegrallyClosed_iff F).mp this (hx.tower_top (A := U))
    have hxu : x ∈ U := hu ▸ u.property
    obtain ⟨a,s,hs,hx'⟩ := hxu
    apply hs
    apply hIQ
    exact (hmem s).mpr ⟨a, by simpa [j, mul_comm] using
      (IsLocalization.eq_mk'_iff_mul_eq.mp hx').symm⟩
  obtain ⟨a,ha,ha₀,b,hb,hreg⟩ := h₂ I hbot ht hheight
  obtain ⟨u, hu⟩ := (hmem a).mp ha
  obtain ⟨v, hv⟩ := (hmem b).mp hb
  have heq : b * u = a * v := hj (by simp only [map_mul, hu, hv]; ring)
  let J : Ideal R := Ideal.span {a}
  have hz : b • (Ideal.Quotient.mk J u) = 0 := by
    rw [Algebra.smul_def]
    change Ideal.Quotient.mk J b * Ideal.Quotient.mk J u = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, heq]
    exact J.mul_mem_right v (Ideal.subset_span (Set.mem_singleton a))
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (hreg.right_eq_zero_of_smul hz))
  refine ⟨w, ?_⟩
  apply mul_left_cancel₀ (show j a ≠ 0 from fun h => ha₀ (hj (h.trans (map_zero j).symm)))
  rw [← hu, hw, map_mul]

/-- The codimension-two depth input holds for integral flat domains over a
Noetherian UFD. Avoiding height-one primes of the stage produces a pair of
relatively prime elements in the contraction of the ideal. Flatness carries
the resulting regular sequence to the stage. -/
theorem isIntegrallyClosed_of_integral_flat_over_ufd
    (R S : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S] [Module.Flat R S]
    (h₁ : ∀ Q : PrimeSpectrum S, Q.asIdeal.height = 1 →
      IsIntegrallyClosed (Localization.AtPrime Q.asIdeal)) : IsIntegrallyClosed S := by
  classical
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)
  apply isIntegrallyClosed_of_heightOne_and_regularPairs h₁
  intro I hI _ havoid
  let J := I.under R
  have hJ : J ≠ ⊥ := Ideal.under_ne_bot R hI
  obtain ⟨a, ha, ha₀⟩ := (Submodule.ne_bot_iff _).mp hJ
  let Ps := (UniqueFactorizationMonoid.normalizedFactors a).toFinset
  let P (p : R) := Ideal.span ({p} : Set R)
  have hp (p : R) (hp : p ∈ Ps) : Prime p :=
    UniqueFactorizationMonoid.prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hav (p : R) (hp' : p ∈ Ps) : ¬ J ≤ P p := by
    intro hJP
    have hp₁ := hp p hp'
    have : (P p).IsPrime := (Ideal.span_singleton_prime hp₁.ne_zero).mpr hp₁
    obtain ⟨Q, hIQ, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (P p) I hJP
    let q : PrimeSpectrum S := ⟨Q, hQ⟩
    let φ := PrimeSpectrum.comap (algebraMap R S)
    have hφ : StrictMono φ := fun u v h => Ideal.IsIntegral.under_lt_under (R := R) (I := u.asIdeal)
      (J := v.asIdeal) h
    have hle : q.asIdeal.height ≤ (φ q).asIdeal.height := by
      rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
      exact Order.height_le_height_apply_of_strictMono _ hφ q
    change Q.height ≤ (Q.under R).height at hle
    rw [hQp] at hle
    have hle₁ := hle.trans (Ideal.height_span_singleton_le_one hp₁.not_isUnit)
    rcases Order.le_one_iff.mp hle₁ with hz | h1
    · exact hI (le_bot_iff.mp (hIQ.trans (Ideal.height_eq_zero_iff_eq_bot.mp hz).le))
    · exact havoid q h1 hIQ
  have hn : ¬ (J : Set R) ⊆ ⋃ p ∈ Ps, (P p : Set R) := by
    intro hJ'
    obtain ⟨p, hp', h⟩ := (Ideal.subset_union_prime (0 : R) 0
      (fun i hi _ _ => (Ideal.span_singleton_prime (hp i hi).ne_zero).mpr (hp i hi))).mp hJ'
    exact hav p hp' h
  obtain ⟨b,hb,hb'⟩ := Set.not_subset.mp hn
  have hrel : IsRelPrime a b := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors ha₀).mpr
    intro p hpa hpb hp₀
    obtain ⟨q,hq,he⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      ha₀ hp₀.irreducible hpa
    apply hb'
    exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hq)
      (Ideal.mem_span_singleton.mpr (he.dvd_iff_dvd_left.mp hpb))
  have hreg : IsSMulRegular (R ⧸ Ideal.span {a}) b := by
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
    intro x hx
    exact Ideal.mem_span_singleton.mpr (hrel.dvd_of_dvd_mul_left (Ideal.mem_span_singleton.mp hx))
  have e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (Ideal.span {a})
  have hreg' := (hreg.lTensor S).of_injective (e.toLinearEquiv.restrictScalars R)
    (e.toLinearEquiv.restrictScalars R).injective
  have hj := FaithfulSMul.algebraMap_injective R S
  refine ⟨_, ha, (map_ne_zero_iff _ hj).mpr ha₀, _, hb, ?_⟩
  apply (isSMulRegular_algebraMap_iff S).mpr
  let reg (H : Ideal S) := IsSMulRegular (S ⧸ H) b
  have he : (Ideal.span {a}).map (algebraMap R S) = Ideal.span {algebraMap R S a} := by
    rw [Ideal.map_span, Set.image_singleton]
  exact (congrArg reg he).mp hreg'

/-- For a finite flat domain over the polynomial seed of any dimension,
smoothness at the height-one points suffices for normality. -/
theorem isIntegrallyClosed_of_polynomial_stage_of_smooth_heightOne
    (r : ℕ) (S : Type*) [CommRing S] [IsDomain S] [Algebra k S] [Algebra.FinitePresentation k S]
    [Algebra (MvPolynomial (Fin r) k) S] [Module.Finite (MvPolynomial (Fin r) k) S]
    [Module.Flat (MvPolynomial (Fin r) k) S]
    (h : ∀ Q : PrimeSpectrum S, Q.asIdeal.height = 1 → Algebra.IsSmoothAt k Q.asIdeal) :
    IsIntegrallyClosed S := by
  apply isIntegrallyClosed_of_integral_flat_over_ufd (MvPolynomial (Fin r) k) S
  intro Q hQ
  have := h Q hQ
  exact isIntegrallyClosed_atPrime_of_isSmoothAt (k := k) Q.asIdeal

/-- A mixed stage over the polynomial seed has the prescribed dimension and
is a normal domain once its generic fibre is integral and its height-one
points are smooth. The criterion applies over each test field. -/
theorem normalDomain_and_dimension_of_polynomial_stage
    (r : ℕ) (S : Type*) [CommRing S] [Algebra k S] [Algebra.FinitePresentation k S]
    [Algebra (MvPolynomial (Fin r) k) S] [Module.Finite (MvPolynomial (Fin r) k) S]
    [Module.Flat (MvPolynomial (Fin r) k) S]
    (hd : IsDomain (FractionRing (MvPolynomial (Fin r) k) ⊗[MvPolynomial (Fin r) k] S))
    (h₁ : ∀ Q : PrimeSpectrum S, Q.asIdeal.height = 1 → Algebra.IsSmoothAt k Q.asIdeal) :
    IsDomain S ∧ IsIntegrallyClosed S ∧ ringKrullDim S = r := by
  let P := MvPolynomial (Fin r) k
  have := (isDomain_iff_genericFibre P S).mpr hd
  exact ⟨this, isIntegrallyClosed_of_polynomial_stage_of_smooth_heightOne r S h₁,
    ringKrullDim_of_mvPolynomial_seed r k S (algebraMap P S)
      (FaithfulSMul.algebraMap_injective P S) Algebra.IsIntegral.isIntegral⟩

end MixedNormality
end HereditaryAtomicity.PrimeCounterexample

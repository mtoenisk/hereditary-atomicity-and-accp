import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Finsupp.PWO
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Localization

/-!
# Generic flatness and regular elements on fibres

Over a domain, a finite-type algebra becomes flat after inverting one nonzero
base element. The proof selects finitely many actual relations via Dickson's
lemma, inverts their leading coefficients, and splits the polynomial quotient
by multivariate division. Applying this to a divisor quotient makes its
equation regular on every fibre over a dense open, including after field
extension. This allows an integral principal chart to detect integrality of an
entire affine fibre in the affine slicing argument.
-/

namespace HereditaryAtomicity.AffinePerfection

open scoped TensorProduct

/-- A regular element with flat quotient stays regular in every fibre and after
every further base change. -/
theorem isLeftRegular_tensor_of_flat_quotient {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (h : B) (hr : IsLeftRegular h)
    [Module.Flat A (B ⧸ Ideal.span {h})] (E : Type*) [CommRing E] [Algebra A E] :
    IsLeftRegular ((1 : E) ⊗ₜ[A] h) := by
  let π := (Ideal.Quotient.mkₐ A (Ideal.span {h})).toLinearMap
  let g := LinearMap.mulLeft A h
  have hex : Function.Exact g π := by
    intro b
    change (Ideal.Quotient.mk _ b = 0) ↔ ∃ c, h * c = b
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact exists_congr fun _ ↦ eq_comm
  have hinj := LinearMap.lTensor_injective_of_exact_of_flat π Ideal.Quotient.mk_surjective
    g hr hex E
  have hm (z : E ⊗[A] B) : (g.lTensor E) z = ((1 : E) ⊗ₜ[A] h) * z := by
    induction z using TensorProduct.inductionOn with
    | tmul e b => simp [g, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp [map_add, mul_add, hx, hy]
  intro x y heq
  apply hinj
  simpa only [hm] using heq

open MvPolynomial

set_option maxHeartbeats 700000 in
/-- If the leading monomials of relations are covered by a family with invertible
leading coefficients, the polynomial quotient is a direct summand over its coefficient ring. -/
theorem flat_quotient_of_leading_degrees {R σ ι : Type*} [CommRing R]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ R)) (b : ι → MvPolynomial σ R)
    (hb : ∀ i, b i ∈ I) (hu : ∀ i, IsUnit (m.leadingCoeff (b i)))
    (hcover : ∀ f ∈ I, f ≠ 0 → ∃ i, m.degree (b i) ≤ m.degree f) :
    Module.Flat R (MvPolynomial σ R ⧸ I) := by
  classical
  let S : Submodule R (MvPolynomial σ R) :=
    { carrier := {f | ∀ d i, m.degree (b i) ≤ d → f.coeff d = 0}
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := by
        intro f g hf hg d i hd
        simp [hf d i hd, hg d i hd]
      smul_mem' := by
        intro c f hf d i hd
        simp [hf d i hd] }
  let π := (Ideal.Quotient.mkₐ R I).toLinearMap
  let q : S →ₗ[R] MvPolynomial σ R ⧸ I := π.comp S.subtype
  have hq : Function.Bijective q := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro f hf
      apply Subtype.ext
      by_contra! hne
      have hi : (f : MvPolynomial σ R) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hf
      obtain ⟨i, hdeg⟩ := hcover f hi hne
      exact (m.leadingCoeff_ne_zero_iff.mpr hne) (f.prop _ i hdeg)
    · intro z
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨g, r, he, _, hstd⟩ := m.div hu f
      have hg : Finsupp.linearCombination _ b g ∈ I := by
        exact I.sum_mem (fun i _ ↦ I.mul_mem_left (g i) (hb i))
      refine ⟨⟨r, fun d i hd ↦ ?_⟩, ?_⟩
      · by_contra! hne
        exact hstd d (mem_support_iff.mpr hne) i hd
      · change Ideal.Quotient.mk I r = Ideal.Quotient.mk I f
        rw [he, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hg, zero_add]
  let e := LinearEquiv.ofBijective q hq
  apply Module.Flat.of_retract (S.subtype.comp e.symm.toLinearMap) π
  ext z
  exact e.apply_symm_apply z

/-- Dickson's lemma permits finitely many actual relations to witness all leading
degrees of the ideal. Over a domain their leading coefficients can be inverted at once. -/
private theorem exists_finite_leading_relations {R σ : Type*} [CommRing R] [Finite σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ R)) :
    ∃ s : Finset (MvPolynomial σ R), (∀ b ∈ s, b ∈ I ∧ b ≠ 0) ∧
      ∀ f ∈ I, f ≠ 0 → ∃ b ∈ s, m.degree b ≤ m.degree f := by
  classical
  let P (d : σ →₀ ℕ) := ∃ b ∈ I, b ≠ 0 ∧ m.degree b = d
  let t := (WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain P)).toFinset
  have ht (i : t) : Minimal P i.1 :=
    (Set.Finite.mem_toFinset (WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain P))).mp i.2
  choose b hb hn he using fun i : t ↦ (ht i).1
  refine ⟨Finset.univ.image b, ?_, ?_⟩
  · intro b' hb'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb'
    exact ⟨hb i, hn i⟩
  · intro f hf hne
    obtain ⟨d, hd, hm⟩ := exists_minimal_le_of_wellFoundedLT P (m.degree f) ⟨f, hf, hne, rfl⟩
    let i : t := ⟨d, by simpa [t] using hm⟩
    exact ⟨b i, Finset.mem_image_of_mem _ (Finset.mem_univ i), (he i).symm ▸ hd⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial

set_option maxHeartbeats 700000 in
/-- Generic flatness of an arbitrary quotient of a polynomial ring in finitely
many variables over a domain, on a single basic open of the coefficient ring. -/
theorem exists_flat_polynomial_quotient_away {R σ : Type*} [CommRing R] [IsDomain R] [Finite σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ R)) :
    ∃ a : R, a ≠ 0 ∧ Module.Flat (Localization.Away a)
      (MvPolynomial σ (Localization.Away a) ⧸
        I.map (MvPolynomial.map (algebraMap R (Localization.Away a)))) := by
  classical
  obtain ⟨s, hmem, hcov⟩ := exists_finite_leading_relations m I
  let a := ∏ f ∈ s, m.leadingCoeff f
  have ha : a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun f hf ↦ m.leadingCoeff_ne_zero_iff.mpr (hmem f hf).2
  refine ⟨a, ha, ?_⟩
  let R' := Localization.Away a
  let φ := algebraMap R R'
  have hi : Function.Injective φ :=
    IsLocalization.injective R' (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr ha))
  have hdeg (f : MvPolynomial σ R) : m.degree (map φ f) = m.degree f := by
    simp [MonomialOrder.degree, support_map_of_injective f hi]
  have hlc (f : MvPolynomial σ R) : m.leadingCoeff (map φ f) = φ (m.leadingCoeff f) := by
    simp [MonomialOrder.leadingCoeff, hdeg, coeff_map]
  let J := I.map (MvPolynomial.map φ)
  apply flat_quotient_of_leading_degrees m J (fun f : s ↦ map φ f.val)
  · exact fun f ↦ Ideal.mem_map_of_mem _ (hmem _ f.2).1
  · intro f
    rw [hlc]
    exact IsLocalization.Away.isUnit_of_dvd a (Finset.dvd_prod_of_mem _ f.2)
  · intro f hf hne
    let M := (Submonoid.powers a).map (C (σ := σ))
    obtain ⟨⟨⟨g, hg⟩, ⟨_, t, ht, rfl⟩⟩, e⟩ :=
      (IsLocalization.mem_map_algebraMap_iff M (MvPolynomial σ R')).mp hf
    change f * map φ (C t) = map φ g at e
    rw [map_C, mul_comm, ← MvPolynomial.smul_eq_C_mul] at e
    have hu : IsUnit (φ t) := IsLocalization.map_units R' (⟨t, ht⟩ : Submonoid.powers a)
    have hgf : m.degree g = m.degree f := by
      rw [← hdeg g, ← e, m.degree_smul_of_isRegular hu.isRegular]
    have hgne : g ≠ 0 := by
      intro hg0
      rw [hg0, map_zero] at e
      exact hne (hu.smul_eq_zero.mp e)
    obtain ⟨b, hb, hd⟩ := hcov g hg hgne
    exact ⟨⟨b, hb⟩, (hdeg b) ▸ hgf ▸ hd⟩

/-- A finite-type algebra over any domain becomes flat after restriction to a
nonempty principal open. No finiteness as a module over the parameter ring is required. -/
theorem exists_flat_baseChange_away {R : Type*} [CommRing R] [IsDomain R]
    (B : Type*) [CommRing B] [Algebra R B] [Algebra.FiniteType R B] :
    ∃ a : R, a ≠ 0 ∧ Module.Flat (Localization.Away a) ((Localization.Away a) ⊗[R] B) := by
  classical
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R B)
  let P := MvPolynomial (Fin n) R
  let I := RingHom.ker f.toRingHom
  obtain ⟨a, ha, hflat⟩ := exists_flat_polynomial_quotient_away MonomialOrder.lex I
  refine ⟨a, ha, ?_⟩
  let S := Localization.Away a
  let J := I.map (MvPolynomial.map (algebraMap R S))
  let i : P →ₐ[R] S ⊗[R] P := Algebra.TensorProduct.includeRight
  let e : S ⊗[R] P ≃ₐ[S] MvPolynomial (Fin n) S := algebraTensorAlgEquiv R S
  have he : J = (I.map i.toRingHom).map e.toRingEquiv.toRingHom := by
    rw [Ideal.map_map]
    apply congrArg (fun g ↦ I.map g)
    apply RingHom.ext
    intro p
    change map (algebraMap R S) p = (algebraTensorAlgEquiv R S) (1 ⊗ₜ[R] p)
    simp
  let eq₁ : S ⊗[R] (P ⧸ I) ≃ₐ[S] S ⊗[R] B :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) (Ideal.quotientKerAlgEquivOfSurjective hf)
  let eq₂ : S ⊗[R] (P ⧸ I) ≃ₐ[S] (MvPolynomial (Fin n) S ⧸ J) :=
    (Algebra.TensorProduct.tensorQuotientEquiv S P S I).trans
      (Ideal.quotientEquivAlg _ _ e he)
  exact (Module.Flat.equiv_iff (eq₁.symm.trans eq₂).toLinearEquiv).mpr hflat

/-- A regular element in a finite-type algebra remains regular in every fibre above
a nonempty principal open, including after arbitrary residue-field extension. -/
theorem exists_principalOpen_isLeftRegular_fibers {R B : Type*} [CommRing R] [IsDomain R]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B] (h : B) (hh : IsLeftRegular h) :
    ∃ a : R, a ≠ 0 ∧ ∀ {E : Type*} [CommRing E] [Algebra R E], IsUnit (algebraMap R E a) →
      IsLeftRegular ((1 : E) ⊗ₜ[R] h) := by
  let I : Ideal B := Ideal.span {h}
  obtain ⟨a, ha, hflat⟩ := exists_flat_baseChange_away (R := R) (B ⧸ I)
  refine ⟨a, ha, ?_⟩
  let S := Localization.Away a
  let C' := S ⊗[R] B
  let h' : C' := (1 : S) ⊗ₜ[R] h
  let inc : B →ₐ[R] C' := Algebra.TensorProduct.includeRight
  have he : I.map inc.toRingHom = Ideal.span {h'} := by
    rw [show I = Ideal.span {h} from rfl, Ideal.map_span, Set.image_singleton]
    rfl
  have : Module.Flat S (C' ⧸ Ideal.span {h'}) := by
    rw [← he]
    exact (Module.Flat.equiv_iff
      (Algebra.TensorProduct.tensorQuotientEquiv (R := R) S B S I).toLinearEquiv).mp hflat
  have : Module.Flat R S := IsLocalization.flat S (.powers a)
  have hreg : IsLeftRegular h' := by
    change Function.Injective (Algebra.lmul S C' h')
    rw [show Algebra.lmul S C' h' = (Algebra.lmul R B h).baseChange S from (Algebra.baseChange_lmul h).symm]
    exact Module.Flat.lTensor_preserves_injective_linearMap (Algebra.lmul R B h) hh
  intro E _ _ hu
  let ψ := IsLocalization.Away.lift (S := S) (g := algebraMap R E) a hu
  let : Algebra S E := ψ.toAlgebra
  have : IsScalarTower R S E :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp (S := S) a hu).symm
  have hr := isLeftRegular_tensor_of_flat_quotient (A := S) h' hreg E
  let e := Algebra.TensorProduct.cancelBaseChange R S E E B
  have em : e ((1 : E) ⊗ₜ[S] h') = 1 ⊗ₜ[R] h := by simp [e, h']
  intro x y hxy
  apply e.symm.injective
  apply hr
  apply e.injective
  change e (((1 : E) ⊗ₜ[S] h') * e.symm x) = e (((1 : E) ⊗ₜ[S] h') * e.symm y)
  simpa only [map_mul, em, AlgEquiv.apply_symm_apply] using hxy

/-- Above a dense principal open, an integral chart obtained by inverting a regular
function suffices to prove that the entire fibre is integral. -/
theorem exists_principalOpen_isDomain_of_isDomain_chart {R B : Type*}
    [CommRing R] [IsDomain R] [CommRing B] [Algebra R B] [Algebra.FiniteType R B]
    (h : B) (hh : IsLeftRegular h) :
    ∃ a : R, a ≠ 0 ∧ ∀ {E : Type*} [CommRing E] [Algebra R E], IsUnit (algebraMap R E a) →
      IsDomain (Localization.Away ((1 : E) ⊗ₜ[R] h)) → IsDomain (E ⊗[R] B) := by
  obtain ⟨a, ha, hr⟩ := exists_principalOpen_isLeftRegular_fibers (R := R) h hh
  refine ⟨a, ha, fun {E} _ _ hu hloc ↦ ?_⟩
  let d : E ⊗[R] B := 1 ⊗ₜ[R] h
  have hd : d ∈ nonZeroDivisors (E ⊗[R] B) :=
    isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp (hr hu))
  apply Function.Injective.isDomain (algebraMap (E ⊗[R] B) (Localization.Away d))
  exact IsLocalization.injective (Localization.Away d) (Submonoid.powers_le.mpr hd)

end HereditaryAtomicity.AffinePerfection

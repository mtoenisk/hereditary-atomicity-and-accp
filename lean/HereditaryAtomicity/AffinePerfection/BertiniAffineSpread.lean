import HereditaryAtomicity.AffinePerfection.BertiniBirational
import HereditaryAtomicity.AffinePerfection.BertiniHypersurface
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Geometric integrality on an affine family

An absolutely irreducible affine hypersurface chart in the generic fibre of an
affine algebra of finite type over a domain gives a nonempty open where all
fibres are integral, including after arbitrary residue-field extensions.
-/

namespace HereditaryAtomicity.AffinePerfection

open scoped TensorProduct
open MvPolynomial

/-- Coordinate algebra of an affine hypersurface over its parameter ring. -/
abbrev hypersurfaceAlgebra {R σ : Type*} [CommRing R] (f : MvPolynomial σ R) :=
  MvPolynomial σ R ⧸ Ideal.span {f}

/-- Scalar extension of an affine hypersurface maps the coefficients of its equation. -/
noncomputable def hypersurfaceBaseChange {R E σ : Type*} [CommRing R] [CommRing E]
    [Algebra R E] (f : MvPolynomial σ R) :
    E ⊗[R] hypersurfaceAlgebra f ≃ₐ[E] hypersurfaceAlgebra (map (algebraMap R E) f) := by
  let P := MvPolynomial σ R
  let I : Ideal P := Ideal.span {f}
  let J : Ideal (MvPolynomial σ E) := Ideal.span {map (algebraMap R E) f}
  let i : P →ₐ[R] E ⊗[R] P := Algebra.TensorProduct.includeRight
  let e : E ⊗[R] P ≃ₐ[E] MvPolynomial σ E := algebraTensorAlgEquiv R E
  have hJ : J = (I.map i.toRingHom).map e.toRingEquiv.toRingHom := by
    rw [Ideal.map_map, show I = Ideal.span {f} by rfl, Ideal.map_span, Set.image_singleton]
    change J = Ideal.span {(algebraTensorAlgEquiv R E) ((1 : E) ⊗ₜ[R] f)}
    simp [J]
  exact (Algebra.TensorProduct.tensorQuotientEquiv (R := R) E P E I).trans
    (Ideal.quotientEquivAlg _ _ e hJ)

private theorem exists_principalOpen_domain_of_integral_chart
    {R F B H : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B]
    [CommRing H] [Algebra R H] [Algebra.FiniteType R H]
    (h : B) (g : H) (hh : IsLeftRegular ((1 : F) ⊗ₜ[R] h))
    (hg : IsLeftRegular ((1 : F) ⊗ₜ[R] g))
    (e : Localization.Away ((1 : F) ⊗ₜ[R] h) ≃ₐ[F] Localization.Away ((1 : F) ⊗ₜ[R] g)) :
    ∃ a : R, a ≠ 0 ∧ ∀ {E : Type*} [Field E] [Algebra R E], algebraMap R E a ≠ 0 →
      IsDomain (E ⊗[R] H) → IsDomain (E ⊗[R] B) := by
  have : Algebra.FiniteType R (Localization.Away h) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType R B) inferInstance
  have : Algebra.FiniteType R (Localization.Away g) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType R H) inferInstance
  let iF := IsLocalization.Away.tensorProductEquivTMulRight R F h (Localization.Away h)
  let jF := IsLocalization.Away.tensorProductEquivTMulRight R F g (Localization.Away g)
  obtain ⟨a₁, h₁, einf⟩ := exists_principalOpen_isomorphic_fibers (iF.trans (e.trans jF.symm))
  obtain ⟨a₂, h₂, regB⟩ := exists_principalOpen_isLeftRegular_of_generic_fiber h hh
  obtain ⟨a₃, h₃, regH⟩ := exists_principalOpen_isLeftRegular_of_generic_fiber g hg
  refine ⟨a₁ * a₂ * a₃, mul_ne_zero (mul_ne_zero h₁ h₂) h₃, fun {E} _ _ ha hdom ↦ ?_⟩
  simp only [map_mul, mul_ne_zero_iff] at ha
  obtain ⟨eE⟩ := einf (E := E) (isUnit_iff_ne_zero.mpr ha.1.1)
  let iE := IsLocalization.Away.tensorProductEquivTMulRight R E h (Localization.Away h)
  let jE := IsLocalization.Away.tensorProductEquivTMulRight R E g (Localization.Away g)
  let e₀ := iE.symm.trans (eE.trans jE)
  have hgn : (1 : E) ⊗ₜ[R] g ∈ nonZeroDivisors (E ⊗[R] H) :=
    isRegular_iff_mem_nonZeroDivisors.mp <| isLeftRegular_iff_isRegular.mp <|
      regH (isUnit_iff_ne_zero.mpr ha.2)
  have : IsDomain (Localization.Away ((1 : E) ⊗ₜ[R] g)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ (Submonoid.powers_le.mpr hgn)
  have : IsDomain (Localization.Away ((1 : E) ⊗ₜ[R] h)) := e₀.injective.isDomain _
  have hhn : (1 : E) ⊗ₜ[R] h ∈ nonZeroDivisors (E ⊗[R] B) :=
    isRegular_iff_mem_nonZeroDivisors.mp <| isLeftRegular_iff_isRegular.mp <|
      regB (isUnit_iff_ne_zero.mpr ha.1.2)
  apply Function.Injective.isDomain (algebraMap (E ⊗[R] B) (Localization.Away ((1 : E) ⊗ₜ[R] h)))
  exact IsLocalization.injective _ (Submonoid.powers_le.mpr hhn)

/-- A dense hypersurface chart on the generic fibre spreads integral fibres over
every field point of a nonempty principal open. -/
theorem exists_principalOpen_isDomain_of_hypersurface_chart
    {R F Ω B σ : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] [Algebra F Ω] [IsScalarTower R F Ω]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B] [Finite σ]
    (f : MvPolynomial σ R) (hf : Irreducible (map (algebraMap R Ω) f))
    (h : B) (g : hypersurfaceAlgebra f) (hh : IsLeftRegular ((1 : F) ⊗ₜ[R] h))
    (hg : IsLeftRegular ((1 : F) ⊗ₜ[R] g))
    (e : Localization.Away ((1 : F) ⊗ₜ[R] h) ≃ₐ[F] Localization.Away ((1 : F) ⊗ₜ[R] g)) :
    ∃ a : R, a ≠ 0 ∧ ∀ {E : Type*} [Field E] [Algebra R E], algebraMap R E a ≠ 0 →
      IsDomain (E ⊗[R] B) := by
  obtain ⟨a, ha, hchart⟩ := exists_principalOpen_domain_of_integral_chart h g hh hg e
  obtain ⟨b, hb, hsp⟩ := exists_principalOpen_irreducible_hypersurface (F := F) f hf
  refine ⟨a * b, mul_ne_zero ha hb, fun {E} _ _ hab ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hab
  apply hchart hab.1
  have : (Ideal.span {map (algebraMap R E) f}).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime (hsp (algebraMap R E) hab.2).prime
  exact (hypersurfaceBaseChange (E := E) f).injective.isDomain _

private theorem exists_associated_generic_numerator
    {R F B : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing B] [Algebra R B] (h : F ⊗[R] B) :
    ∃ b : B, Associated h ((1 : F) ⊗ₜ[R] b) := by
  obtain ⟨⟨b, t⟩, ht⟩ := IsLocalizedModule.surj (nonZeroDivisors R) (TensorProduct.mk R F B 1) h
  have hn : t.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp t.2
  have hu : IsUnit (algebraMap R F t.1) :=
    isUnit_iff_ne_zero.mpr <| fun hz ↦ hn (IsFractionRing.injective R F (hz.trans (map_zero _).symm))
  have hu' : IsUnit (algebraMap R (F ⊗[R] B) t.1) := by
    rw [IsScalarTower.algebraMap_apply R F (F ⊗[R] B)]
    exact hu.map _
  refine ⟨b, hu'.unit, ?_⟩
  rw [hu'.unit_spec, mul_comm, ← Algebra.smul_def]
  exact ht

private noncomputable def associatedAwayEquiv {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {x y : A} (h : Associated x y) : Localization.Away x ≃ₐ[K] Localization.Away y := by
  have : IsLocalization.Away x (Localization.Away y) :=
    (IsLocalization.Away.iff_of_associated h).mpr inferInstance
  exact (IsLocalization.algEquiv (.powers x) _ _).restrictScalars K

private theorem IsLeftRegular.of_associated_right {A : Type*} [CommMonoid A] {x y : A}
    (hr : IsLeftRegular x) (h : Associated x y) : IsLeftRegular y := by
  obtain ⟨u, rfl⟩ := h
  exact hr.mul u.isRegular.left

/-- The functions defining the charts may be chosen directly on the generic fibres.
Clearing their scalar denominators does not change either generic open. -/
theorem exists_principalOpen_isDomain_of_generic_hypersurface_chart
    {R F Ω B σ : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] [Algebra F Ω] [IsScalarTower R F Ω]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B] [Finite σ]
    (f : MvPolynomial σ R) (hf : Irreducible (map (algebraMap R Ω) f))
    (h : F ⊗[R] B) (g : F ⊗[R] hypersurfaceAlgebra f) (hh : IsLeftRegular h) (hg : IsLeftRegular g)
    (e : Localization.Away h ≃ₐ[F] Localization.Away g) :
    ∃ a : R, a ≠ 0 ∧ ∀ {E : Type*} [Field E] [Algebra R E], algebraMap R E a ≠ 0 →
      IsDomain (E ⊗[R] B) := by
  obtain ⟨b, hb⟩ := exists_associated_generic_numerator h
  obtain ⟨c, hc⟩ := exists_associated_generic_numerator g
  exact exists_principalOpen_isDomain_of_hypersurface_chart f hf b c
    (IsLeftRegular.of_associated_right hh hb) (IsLeftRegular.of_associated_right hg hc)
    ((associatedAwayEquiv hb).symm.trans (e.trans (associatedAwayEquiv hc)))

/-- It is enough to give the hypersurface polynomial and both chart equations over
the fraction field of the parameter ring. Its geometric generic irreducibility
then makes every field-valued fibre on one principal open geometrically integral. -/
theorem exists_principalOpen_isDomain_of_fraction_field_hypersurface
    {R F Ω B σ : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [CommRing B] [Algebra R B] [Algebra.FiniteType R B]
    [Finite σ] (f : MvPolynomial σ F) (hf : Irreducible (map (algebraMap F Ω) f))
    (h : F ⊗[R] B) (g : hypersurfaceAlgebra f) (hh : IsLeftRegular h) (hg : IsLeftRegular g)
    (e : Localization.Away h ≃ₐ[F] Localization.Away g) :
    ∃ a : R, a ≠ 0 ∧ ∀ {E : Type*} [Field E] [Algebra R E], algebraMap R E a ≠ 0 →
      IsDomain (E ⊗[R] B) := by
  let : Algebra R Ω := ((algebraMap F Ω).comp (algebraMap R F)).toAlgebra
  have : IsScalarTower R F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let ep : F ⊗[R] MvPolynomial σ R ≃ₐ[F] MvPolynomial σ F := algebraTensorAlgEquiv R F
  obtain ⟨q, hq⟩ := exists_associated_generic_numerator (ep.symm f)
  have hfq : Associated f (map (algebraMap R F) q) := by
    simpa [ep] using hq.map ep.toAlgHom.toMonoidHom
  have hqΩ : Irreducible (map (algebraMap R Ω) q) := by
    have ha := hfq.map (map (σ := σ) (algebraMap F Ω))
    simpa [map_map, IsScalarTower.algebraMap_eq R F Ω] using ha.irreducible hf
  let H := hypersurfaceAlgebra q
  let eqH : F ⊗[R] H ≃ₐ[F] hypersurfaceAlgebra f :=
    (hypersurfaceBaseChange (E := F) q).trans <|
      Ideal.quotientEquivAlgOfEq F (Ideal.span_singleton_eq_span_singleton.mpr hfq.symm)
  let g' := eqH.symm g
  have hg' : IsLeftRegular g' := by
    intro x y hz
    apply eqH.injective
    apply hg
    change g * eqH x = g * eqH y
    change g' * x = g' * y at hz
    simpa [g'] using congrArg eqH hz
  let e' : Localization.Away g' ≃ₐ[F] Localization.Away g :=
    IsLocalization.algEquivOfAlgEquiv (A := F) (R := F ⊗[R] H) (P := hypersurfaceAlgebra f)
      (M := .powers g') (T := .powers g) (Localization.Away g') (Localization.Away g) eqH
      (by simp [Submonoid.map_powers, g'])
  exact exists_principalOpen_isDomain_of_generic_hypersurface_chart q hqΩ h g' hh hg' (e.trans e'.symm)

end HereditaryAtomicity.AffinePerfection

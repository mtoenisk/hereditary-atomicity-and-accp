import HereditaryAtomicity.AffinePerfection.MarkedRegularity
import HereditaryAtomicity.AffinePerfection.PolynomialTangentJacobian
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# A common regular open for the marks

The generic point of a finite-type domain over a perfect field is formally
smooth. On a principal neighborhood it admits a standard smooth presentation.
Its Jacobian minor gives independent tangent equations at every rational point,
so the complete-intersection criterion proves regularity of the actual local
rings at every mark on the open.
-/

open Module MvPolynomial

namespace HereditaryAtomicity.AffinePerfection

/-- A dense standard smooth principal chart of a finite-type domain over a perfect field. -/
theorem exists_principal_standard_smooth_open (k A : Type*) [Field k] [PerfectField k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ a : A, a ≠ 0 ∧ Algebra.IsStandardSmooth k (Localization.Away a) := by
  let B := Localization.AtPrime (⊥ : Ideal A)
  let : IsFractionRing A B := by
    rw [IsFractionRing, ← Ideal.primeCompl_bot]
    infer_instance
  let : Field B := IsFractionRing.toField A
  let : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let : Algebra.EssFiniteType k B := Algebra.EssFiniteType.comp k A B
  let : Algebra.IsSmoothAt k (⊥ : Ideal A) := Algebra.FormallySmooth.of_perfectField
  simpa only [Submodule.mem_bot] using
    Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k (⊥ : Ideal A)

/-- The affine coordinate differences generate the vanishing ideal of a rational point. -/
theorem span_coordinate_differences_eq_point {k σ : Type*} [Field k]
    (x : MvPolynomial σ k →ₐ[k] k) :
    Ideal.span (Set.range (fun i : σ => X i - C (x (X i)))) = RingHom.ker x.toRingHom := by
  let I := Ideal.span (Set.range (fun i : σ => X i - C (x (X i))))
  let q := Ideal.Quotient.mkₐ k I
  have heq : q = (Algebra.ofId k _).comp x := by
    apply MvPolynomial.algHom_ext
    intro i
    change Ideal.Quotient.mk I (X i) = Ideal.Quotient.mk I (C _)
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change x (X i - C (x (X i))) = 0
    simp
  · intro f hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q f = 0
    rw [heq]
    change algebraMap k (MvPolynomial σ k ⧸ I) (x f) = 0
    rw [show x f = 0 from hf, map_zero]

/-- At every rational affine point, the tangent coordinates given by the
coordinate differentials form a basis. -/
theorem finrank_polynomial_point_tangent {k σ : Type*} [Field k] [Fintype σ]
    (x : MvPolynomial σ k →ₐ[k] k) : finrank k (Dual k (RingHom.ker x.toRingHom).Cotangent) =
      Fintype.card σ := by
  classical
  let M := RingHom.ker x.toRingHom
  let f (i : σ) : MvPolynomial σ k := X i - C (x (X i))
  let I := Ideal.span (Set.range f)
  have hf (i) : f i ∈ M := by change x (X i - C (x (X i))) = 0; simp
  let Q := polynomialTangentEvaluation x f hf
  have hs : Function.Surjective Q := by
    apply polynomial_tangent_map_surjective_of_jacobian_det x f hf id
    have hJ : (Matrix.of fun i j => x (pderiv i (f j))) = (1 : Matrix σ σ k) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [f]
      · simp [f, hij]
    simp [hJ]
  have hinj : Function.Injective Q := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro δ hδ
    have hr : δ ∈ (closedTangentMap I M).range := by
      rw [mem_range_closedTangentMap_span x f hf]
      exact fun i => congrFun (show Q δ = 0 from hδ) i
    obtain ⟨η, rfl⟩ := hr
    let N := M.map (Ideal.Quotient.mk I)
    have hN : N = ⊥ := Ideal.map_mk_eq_bot_of_le (span_coordinate_differences_eq_point x).ge
    have : Subsingleton N.Cotangent := N.cotangent_subsingleton_iff.mpr (by
      change N * N = N
      rw [hN]
      exact zero_mul _)
    have he : η = 0 := by
      ext t
      rw [Subsingleton.elim t 0, map_zero, LinearMap.zero_apply]
    change closedTangentMap I M η = 0
    rw [he, map_zero]
  simpa using (LinearEquiv.ofBijective Q ⟨hinj, hs⟩).finrank_eq


private noncomputable def localEquiv_congr_points {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (x : A →ₐ[k] k) (y : B →ₐ[k] k)
    (he : ∀ a, x a = y (e a)) :
    affinePointLocalRing x ≃+* affinePointLocalRing y := by
  let M := RingHom.ker x.toRingHom
  let N := RingHom.ker y.toRingHom
  let : M.IsPrime := RingHom.ker_isPrime x.toRingHom
  let : N.IsPrime := RingHom.ker_isPrime y.toRingHom
  have he' : M.primeCompl.map e.toRingEquiv.toMonoidHom = N.primeCompl := by
    ext b
    obtain ⟨a, rfl⟩ := e.surjective b
    constructor
    · intro ⟨u, hu, h⟩
      have huu : u = a := e.injective h
      subst u
      change y (e a) ≠ 0
      exact (he a) ▸ hu
    · intro ha
      refine ⟨a, ?_, rfl⟩
      change x a ≠ 0
      exact (he a).symm ▸ ha
  exact IsLocalization.ringEquivOfRingEquiv
    (affinePointLocalRing x) (affinePointLocalRing y) e.toRingEquiv he'

/-- A standard smooth affine chart over a field is regular at each rational point.
Its submersive presentation supplies independent equations in affine space. -/
theorem exists_regular_dimension_standardSmooth {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.IsStandardSmooth k A] :
    ∃ n : ℕ, ∀ y : A →ₐ[k] k, IsRegularLocalRing (affinePointLocalRing y) ∧
      ringKrullDim (affinePointLocalRing y) = n := by
  classical
  obtain ⟨ι, σ, _, _, ⟨D⟩⟩ := Algebra.IsStandardSmooth.out (R := k) (S := A)
  let := Fintype.ofFinite σ
  let := Fintype.ofFinite ι
  let P := D.reindex (Equiv.refl ι) (Fintype.equivFin σ).symm
  refine ⟨Fintype.card ι - Fintype.card σ, fun y => ?_⟩
  let x := y.comp (aeval (R := k) P.val)
  have hf (i) : P.relation i ∈ RingHom.ker x.toRingHom := by
    change y (aeval P.val (P.relation i)) = 0
    rw [P.aeval_val_relation, map_zero]
  have hdet : (Matrix.of fun i j => x (pderiv (P.map i) (P.relation j))).det ≠ 0 := by
    have he : (Matrix.of fun i j => x (pderiv (P.map i) (P.relation j))) =
        x.mapMatrix P.jacobiMatrix := by
      ext i j
      simp [P.jacobiMatrix_apply]
    rw [he, ← AlgHom.map_det]
    change y (aeval P.val P.jacobiMatrix.det) ≠ 0
    rw [← P.algebraMap_apply, ← P.jacobian_eq_jacobiMatrix_det]
    exact (P.jacobian_isUnit.map y.toMonoidHom).ne_zero
  let Q := polynomialTangentEvaluation x P.relation hf
  have hQ := polynomial_tangent_map_surjective_of_jacobian_det x P.relation hf P.map hdet
  let : (RingHom.ker x.toRingHom).IsPrime := RingHom.ker_isPrime _
  let : IsRegularLocalRing (affinePointLocalRing x) :=
    IsRegularRing.isRegularLocalRing_localization _
  obtain ⟨hreg, hheight⟩ :=
    regularLocalRing_of_independent_tangent_equations x P.relation hf Q hQ (fun _ _ => rfl)
  let e := (Ideal.quotientEquivAlgOfEq k P.span_range_relation_eq_ker).trans
    (P.quotientEquiv.restrictScalars k)
  let z := markedQuotientPoint x P.relation hf
  let E := localEquiv_congr_points e z y (fun w => by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    rfl)
  refine ⟨IsRegularLocalRing.of_ringEquiv E, ?_⟩
  rw [← ringKrullDim_eq_of_ringEquiv E]
  let : (RingHom.ker z.toRingHom).IsPrime := RingHom.ker_isPrime _
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (RingHom.ker z.toRingHom), hheight]
  let : (RingHom.ker x.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun t =>
    ⟨algebraMap k _ t, x.commutes t⟩
  let : FiniteDimensional k (RingHom.ker x.toRingHom).Cotangent :=
    finiteDimensional_cotangent_of_maximal _
  have hdim := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hQ, finrank_top, Module.finrank_pi, Fintype.card_fin,
    finrank_polynomial_point_tangent] at hdim
  rw [show finrank k Q.ker = Fintype.card ι - Fintype.card σ by omega]
  rfl

theorem regularLocalRing_of_standardSmooth_point {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.IsStandardSmooth k A] (y : A →ₐ[k] k) :
    IsRegularLocalRing (affinePointLocalRing y) := (exists_regular_dimension_standardSmooth.choose_spec y).1

/-- There is a fixed nonempty principal open on which every rational mark has
a regular local ring. It can be included in the open used to select tangent tests. -/
theorem exists_principal_open_regular_of_fixed_tangent_dimension
    (k A : Type*) [Field k] [PerfectField k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ (a : A) (n : ℕ), a ≠ 0 ∧ ∀ x : A →ₐ[k] k, x a ≠ 0 →
      IsRegularLocalRing (affinePointLocalRing x) ∧
      finrank k (Dual k (RingHom.ker x.toRingHom).Cotangent) = n := by
  obtain ⟨a, ha, hsm⟩ := exists_principal_standard_smooth_open k A
  let U := Localization.Away a
  obtain ⟨n, hn⟩ := exists_regular_dimension_standardSmooth (k := k) (A := U)
  refine ⟨a, n, ha, fun x hx => ?_⟩
  let y : U →ₐ[k] k := IsLocalization.Away.liftAlgHom a (isUnit_iff_ne_zero.mpr hx)
  let R := affinePointLocalRing y
  have hcomap : (RingHom.ker y.toRingHom).comap (algebraMap A U) = RingHom.ker x.toRingHom := by
    ext b
    change y (algebraMap A U b) = 0 ↔ x b = 0
    simp [y]
  let : (RingHom.ker y.toRingHom).IsPrime := RingHom.ker_isPrime _
  let : (RingHom.ker x.toRingHom).IsPrime := RingHom.ker_isPrime _
  let : IsLocalization.AtPrime R (RingHom.ker x.toRingHom) := by
    have hcompl : ((RingHom.ker y.toRingHom).comap (algebraMap A U)).primeCompl =
        (RingHom.ker x.toRingHom).primeCompl := by
      ext b
      simp only [Ideal.mem_primeCompl_iff, hcomap]
    change IsLocalization (RingHom.ker x.toRingHom).primeCompl R
    rw [← hcompl]
    infer_instance
  obtain ⟨hreg, hdim⟩ := hn y
  let E := (IsLocalization.algEquiv (RingHom.ker x.toRingHom).primeCompl
    R (affinePointLocalRing x)).toRingEquiv
  have hr := IsRegularLocalRing.of_ringEquiv E
  refine ⟨hr, ?_⟩
  have h := (ringKrullDim_affinePointLocalRing_eq_tangent x).symm
    |>.trans (ringKrullDim_eq_of_ringEquiv E).symm |>.trans hdim
  exact_mod_cast h

theorem exists_principal_open_regular_at_rational_points
    (k A : Type*) [Field k] [PerfectField k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ a : A, a ≠ 0 ∧ ∀ x : A →ₐ[k] k, x a ≠ 0 → IsRegularLocalRing (affinePointLocalRing x) := by
  obtain ⟨a, _, ha, h⟩ := exists_principal_open_regular_of_fixed_tangent_dimension k A
  exact ⟨a, ha, fun x hx => (h x hx).1⟩

end HereditaryAtomicity.AffinePerfection

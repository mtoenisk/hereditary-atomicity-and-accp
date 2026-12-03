import HereditaryAtomicity.PrimeCounterexample.IdealEndpointMarkedStep
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGenericRank
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSmallDivisor
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSheetLocalization

/-! # Divisor descent in the global ordinary ideal-endpoint chart

The signed ideal-power presentation supplies both the generic rank and
the short polynomial for a small divisor. Its only pole input is the
identification of the upper boundary size. Old sizes are obtained by
restriction, and ratio exponents are bounded at intrinsic affine zeros.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open AffinePerfection Polynomial IdealEndpointGluing MixedHeightOne MixedDivisorDegree
open MixedPrincipalSize MixedAffineFormula OrdinaryResidueFactors
open scoped Polynomial WithZero Classical nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra

/-- The distinct pole classes give generic independence without a separate
field-presentation hypothesis. -/
theorem independent_powers_of_pole_classes {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    {m n : ℕ} (v : Valuation E ℤᵐ⁰) (hinj : Function.Injective (algebraMap A E))
    {y : E} (hy : y ≠ 0) (hold : ∀ c : A, c ≠ 0 → ((v (algebraMap A E c)).log : ZMod (m+n)) = 0)
    (hprim : IsUnit ((v y).log : ZMod (m+n))) :
    LinearIndependent A (fun i : Fin (m+n) => y^i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c he i
  by_contra! hi
  let b : Coefficients (⊤ : Ideal A) m n := fun j => ⟨c j, by
    change c j ∈ (⊤ : Ideal A)^(m-1-j.val)
    rw [Ideal.top_pow]
    trivial⟩
  obtain ⟨j,hj,hmax,_⟩ := expansion_maximum (⊤ : Ideal A) v hinj hy hold hprim b ⟨i,hi⟩ 0
  have hzero : expansion (⊤ : Ideal A) y m n b = 0 := by
    change (∑ j, c j • y^j.val)/y^(m-1) = 0
    rw [he, zero_div]
  rw [hzero, zero_div, map_zero] at hmax
  exact (v.ne_zero_iff.mpr (div_ne_zero
    (by rw [Algebra.smul_def]; exact mul_ne_zero ((map_ne_zero_iff _ hinj).mpr hj) (pow_ne_zero _ hy))
    (pow_ne_zero _ hy))) hmax.symm

variable {ι k : Type*} [Finite ι] [Field k]
variable {A E : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [Field E] [Algebra A E]

/-- Every sufficiently small divisor of a protected old element descends
up to a bounded power of the actual new ratio. -/
theorem small_marked_chart_divisor_descends (J : Ideal A) (y : E)
    [IsIntegrallyClosed (extension J y)] [Module.Finite A (extension J y)] [FaithfulSMul A (extension J y)]
    [Algebra.IsSeparable (FractionRing A) (FractionRing (extension J y))]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra (Seed ι k) (extension J y)] [IsScalarTower (Seed ι k) A (extension J y)]
    [Module.Finite (Seed ι k) (extension J y)] [FaithfulSMul (Seed ι k) (extension J y)]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]
    {H W : A} {Q : A[X]} {m n q ℓ R : ℕ}
    (hm : 0 < m) (hℓ : 0 < ℓ) (hmeq : m = ℓ*q) (hQ : Q.natDegree < n)
    (hy : y ≠ 0) (hH : H ≠ 0) (hp : J^ℓ = Ideal.span {H})
    (hgen : aeval y (eliminant H W Q m n q) = 0)
    (hM : m*R < m+n) (v : Valuation E ℤᵐ⁰) (hinj : Function.Injective (algebraMap A E))
    (hold : ∀ c : A, c ≠ 0 → ((v (algebraMap A E c)).log : ZMod (m+n)) = 0)
    (hprim : IsUnit ((v y).log : ZMod (m+n))) (w τ θ μ : ℝ) (hw : 0 ≤ w) (hτ : 0 ≤ τ)
    (hB : ∀ z : (extension J y), z ≠ 0 → τ*size (ι := ι) (k := k) (extension J y) z = w*(v (z : E)).log)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hμ : ∀ c ∈ J, c ≠ 0 → μ ≤ τ*size (ι := ι) (k := k) A c)
    (hratio : w*(v y).log = θ*((τ*size (ι := ι) (k := k) A H)/(ℓ : ℝ)))
    (hneg : 1 ≤ (1-θ)*μ) (htop : 1 ≤ (n : ℝ)*(w*(v y).log))
    {f : A} {g : (extension J y)} (hf : f ≠ 0) (hg : g ∣ algebraMap A (extension J y) f)
    (hs : τ*size (ι := ι) (k := k) (extension J y) g < 1)
    (hr : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal → affineOrder A P f ≤ R)
    (harith : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal →
      let π := algebraMap A P.1.asIdeal.ResidueField
      let G := IdealEndpointFibreDegrees.protectedPolynomial (π H) (π H) (π W) (Q.map π) m n q
      (π H = 0 → π W - (Q.map π).coeff 0 ≠ 0 ∧ (m : P.1.asIdeal.ResidueField) ≠ 0) ∧
        Irreducible G ∧ G.Separable) :
    ∃ b : A, ∃ a : ℕ, b ∣ f ∧ a ≤ R ∧ g = algebraMap A (extension J y) b*(ratio J y)^a := by
  have hli := independent_powers_of_pole_classes v hinj hy hold hprim
  have hI : IsUnit (J : FractionalIdeal A⁰ (FractionRing A)) := by
    simpa using IdealEndpointUnion.invertible_map_of_principal_pow (RingHom.id A) J hℓ.ne' hH hp
  let := projective_extension J hI hm hmeq hQ hy hp hgen hli
  let L : NonnegativeAdditiveLength A :=
    { degree := fun c => τ*size (ι := ι) (k := k) A c
      nonneg := fun c hc => mul_nonneg hτ ((length (ι := ι) (k := k) A).nonneg c hc)
      map_mul := fun c d hc hd => by
        change τ*(length (ι := ι) (k := k) A).degree (c*d) = _
        rw [(length (ι := ι) (k := k) A).map_mul c d hc hd, mul_add]
        rfl }
  have hA (c : A) (hc : c ≠ 0) :
      τ*size (ι := ι) (k := k) A c = w*(v (algebraMap A E c)).log := by
    rw [← MixedSizeTower.size_algebraMap (ι := ι) (k := k) A (extension J y) c hc]
    exact hB _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A (extension J y))).mpr hc)
  have hg₀ := ne_zero_of_dvd_ne_zero ((map_ne_zero_iff (algebraMap A (extension J y))
    (FaithfulSMul.algebraMap_injective A (extension J y))).mpr hf) hg
  have hsmall : w*(v (g : E)).log < 1 := (hB g hg₀) ▸ hs
  have hpos : 0 < w*(v y).log := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n : (0 : ℝ) ≤ n) h]
  have hsheets (P : HeightOnePoint A) (hP : f ∈ P.val.asIdeal) :=
    IdealEndpointSheetLocalization.protected_localized_inputs P J hinj H W Q hy hm hmeq hp hH hQ hgen
      (harith P hP)
  apply marked_divisor_descends_of_sheets (ι := ι) (k := k) (extension J y).val v (ratio J y)
    hm hM (extension_fraction_finrank J hm hmeq hQ hy hp hgen hli)
    hinj hy hold hprim w τ hw hτ hpos hA hB hf hg _ hr
    (fun P hP => (hsheets P hP).1) (fun P hP => (hsheets P hP).2.1) (fun P hP => (hsheets P hP).2.2)
  exact polynomial_in_chart J y g (small_has_ratio_polynomial J hm hℓ hmeq hQ hy hH hp hgen hli
    v hinj hold hprim L w θ μ hw hA hθ hθ' hμ hratio hneg htop g hsmall)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

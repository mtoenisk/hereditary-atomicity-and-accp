import HereditaryAtomicity.PrimeCounterexample.IdealEndpointIntrinsic
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointIntrinsicChart
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointChartDescent
import HereditaryAtomicity.PrimeCounterexample.MixedDivisorRealization

/-! # Fixed-dividend descent inside the selected affine component -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

open IdealEndpointGluing Polynomial MixedPrincipalSize MixedDivisorDegree MixedHeightOne
  MixedInfinityNorm IsDedekindDomain AffinePerfection MixedAffineFormula
  CharTwoCounterexample.SmallDivisorDescent
open scoped nonZeroDivisors Polynomial WithZero
attribute [local instance] FractionRing.liftAlgebra

variable {ι k A B U : Type} [Field k] [Finite ι] [Nonempty ι] [Field U]
  [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra A B] [Algebra A U]
  [Module.Finite A B] [FaithfulSMul A B] [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A]
  [FaithfulSMul (Seed ι k) A] [Algebra (Seed ι k) B] [IsScalarTower (Seed ι k) A B]
  [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
  [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]
  [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

local notation "R₀" => Seed ι k
local notation "K₀" => FractionRing R₀
local notation "V₀" => BoundaryBase ι k (K := K₀)
local notation "P₀" => IsDiscreteValuationRing.maximalIdeal V₀

attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeOldFraction
    MixedBalanced.mixedSizeVOld MixedBalanced.mixedSizeOldIntFinite
    MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion

omit [Nonempty ι] in
set_option maxHeartbeats 850000 in
/-- Affine divisor descent for any faithful pole data on B. In particular one
can restrict the absolute geometric valuation to a final-constant component,
while testing irreducibility of the sheets only over its own residue fields. -/
theorem selected_component_divisor_of_pole_data (j : B →ₐ[A] U) (hj : Function.Injective j)
    (J : Ideal A) (y : B) (gen : j.range = extension J (j y))
    (H W : A) (F : A[X]) {m n q ℓ R : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ)
    (hmq : m = ℓ*q) (hF : F.natDegree < n) (hy : y ≠ 0) (hH : H ≠ 0)
    (power : J^ℓ = Ideal.span {H}) (root : aeval y (eliminant H W F m n q) = 0)
    (v : Valuation B ℤᵐ⁰) (γ : ℝ) (hγ : 0 < γ) (hfaith : ∀ b : B, b ≠ 0 → v b ≠ 0)
    (classes : ∀ a : A, a ≠ 0 → ((v (algebraMap A B a)).log : ZMod (m+n))=0)
    (primitive : IsUnit ((v y).log : ZMod (m+n)))
    (sizes : ∀ z : B, z≠0 → size (ι := ι) (k := k) B z = γ*(v z).log)
    (rat : ((m+n : ℕ) : ℝ)*size (ι := ι) (k := k) B y = (q : ℝ)*size (ι := ι) (k := k) A H)
    (τ μ : ℝ) (hτ : 0 < τ)
    (old : ∀ a ∈ J, a ≠ 0 → μ ≤ τ*size (ι := ι) (k := k) A a)
    (negative : 1 ≤ (1 - (m:ℝ)/(m+n:ℕ))*μ)
    (top : 1 ≤ (n:ℝ)*(τ*size (ι := ι) (k := k) B y))
    (degreeBound : m*R < m+n)
    {f : A} (hf : f ≠ 0) (ord : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal → affineOrder A P f ≤ R)
    (sheets : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal →
      let π := algebraMap A P.1.asIdeal.ResidueField
      let G := IdealEndpointFibreDegrees.protectedPolynomial (π H) (π H) (π W) (F.map π) m n q
      (π H = 0 → π W - (F.map π).coeff 0 ≠ 0 ∧ (m : P.1.asIdeal.ResidueField) ≠ 0) ∧
        Irreducible G ∧ G.Separable)
    (g : B) (hg : g ∣ algebraMap A B f) (small : τ*size (ι := ι) (k := k) B g < 1) :
    ∃ a : A, ∃ r : ℕ, a ∣ f ∧ r ≤ R ∧ g = algebraMap A B a*y^r := by
  let E := FractionRing B
  let y' := algebraMap B E y
  let T := extension J y'
  let e : T ≃ₐ[A] B := intrinsicChartEquiv j hj J y gen
  have he (z : T) : algebraMap B E (e z) = (z : E) := intrinsicChartEquiv_coe j hj J y gen z
  have : IsScalarTower R₀ A E := IsScalarTower.to₁₂₄ R₀ A B E
  let : Algebra R₀ T := (T.restrictScalars R₀).algebra
  have : IsScalarTower R₀ A T := IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (IsScalarTower.algebraMap_apply R₀ A E x)
  have : IsIntegrallyClosed T := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  have : Module.Finite A T := Module.Finite.equiv e.symm.toLinearEquiv
  have : FaithfulSMul A T := (faithfulSMul_iff_algebraMap_injective A T).mpr fun _ _ h =>
    FaithfulSMul.algebraMap_injective A B ((e.commutes _).symm.trans ((congrArg e h).trans (e.commutes _)))
  have : Module.Finite R₀ T := Module.Finite.trans A T
  have : FaithfulSMul R₀ T := (faithfulSMul_iff_algebraMap_injective R₀ T).mpr (by
    rw [IsScalarTower.algebraMap_eq R₀ A T]
    exact (FaithfulSMul.algebraMap_injective A T).comp (FaithfulSMul.algebraMap_injective R₀ A))
  let fe := IsFractionRing.fieldEquivOfAlgEquiv (FractionRing A) (FractionRing T) E e
  have : Algebra.IsSeparable (FractionRing A) (FractionRing T) := AlgEquiv.Algebra.isSeparable fe.symm
  obtain ⟨v',w,hw,hc,hp,hs,hr⟩ := fraction_pole_data (E := E) (size (ι := ι) (k := k) A)
    (size (ι := ι) (k := k) B) H y hm hℓ hmq v γ τ hγ hτ hfaith classes primitive sizes hy rat
  have same (z : T) := MixedOrdinaryExcess.size_equiv (e.restrictScalars R₀) z
  have scaled (z : T) (hz : z ≠ 0) : τ*size (ι := ι) (k := k) T z = w*(v' (z:E)).log := by
    rw [← same z, ← he z]
    exact hs (e z) ((map_ne_zero_iff _ e.injective).mpr hz)
  have hge : aeval y' (eliminant H W F m n q) = 0 :=
    (aeval_algHom_apply (IsScalarTower.toAlgHom A B E) y _).trans ((congrArg (algebraMap B E) root).trans (map_zero _))
  have hi : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A B E]
    exact (IsFractionRing.injective B E).comp (FaithfulSMul.algebraMap_injective A B)
  have hM : (0:ℝ) < (m+n:ℕ) := by exact_mod_cast (Nat.add_pos_left hm n)
  have θ₀ : 0 ≤ (m:ℝ)/(m+n:ℕ) := by positivity
  have θ₁ : (m:ℝ)/(m+n:ℕ) ≤ 1 := (div_le_one hM).mpr (by exact_mod_cast (Nat.le_add_right m n))
  have hg' : e.symm g ∣ algebraMap A T f := (e.symm.commutes f) ▸ map_dvd e.symm hg
  have hsmall : τ*size (ι := ι) (k := k) T (e.symm g) < 1 := by
    rw [← same, show e.restrictScalars R₀ (e.symm g) = g from e.apply_symm_apply g]
    exact small
  obtain ⟨a,r,had,hrb,eq⟩ := small_marked_chart_divisor_descends (ι := ι) (k := k) J y'
    hm hℓ hmq hF ((map_ne_zero_iff _ (IsFractionRing.injective B E)).mpr hy) hH power hge degreeBound
    v' hi hc hp w τ ((m:ℝ)/(m+n:ℕ)) μ hw.le hτ.le scaled θ₀ θ₁ old hr negative ((hs y hy) ▸ top)
    hf hg' hsmall ord sheets
  refine ⟨a,r,had,hrb,?_⟩
  have h := congrArg e eq
  rw [e.apply_symm_apply,map_mul,e.commutes,map_pow,show e (ratio J y') = y from intrinsicChartEquiv_ratio j hj J y gen] at h
  exact h

set_option maxHeartbeats 850000 in
/-- Given the chosen Newton side, height-one tests and the old ideal minimum,
derive the divisor decomposition in the actual affine ring B. The containing
field U may be algebraically closed. -/
theorem selected_component_divisor_descends (j : B →ₐ[A] U) (hj : Function.Injective j)
    (J : Ideal A) (y : B) (gen : j.range = extension J (j y))
    (Q : BoundaryFibre (ι := ι) (k := k) A) (uq : ∀ t, t = Q)
    (H W : A) (F : A[X]) {m n q ℓ R : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ)
    (hmq : m = ℓ*q) (hF : F.natDegree < n) (hy : y ≠ 0) (hH : H ≠ 0)
    (power : J^ℓ = Ideal.span {H}) (root : aeval y (eliminant H W F m n q) = 0)
    (prime : (m+n).Prime) (pos : 0 < boundaryPole A Q (H^q))
    (numerator : (boundaryPole A Q (H^q)).natAbs < m+n)
    (side : let v := (above P₀ Q).valuation (FractionRing A)
      let P := (F-C W).map (algebraMap A (FractionRing A))
      ∀ i ∈ P.support, v (P.coeff i)^(m+n) ≤ v ((algebraMap A (FractionRing A) H)^q)^(n-i))
    (degree : Module.finrank (FractionRing A) (FractionRing B) = m+n)
    (τ μ : ℝ) (hτ : 0 < τ)
    (old : ∀ a ∈ J, a ≠ 0 → μ ≤ τ*size (ι := ι) (k := k) A a)
    (negative : 1 ≤ (1 - (m:ℝ)/(m+n:ℕ))*μ)
    (top : 1 ≤ (n:ℝ)*(τ*size (ι := ι) (k := k) B y))
    (degreeBound : m*R < m+n)
    {f : A} (hf : f ≠ 0) (ord : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal → affineOrder A P f ≤ R)
    (sheets : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal →
      let π := algebraMap A P.1.asIdeal.ResidueField
      let G := IdealEndpointFibreDegrees.protectedPolynomial (π H) (π H) (π W) (F.map π) m n q
      (π H = 0 → π W - (F.map π).coeff 0 ≠ 0 ∧ (m : P.1.asIdeal.ResidueField) ≠ 0) ∧
        Irreducible G ∧ G.Separable)
    (g : B) (hg : g ∣ algebraMap A B f) (small : τ*size (ι := ι) (k := k) B g < 1) :
    ∃ a : A, ∃ r : ℕ, a ∣ f ∧ r ≤ R ∧ g = algebraMap A B a*y^r := by
  obtain ⟨_,v,γ,hγ,hfaith,classes,primitive,sizes,rat⟩ :=
    intrinsic_marked_boundary Q uq y H W F hm hF prime pos numerator side root degree
  exact selected_component_divisor_of_pole_data j hj J y gen H W F hm hℓ hmq hF hy hH power root
    v γ hγ hfaith classes primitive sizes rat τ μ hτ old negative top degreeBound hf ord sheets g hg small

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGap

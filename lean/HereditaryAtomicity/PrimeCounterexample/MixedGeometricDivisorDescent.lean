import HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryDivisorBoundary
import HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryDescent
import HereditaryAtomicity.PrimeCounterexample.MixedDivisorRealization

/-!
# Finite ordinary divisor descent from the geometric mixed-stage inputs

The old boundary, its primitive ordinary side, and the separable residue
polynomials at the protected hypersurfaces determine the bounded factorization.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryExcess

open AffinePerfection Polynomial IsDedekindDomain OrdinaryPresentation OrdinaryInfinity
open CharTwoCounterexample.SmallDivisorDescent MixedPrincipalSize MixedInfinityNorm MixedDivisorDegree MixedAffineFormula
open scoped Polynomial nonZeroDivisors WithZero TensorProduct

noncomputable section

attribute [local instance] FractionRing.liftAlgebra

/-- Pulling back a protected prime is radical on the ordinary affine ring.
The residue field may have positive transcendence degree. -/
theorem radical_of_residue_polynomials {A : Type*} [CommRing A] [IsDomain A] (P : Ideal A) [P.IsPrime]
    (e w : A) (F : A[X]) {m n : ℕ} (he : e ≠ 0) (hm : 0 < m) (hF : F.natDegree < n)
    (hzero : let π := algebraMap A P.ResidueField
      π e = 0 → π w - (F.map π).coeff 0 ≠ 0 ∧ (m : P.ResidueField) ≠ 0 ∧
        (endpointZeroPolynomial (π w) (F.map π) n).Separable)
    (hnonzero : let π := algebraMap A P.ResidueField
      π e ≠ 0 → (ratioEliminant (π e) (π w) (F.map π) m n).Separable) :
    (P.map (algebraMap A (Ring e w F m n))).IsRadical := by
  let : Module.Free A (Ring e w F m n) := .of_basis (signedBasis e w F he hm hF)
  let : IsReduced (P.ResidueField ⊗[A] Ring e w F m n) :=
    OrdinaryFibreRamification.reduced_specialization e w F hm hF hzero hnonzero
  exact IdealEndpointUnion.map_prime_isRadical_of_reduced_generic_fibre P

variable {ι k A : Type} [Field k] [Finite ι] [Nonempty ι] [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A]
    [FaithfulSMul (Seed ι k) A] [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]
variable (e w : A) (F : A[X]) {m n R : ℕ}

local notation "K₀" => FractionRing (Seed ι k)
local notation "K₁" => FractionRing A
local notation "V₀" => BoundaryBase ι k (K := K₀)
local notation "P₀" => IsDiscreteValuationRing.maximalIdeal V₀
attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeVOld MixedBalanced.mixedSizeOldFraction
  MixedBalanced.mixedSizeOldIntFinite MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion

local notation "B" => OrdinaryPresentation.Ring e w F m n
local notation "x" => endpoint e w F m n
local notation "y" => ratio e w F m n
local notation "σsize" => size (ι := ι) (k := k)

variable [IsDomain (Ring e w F m n)] [IsIntegrallyClosed (Ring e w F m n)]
    [FaithfulSMul A (Ring e w F m n)] [Module.Finite A (Ring e w F m n)]
    [IsScalarTower (Seed ι k) A (Ring e w F m n)]
    [Module.Finite (Seed ι k) (Ring e w F m n)] [FaithfulSMul (Seed ι k) (Ring e w F m n)]

set_option maxHeartbeats 650000 in
/-- On a mixed ordinary stage, a divisor below the new endpoint is an
old divisor times a bounded ratio power. All local tests are expressed on
the old seed-normalized geometry and the residue polynomials of the cover. -/
theorem geometric_ordinary_divisor_descends {p : ℕ} [CharP (FractionRing A) p]
    (hp : p.Prime) (hne : p ≠ m+n) (Q : BoundaryFibre (ι := ι) (k := k) A)
    (hQ : ∀ q : BoundaryFibre (ι := ι) (k := k) A, q = Q)
    (hm : 0 < m) (hF : F.natDegree < n) (hprime : (m+n).Prime)
    (hpos : 0 < boundaryPole A Q e) (hbound : m*(boundaryPole A Q e).natAbs < m+n)
    (hside : CoefficientSide ((above P₀ Q).valuation K₁) (algebraMap A K₁ e) (algebraMap A K₁ w)
      (F.map (algebraMap A K₁)) m n)
    {f : A} {g : B} (hf : f ≠ 0) (hg : g ∣ algebraMap A B f)
    (hsmall : σsize B g < σsize B x) (hM : 2*m*R ≤ m+n) (hgrowth : 2*σsize A f < m*σsize A e)
    (hR : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal → affineOrder A P f ≤ R)
    (hres : ∀ P : HeightOnePoint A, f ∈ P.val.asIdeal →
      let π := algebraMap A P.val.asIdeal.ResidueField
      (π e = 0 → π w - (F.map π).coeff 0 ≠ 0 ∧ (m : P.val.asIdeal.ResidueField) ≠ 0 ∧
        (endpointZeroPolynomial (π w) (F.map π) n).Separable) ∧
      (π e ≠ 0 → (ratioEliminant (π e) (π w) (F.map π) m n).Separable)) :
    ∃ (b : A) (a : ℕ), b ∣ f ∧ a ≤ R ∧ g = y^a * algebraMap A B b := by
  have he : e ≠ 0 := fun h => by simp [boundaryPole,h] at hpos
  have hrank : Module.finrank A B = m+n := by
    rw [Module.finrank_eq_card_basis (signedBasis e w F he hm hF), Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨hdeg,hsep⟩ := MixedOrdinarySuccessor.Data.fraction_separable_and_degree (K := K₁) (L := FractionRing B) hp hrank hprime hne
  let : Algebra.IsSeparable K₁ (FractionRing B) := hsep
  obtain ⟨_,v, γ, hγ, hv, hsize, hratio⟩ := exists_normalized_boundary Q hQ x y e w F hm hF hprime
    hpos hbound hside (mul_coordinates ..) (coordinate_equation ..) hdeg
  exact small_ordinary_divisor_descends e w F he hm hF v hv γ hγ hsize hratio hf hg hsmall hM hgrowth
    (fun P hP => radical_of_residue_polynomials P.val.asIdeal e w F he hm hF (hres P hP).1 (hres P hP).2) hR

end
end HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryExcess

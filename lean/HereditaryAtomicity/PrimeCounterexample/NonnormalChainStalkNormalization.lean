import HereditaryAtomicity.PrimeCounterexample.NonnormalChainStalkEmbedding
import HereditaryAtomicity.PrimeCounterexample.NonnormalNormalizationSmooth

/-! # The smooth curve used at a finite embedded arithmetic stage -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation
open scoped Polynomial

/-- A faithful field model identifies the affine integral closure with the
intersection defining the normalization inside the common closure. -/
def normalizedFieldModel {k K Ω : Type*} [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K]
    [Algebra k Ω] [Algebra k[X] Ω] [IsScalarTower k k[X] Ω]
    (j : K →ₐ[k[X]] Ω) (F : IntermediateField k Ω)
    (maps : ∀ a, j a ∈ F) (onto : ∀ x ∈ F, ∃ a, j a=x) :
    integralClosure k[X] K ≃ₐ[k] normalizedInField F := by
  let A := integralClosure k[X] K
  let f : A →ₐ[k] Ω := (j.restrictScalars k).comp (IsScalarTower.toAlgHom k A K)
  let g := f.codRestrict (normalizedInField F) (fun a => ⟨maps _,a.property.map j⟩)
  apply AlgEquiv.ofBijective g
  refine ⟨fun a b h => Subtype.ext (j.injective (congrArg Subtype.val h)),?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨a,rfl⟩ := onto x hx.1
  exact ⟨⟨a,(isIntegral_algHom_iff j j.injective).mp hx.2⟩,rfl⟩

/-- All finite arithmetic extensions of the rational seed have smooth
Dedekind affine normalization. The degree may include purely inseparable
factors from earlier tower steps. -/
theorem normalized_geometry_of_finite_arithmetic {k K Ω : Type*} [Field k] [Finite k] [Field K] [Field Ω]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K]
    [Algebra (RatFunc k) K] [IsScalarTower k[X] (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
    [Algebra k Ω] [Algebra k[X] Ω] [IsScalarTower k k[X] Ω]
    (j : K →ₐ[k[X]] Ω) (F : IntermediateField k Ω)
    (maps : ∀ a, j a ∈ F) (onto : ∀ x ∈ F, ∃ a, j a=x) :
    Algebra.Smooth k (normalizedInField F) ∧ IsDedekindDomain (normalizedInField F) := by
  let A := integralClosure k[X] K
  let N := normalizedInField F
  let e := normalizedFieldModel j F maps onto
  let : Module.Finite k[X] A := AffinePerfection.finite_integralClosure_of_finite_frobenius (K := RatFunc k) p
    (AffinePerfection.finite_over_frobenius_range k k[X] p)
  let : IsFractionRing A K := integralClosure.isFractionRing_of_finite_extension (RatFunc k) K
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k[X] A
  let : Ring.DimensionLEOne A := Ring.DimensionLEOne.of_isIntegral k[X] A
  let : IsIntegrallyClosed A := (isIntegrallyClosed_iff K).mpr fun {_} hx =>
    ⟨⟨_,isIntegral_trans (R := k[X]) _ hx⟩,rfl⟩
  let : IsDedekindDomain A := (isDedekindDomain_iff A K).mpr ⟨inferInstance,inferInstance,inferInstance,
    (isIntegrallyClosed_iff K).mp inferInstance⟩
  let : Algebra.FiniteType k A := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k k[X])
    (inferInstance : Algebra.FiniteType k[X] A)
  have hinj : Function.Injective (algebraMap k[X] A) := by
    intro x y h
    apply (FaithfulSMul.algebraMap_injective k[X] (RatFunc k))
    apply (algebraMap (RatFunc k) K).injective
    rw [← IsScalarTower.algebraMap_apply k[X] (RatFunc k) K,← IsScalarTower.algebraMap_apply k[X] (RatFunc k) K]
    exact congrArg Subtype.val h
  let : Algebra.Smooth k A := smooth_normal_affine_curve k A (fun h => Polynomial.not_isField k
    (isField_of_isIntegral_of_isField hinj h))
  let : IsNoetherianRing N := isNoetherianRing_of_ringEquiv A e.toRingEquiv
  let : Ring.DimensionLEOne N := Ring.DimensionLEOne.of_ringEquiv e.symm.toRingEquiv
  let : IsIntegrallyClosed N := IsIntegrallyClosed.of_equiv e.toRingEquiv
  exact ⟨Algebra.Smooth.of_equiv e,(isDedekindDomain_iff N (FractionRing N)).mpr
    ⟨inferInstance,inferInstance,inferInstance,(isIntegrallyClosed_iff _).mp inferInstance⟩⟩

variable {p : ℕ} [Fact p.Prime]
local notation "k₀" => ZMod p

/-- The finite physical order, its uniform marked tangent and the
preceding pure inclusion furnish the entire round used in chain-stalk
recovery. Smoothness, the Dedekind property, and the embedded marked
stalks follow from the finite arithmetic function field. -/
def ChainStalkRound.of_finite_ordinary {K Ω : Type*} [Field K] [Field Ω] [CharP Ω p]
    [Algebra k₀ K] [Algebra k₀[X] K] [IsScalarTower k₀ k₀[X] K]
    [Algebra (RatFunc k₀) K] [IsScalarTower k₀[X] (RatFunc k₀) K] [FiniteDimensional (RatFunc k₀) K]
    [Algebra k₀ Ω] [Algebra k₀[X] Ω] [IsScalarTower k₀ k₀[X] Ω]
    (D : Subalgebra k₀ Ω) (z : D) (y : ℕ → D) (i : ℕ) (seed : (z:Ω)=algebraMap k₀[X] Ω X)
    (integral : ∀ a : D, IsIntegral k₀[X] (a:Ω))
    (old F : IntermediateField k₀ Ω) (j : K →ₐ[k₀[X]] Ω)
    (maps : ∀ a, j a ∈ F) (onto : ∀ x ∈ F, ∃ a, j a=x)
    (O : Subalgebra k₀[X] K) [IsFractionRing O K] (raw_le : (O.map j).toSubring ≤ D.toSubring)
    (good : ∀ M : MaximalSpectrum O, algebraMap k₀[X] O X ∈ M.asIdeal →
      IsIntegrallyClosed (LocalSubring.ofPrime O.toSubring M.asIdeal).toSubring)
    (pure : old.comap (constantFixingFrobenius p (i+1) (fun c => ZMod.pow_card_pow c)) ≤ F)
    (early : ∀ l < i, (y l:Ω) ∈ old) (last : (y i:Ω) ∈ F)
    (tangent : ∀ β : normalizedInField F →ₐ[k₀] AlgebraicClosure k₀, ∀ hz : (z:Ω) ∈ normalizedInField F,
      β ⟨z,hz⟩=0 → β ⟨y i,last,integral _⟩≠0 → ¬ CriticalAt β ⟨y i,last,integral _⟩) :
    ChainStalkRound D z y i := by
  obtain ⟨smooth,dedekind⟩ := normalized_geometry_of_finite_arithmetic p j F maps onto
  have zraw : (z:Ω) ∈ O.map j := seed ▸ (O.map j).algebraMap_mem X
  have zfield : (z:Ω) ∈ F := by rw [seed,← j.commutes]; exact maps _
  refine ⟨old,F,pure,fun l hl => ⟨early l hl,integral _⟩,⟨last,integral _⟩,⟨zfield,integral _⟩,
    smooth,dedekind,O.map j,raw_le,zraw,?_,fun β => tangent β _⟩
  intro M hm
  apply normalized_le_marked_mapped_stalk F j onto O good M
  have eq : (⟨z,zraw⟩ : O.map j) = algebraMap k₀[X] (O.map j) X := Subtype.ext seed
  rwa [← eq]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

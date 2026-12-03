import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedPrime
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedDegree
import HereditaryAtomicity.PrimeCounterexample.MixedDivisorRealization
import HereditaryAtomicity.PrimeCounterexample.MixedBoundaryPole
import HereditaryAtomicity.PrimeCounterexample.MixedSeedHyperplane

/-! # The unique marked pole in a seed model over any constant field -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed

open MixedPrincipalSize MixedCommonBoundary MixedDivisorDegree
open scoped IdealEndpointSeed nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra

variable {σ k B : Type} [Finite σ] [Field k] {p ℓ b : ℕ} [CharP k p]
  [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
  [Algebra (MvPolynomial (Option σ) k) B] [Module.Finite (MvPolynomial (Option σ) k) B]
  [FaithfulSMul (MvPolynomial (Option σ) k) B] [IsDomain (Coordinates σ k ℓ b)]
  [IsIntegrallyClosed (Coordinates σ k ℓ b)]

local notation "R₀" => MvPolynomial (Option σ) k
local notation "A₀" => Coordinates σ k ℓ b
local notation "K₀" => FractionRing R₀

omit [Finite σ] [IsIntegrallyClosed A₀] in
/-- In the actual image of the seed, the distinguished element has principal
size eight and hence a positive pole at the unique place over infinity. Its
size after scaling is ℓ/2, a fraction 1/2 of the principal-power exponent. -/
theorem seed_place_of_equiv (e : A₀ ≃ₐ[R₀] B) (hl : 0 < ℓ) (hb : 1 < b)
    (hcop : b.Coprime ℓ) (htame : ¬p ∣ ℓ) :
    ∃ _ : Algebra.IsSeparable K₀ (FractionRing B),
      ∃ T : BoundaryFibre (ι := Option σ) (k := k) B, (∀ t, t=T) ∧
        size (ι := Option σ) (k := k) B (e (t (Parameters σ k) ℓ b)) = 8 ∧
        0 < boundaryPole B T (e (t (Parameters σ k) ℓ b)) := by
  let := (coordinate_finite_free (σ := σ) (k := k) (b := b) hl).1
  let := coordinate_faithful (σ := σ) (k := k) (b := b) hl
  let := coordinate_separable (σ := σ) (k := k) (b := b) hl htame
  let E := IsFractionRing.fieldEquivOfAlgEquiv K₀ (FractionRing A₀) (FractionRing B) e
  let hsep := AlgEquiv.Algebra.isSeparable E
  obtain ⟨Q,_,_,hQ⟩ := coordinate_boundary_prime (σ := σ) (k := k) hl hb hcop htame
  obtain ⟨T,hT⟩ := unique_hyperplane_of_equiv e Q hQ
  have he : e (t (Parameters σ k) ℓ b) = algebraMap R₀ B (MvPolynomial.X none) :=
    coordinate_algebraMap_X_none (σ := σ) (k := k) (ℓ := ℓ) (b := b) ▸ e.commutes _
  have ht := (map_ne_zero_iff _ e.injective).mpr (t_ne_zero (Parameters σ k) hl (b := b))
  have hs : size (ι := Option σ) (k := k) B (e (t (Parameters σ k) ℓ b)) = 8 := by
    rw [he,size_seed_polynomial _ _ (MvPolynomial.X_ne_zero none),MvPolynomial.totalDegree_X]
    norm_num
  exact ⟨hsep,T,hT,hs,(positive_pole_iff T hT _ ht).mpr (by rw [hs]; norm_num)⟩

omit [CharP k p] in
/-- Every nonzero nonunit in any seed model has scaled size at least ℓ/2.
This applies in particular after passage to the final field of constants. -/
theorem seed_gap_of_equiv (e : A₀ ≃ₐ[R₀] B) (hl : 0 < ℓ) (hb : 1 < b)
    (hcop : b.Coprime ℓ) (hℓb : ℓ ≤ b) (x : B) (hx : x ≠ 0) (hnu : ¬IsUnit x) :
    (ℓ : ℝ)/2 ≤ (ℓ : ℝ)/16 * size (ι := Option σ) (k := k) B x := by
  let := (coordinate_finite_free (σ := σ) (k := k) (b := b) hl).1
  let := coordinate_faithful (σ := σ) (k := k) (b := b) hl
  obtain ⟨z,rfl⟩ := e.surjective x
  have hz : z ≠ 0 := fun h => hx (h ▸ map_zero e)
  have horder : ℓ ≤ poleOrder hl z := by
    by_contra! h
    obtain ⟨c,rfl⟩ := eq_scalar_of_order_lt hl hℓb h
    have hc : c ≠ 0 := by
      intro hc
      exact hz (by simp [hc])
    exact hnu ((((isUnit_iff_ne_zero.mpr hc).map (MvPolynomial.C : k →+* Parameters σ k)).map
      (scalars _ ℓ b)).map e)
  rw [MixedOrdinaryExcess.size_equiv,coordinate_size hl hb hcop hz]
  exact div_le_div_of_nonneg_right (by exact_mod_cast horder) (by norm_num)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed

import HereditaryAtomicity.AffinePerfection.CoordinatePlace
import HereditaryAtomicity.FractionFieldImageSupport
import HereditaryAtomicity.NormalizationCenters
import HereditaryAtomicity.ValuationAlgebra.DegreeBound

/-!
# Finite maximal support from a coordinate place

The finite-positive-place argument for function-field perfections is applied to an embedded
ring in a purely inseparable extension of a one-variable function field.
For a fixed element, use an ordinary positive power as the coordinate.
Every maximal ideal containing the element then lifts to a valuation above
one DVR. Distinct centers give distinct restrictions to the finite level.
-/

namespace HereditaryAtomicity.AffinePerfection

open ValuationAlgebra

private theorem algebraic_constant_mem (κ : Type*) [Field κ] [Finite κ]
    {k P : Type*} [Field k] [Field P] [Algebra κ k] [Algebra.IsAlgebraic κ k]
    [Algebra k P] (W : ValuationSubring P) (c : k) : algebraMap k P c ∈ W := by
  let : Algebra.IsIntegral ℤ κ := ⟨fun x => IsIntegral.of_finite ℤ x⟩
  have hc : IsIntegral ℤ c :=
    isIntegral_trans (R := ℤ) c (Algebra.IsAlgebraic.isAlgebraic (R := κ) c).isIntegral
  exact Subring.isIntegrallyClosed_iff.mp (inferInstance : IsIntegrallyClosed W)
    (map_isIntegral_int (algebraMap k P) hc).tower_top

/-- If a positive power of an embedded element is the rational coordinate,
its maximal support is finite. The coefficient field may be any algebraic
extension of a finite field, and the source need only embed in the upstairs
field. -/
theorem finite_maximal_support_of_coordinate_pow
    (κ k L : Type*) {P : Type*} [Field κ] [Finite κ] [Field k] [Field L] [Field P]
    [Algebra κ k] [Algebra.IsAlgebraic κ k]
    [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L]
    [Algebra L P] [IsPurelyInseparable L P]
    [Algebra (RatFunc k) P] [IsScalarTower (RatFunc k) L P]
    [Algebra k P] [IsScalarTower k (RatFunc k) P]
    {D : Type*} [CommRing D] (j : D →+* P) (hj : Function.Injective j)
    (a : D) (n : ℕ) (hn : n ≠ 0) (hX : algebraMap (RatFunc k) P RatFunc.X = j a ^ n) :
    Set.Finite {M : MaximalSpectrum D | a ∈ M.asIdeal} := by
  classical
  let e : D ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  suffices h : Set.Finite {M : MaximalSpectrum j.range | e a ∈ M.asIdeal} by
    rw [maximal_support_ringEquiv e a] at h
    exact h.of_finite_image (maximalSpectrumEquivOfRingEquiv e).injective.injOn
  choose W _hSW hcenter using fun M : MaximalSpectrum j.range =>
    exists_valuationSubring_centered_at_maximal j.range M.asIdeal
  apply Set.Finite.of_injOn
    (f := fun M => (W M).comap (algebraMap L P))
    (t := extensionFiber (algebraMap (RatFunc k) L) (CharP.arithmeticBase k))
  · intro M ha
    change ((W M).comap (algebraMap L P)).comap (algebraMap (RatFunc k) L) = _
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq (RatFunc k) L P]
    apply comap_eq_arithmeticBase_of_X_mem_nonunits (W M) (algebraic_constant_mem κ (W M))
    rw [hX, (W M).mem_nonunits_iff, map_pow]
    exact pow_lt_one₀ zero_le ((W M).mem_nonunits_iff.mp ((hcenter M (e a)).mpr ha)) hn
  · intro M _ N _ h
    have hW : W M = W N := comap_injective_of_purelyInseparable h
    apply MaximalSpectrum.ext
    ext x
    rw [← hcenter M x, ← hcenter N x, hW]
  · exact extensionFiber_finite _

end HereditaryAtomicity.AffinePerfection

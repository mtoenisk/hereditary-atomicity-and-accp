import HereditaryAtomicity.PrimeCounterexample.MixedHeightOne

/-!
# Intrinsic affine primes and orders in the finite hypersurface fibre

Contraction of primes in the localized stage preserves both the arithmetic
residue degrees and the normalized discrete orders. Thus finite fibre sums
computed after localization are sums on the original affine stage.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedAffineDivisors

open MixedHeightOne AffinePerfection IsDedekindDomain
open CharTwoCounterexample.SmallDivisorDescent
open scoped WithZero nonZeroDivisors

noncomputable section

theorem inertiaDeg_localization {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (M : Submonoid A) [IsLocalization M B] (Q : Ideal B) [Q.IsPrime] :
    Q.inertiaDeg A = 1 := by
  let := Localization.AtPrime.algebraOfLiesOver (Q.under A) Q
  rw [Ideal.inertiaDeg_def, Algebra.finrank_eq_one_iff_bijective_algebraMap]
  exact (RingHom.surjectiveOnStalks_of_isLocalization M B).residueFieldMap_bijective
    (Q.under A) Q rfl

variable {A B : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]
variable (q : HeightOnePoint A) (Q : Fibre q B)

/-- The corresponding original affine prime divisor. -/
def originalPoint : HeightOnePoint B :=
  ⟨⟨Q.val.under B, Q.property.1.comap _⟩, height_under_fibre q B Q⟩

/-- The projected divisor on the original base is the hypersurface at which we localized. -/
theorem originalPoint_under : (originalPoint q Q).val.asIdeal.under A = q.val.asIdeal := by
  change (Q.val.under B).under A = _
  rw [Ideal.under_under, ← Ideal.under_under (B := Base q), ← Q.property.2.over]
  exact IsLocalization.AtPrime.under_maximalIdeal (Base q) q.val.asIdeal

/-- The entire semilocal fibre is in canonical bijection with original
affine primes of the stage lying over the chosen base divisor. -/
def originalFibreEquiv : Fibre q B ≃ q.val.asIdeal.primesOver B where
  toFun R := ⟨R.val.under B, R.property.1.comap _, ⟨(originalPoint_under q R).symm⟩⟩
  invFun R := by
    have := R.property.1
    have := R.property.2
    let M := Algebra.algebraMapSubmonoid B q.val.asIdeal.primeCompl
    have hdis : Disjoint (M : Set B) R.val := Ideal.disjoint_primeCompl_of_liesOver R.val q.val.asIdeal
    refine ⟨R.val.map (algebraMap B (Stage q B)),
      IsLocalization.isPrime_of_isPrime_disjoint M _ _ R.property.1 hdis, ?_⟩
    change (R.val.map _).LiesOver (IsLocalRing.maximalIdeal (Base q))
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q.val.asIdeal (Base q)]
    exact IsLocalization.liesOver_of_isPrime_of_disjoint q.val.asIdeal.primeCompl M q.val.asIdeal hdis
  left_inv R := Subtype.ext (IsLocalization.map_under (Algebra.algebraMapSubmonoid B q.val.asIdeal.primeCompl) (Stage q B) R.val)
  right_inv R := by
    have := R.property.2
    exact Subtype.ext (IsLocalization.under_map_of_isPrime_disjoint
      (Algebra.algebraMapSubmonoid B q.val.asIdeal.primeCompl) _ R.property.1
        (Ideal.disjoint_primeCompl_of_liesOver R.val q.val.asIdeal))

/-- Residue degrees in the localized fibre are the degrees of the original
height-one residue-field extensions. -/
theorem inertiaDeg_originalPoint : Q.val.inertiaDeg (Base q) = (originalPoint q Q).val.asIdeal.inertiaDeg A := by
  have := Q.property.1
  have h1 := Ideal.inertiaDeg_tower (R := A) (Q.val.under B) Q.val
  have h2 := Ideal.inertiaDeg_tower (R := A) (Q.val.under (Base q)) Q.val
  rw [inertiaDeg_localization (Algebra.algebraMapSubmonoid B q.1.asIdeal.primeCompl) Q.val, mul_one] at h1
  rw [inertiaDeg_localization q.1.asIdeal.primeCompl (Q.val.under (Base q)), one_mul] at h2
  exact h2.symm.trans h1

private theorem nat_le_ord {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : HeightOneSpectrum R) (a : R) (ha : a ≠ 0) (n : ℕ) :
    (n : ℤ) ≤ ord P a ↔ a ∈ P.asIdeal ^ n := by
  rw [← P.intValuation_le_pow_iff_mem, ← WithZero.log_le_log (P.intValuation_ne_zero _ ha)
    WithZero.exp_ne_zero, WithZero.log_exp, ord]
  omega

variable [IsNoetherianRing B]

/-- Pulling a function to the semilocal model and taking its order agrees
with its normalized order in the DVR of the contracted affine divisor. -/
theorem order_originalPoint (z : B) (hz : z ≠ 0) :
    ord (above (closedPoint q) Q) (algebraMap B (Stage q B) z) =
      ord (closedPoint (originalPoint q Q)) (algebraMap B (Base (originalPoint q Q)) z) := by
  let U := Base (originalPoint q Q)
  let T := Localization.AtPrime Q.val
  let q' := originalPoint q Q
  let e : U ≃ₐ[B] T := IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    (Algebra.algebraMapSubmonoid B q.1.asIdeal.primeCompl) Q.val
  have hmax : Q.val.IsMaximal := Q.property.1.isMaximal (above (closedPoint q) Q).ne_bot
  have hmem (n : ℕ) : algebraMap B (Stage q B) z ∈ Q.val^n ↔
      algebraMap B U z ∈ (IsLocalRing.maximalIdeal U)^n := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal_pow Q.val T n, Ideal.mem_under,
      ← IsScalarTower.algebraMap_apply B (Stage q B) T, ← e.commutes z,
      ← IsLocalRing.map_ringEquiv_maximalIdeal e.toRingEquiv, ← Ideal.map_pow]
    exact Ideal.apply_mem_of_equiv_iff
  have hz₁ : algebraMap B (Stage q B) z ≠ 0 := (map_ne_zero_iff _
    (FaithfulSMul.algebraMap_injective B (Stage q B))).mpr hz
  have hz₂ : algebraMap B U z ≠ 0 := (map_ne_zero_iff _
    (IsLocalization.injective _ q'.val.asIdeal.primeCompl_le_nonZeroDivisors)).mpr hz
  have H (n : ℕ) : (n : ℤ) ≤ ord (above (closedPoint q) Q) (algebraMap B (Stage q B) z) ↔
      (n : ℤ) ≤ ord (closedPoint q') (algebraMap B U z) :=
    (nat_le_ord _ _ hz₁ n).trans <| (hmem n).trans (nat_le_ord (closedPoint q') _ hz₂ n).symm
  have h₁ := (nat_le_ord (above (closedPoint q) Q) _ hz₁ 0).mpr (by simp)
  have h₂ := (nat_le_ord (closedPoint q') _ hz₂ 0).mpr (by simp)
  have a := H (ord (above (closedPoint q) Q) (algebraMap B (Stage q B) z)).toNat
  have b := H (ord (closedPoint q') (algebraMap B U z)).toNat
  change ord (above (closedPoint q) Q) (algebraMap B (Stage q B) z) = ord (closedPoint q') (algebraMap B U z)
  omega

end
end HereditaryAtomicity.PrimeCounterexample.MixedAffineDivisors

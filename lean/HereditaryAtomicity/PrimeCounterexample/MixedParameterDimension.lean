import HereditaryAtomicity.PrimeCounterexample.MixedDimension
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.Localization.Integral

/-! # Dimension of the open cubic parameter space

Noether normalization computes the dimension of an affine domain over an
arbitrary field from its transcendence degree. Localizing at a nonzero
coefficient polynomial retains every member of the coordinate transcendence
basis. The same dimension holds for a faithful finite algebra over this open.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedParameterDimension

/-- The numerical Krull dimension and transcendence degree of a finitely
generated domain over a field agree. -/
theorem exists_dimension_eq_trdeg (k R : Type*) [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] :
    ∃ n : ℕ, ringKrullDim R = n ∧ Algebra.trdeg k R = n := by
  obtain ⟨n, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg k R
  refine ⟨n, ringKrullDim_of_mvPolynomial_seed n k R g.toRingHom hg hi, ?_⟩
  let P := MvPolynomial (Fin n) k
  let := g.toRingHom.toAlgebra
  let : IsScalarTower k P R := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  let : Algebra.IsIntegral P R := algebraMap_isIntegral_iff.mp hi
  let : FaithfulSMul P R := (faithfulSMul_iff_algebraMap_injective ..).mpr hg
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin n) k).algebraMap_comp (A := R)
  simpa using hb.lift_cardinalMk_eq_trdeg.symm

/-- Every nonempty principal open in affine n-space has dimension n. -/
theorem ringKrullDim_away_mvPolynomial {k : Type*} [Field k] {n : ℕ}
    (p : MvPolynomial (Fin n) k) (hp : p ≠ 0) :
    ringKrullDim (Localization.Away p) = n := by
  let P := MvPolynomial (Fin n) k
  let A := Localization.Away p
  have hinj : Function.Injective (algebraMap P A) :=
    IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors hp)
  let : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A
    (powers_le_nonZeroDivisors_of_noZeroDivisors hp)
  let : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective ..).mpr hinj
  let : Algebra.IsAlgebraic P A := IsLocalization.isAlgebraic _ (Submonoid.powers p)
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin n) k).algebraMap_comp (A := A)
  have ht : Algebra.trdeg k A = n := by simpa using hb.lift_cardinalMk_eq_trdeg.symm
  obtain ⟨s,hd,hs⟩ := exists_dimension_eq_trdeg k A
  have he : s = n := by exact_mod_cast hs.symm.trans ht
  rw [he] at hd
  exact hd

/-- The four cubic coefficients give dimension four on every nonempty principal open. -/
theorem ringKrullDim_cubic_open {k : Type*} [Field k] (p : MvPolynomial (Fin 4) k) (hp : p ≠ 0) :
    ringKrullDim (Localization.Away p) = 4 := ringKrullDim_away_mvPolynomial p hp

/-- A finite algebra faithful over the coordinate ring of the open has the
same dimension. -/
theorem ringKrullDim_finite_faithful {k B : Type*} [Field k] [CommRing B] {n : ℕ}
    (p : MvPolynomial (Fin n) k) (hp : p ≠ 0) [Algebra (Localization.Away p) B]
    [Module.Finite (Localization.Away p) B] [FaithfulSMul (Localization.Away p) B] :
    ringKrullDim B = n := by
  rw [← ringKrullDim_eq_of_integral_injective (algebraMap (Localization.Away p) B)
    (FaithfulSMul.algebraMap_injective ..) (algebraMap_isIntegral_iff.mpr inferInstance)]
  exact ringKrullDim_away_mvPolynomial p hp

end HereditaryAtomicity.PrimeCounterexample.MixedParameterDimension

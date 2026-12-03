import HereditaryAtomicity.DVRBase.ArithmeticConcreteClients
import HereditaryAtomicity.DVRBase.CommonSupportClients
import HereditaryAtomicity.FractionFieldImageSupport

/-!
# Common-support chains over a transcendence-degree-one prime field

The common-support chain is instantiated at the first original ratio. The actual
arithmetic DVR, its algebraicity, and its containment in every selected stalk
are constructed from transcendence degree one. The support may be infinite.
The completed UC certificate returns to the original source intersection.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase

section Embedded
variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p]

local instance commonSupportCoordinateAlgebra : Algebra (ZMod p) K := ZMod.algebra K p

variable (D : Subring K) [IsFractionRing D K]

local instance commonSupportSourceChar : CharP D p := D.subtype.charP D.subtype_injective p
local instance commonSupportSourceAlgebra : Algebra (ZMod p) D := ZMod.algebra D p
local instance commonSupportSourceSMul : SMul (ZMod p) D :=
  (commonSupportSourceAlgebra p D).toSMul
local instance commonSupportSourceTower : IsScalarTower (ZMod p) D K :=
  IsScalarTower.of_algebraMap_eq fun a =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod p) K)
      ((algebraMap D K).comp (algebraMap (ZMod p) D))) a

/-- A nonzero source chain whose ratios have one fixed nonempty maximal
support contradicts hereditary atomicity in characteristic p and
transcendence degree one. No DVR, valuation, normality, dimension, Picard,
finite-character, or support-finiteness hypothesis remains. -/
theorem primeField_common_support_not_hereditarilyAtomic
    (htr : Algebra.trdeg (ZMod p) K = 1)
    (U : Set (MaximalSpectrum D)) (hU : U.Nonempty)
    (x t : ℕ → D) (hx : ∀ n, x n ≠ 0)
    (hstep : ∀ n, x n = x (n + 1) * t n)
    (hsupport : ∀ n (Q : MaximalSpectrum D), t n ∈ Q.asIdeal ↔ Q ∈ U) :
    ¬ Factorization.IsHereditarilyAtomic D := by
  have ht0 : t 0 ≠ 0 := by
    intro hz
    exact hx 0 (by rw [hstep 0, hz, mul_zero])
  have htnu : ¬ IsUnit (t 0) := by
    obtain ⟨M, hM⟩ := hU
    intro hu
    exact M.isMaximal.ne_top
      (M.asIdeal.eq_top_of_isUnit_mem ((hsupport 0 M).mpr hM) hu)
  obtain ⟨_, O, πO, _, hDVR, hAlg, hπeq, hπirr, hOA⟩ :=
    exists_arithmetic_source_base_of_trdeg_one (ZMod p) D htr (t 0) ht0 htnu
  let := hDVR
  let := hAlg
  have hπD : (πO : K) ∈ D := by rw [hπeq]; exact (t 0).property
  have hπt : (⟨(πO : K), hπD⟩ : D) = t 0 := Subtype.ext hπeq
  exact common_support_not_hereditarilyAtomic D O U hU
    (fun Q hQ => hOA Q ((hsupport 0 Q).mpr hQ)) πO hπirr hπD
    (fun Q hQ => by rw [hπt]; exact (hsupport 0 Q).mpr hQ)
    x t hx hstep hsupport

end Embedded

section Abstract
variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R] [CharP R p]

local instance commonSupportFractionChar : CharP (FractionRing R) p :=
  IsFractionRing.charP_of_isFractionRing R p
local instance commonSupportFractionAlgebra : Algebra (ZMod p) (FractionRing R) :=
  ZMod.algebra (FractionRing R) p
local instance commonSupportFractionSMul : SMul (ZMod p) (FractionRing R) :=
  (commonSupportFractionAlgebra p).toSMul

/-- Original-domain GLpU: a strict nonzero chain with a fixed nonempty
maximal support is incompatible with hereditary atomicity when the
characteristic-p fraction field has transcendence degree one. The proof
passes through the literal fraction-field image and preserves every
original maximal support exactly. -/
theorem common_support_not_hereditarilyAtomic_of_trdeg_one
    (htr : Algebra.trdeg (ZMod p) (FractionRing R) = 1)
    (U : Set (MaximalSpectrum R)) (hU : U.Nonempty)
    (x t : ℕ → R) (hx : ∀ n, x n ≠ 0)
    (hstep : ∀ n, x n = x (n + 1) * t n)
    (hsupport : ∀ n (Q : MaximalSpectrum R), t n ∈ Q.asIdeal ↔ Q ∈ U) :
    ¬ Factorization.IsHereditarilyAtomic R := by
  let K := FractionRing R
  let D : Subring K := (algebraMap R K).range
  let : IsFractionRing D K := isFractionRing_fractionImage R K
  let e : R ≃+* D := fractionImageEquiv R K
  let U' : Set (MaximalSpectrum D) := maximalSpectrumEquivOfRingEquiv e '' U
  have hU' : U'.Nonempty := hU.image (maximalSpectrumEquivOfRingEquiv e)
  have hx' : ∀ n, e (x n) ≠ 0 := by
    intro n hn
    exact hx n (e.injective (hn.trans (map_zero e).symm))
  have hstep' : ∀ n, e (x n) = e (x (n + 1)) * e (t n) := by
    intro n
    simpa only [map_mul] using congrArg e (hstep n)
  have hsupport' : ∀ n (Q : MaximalSpectrum D), e (t n) ∈ Q.asIdeal ↔ Q ∈ U' :=
    common_support_of_ringEquiv e U t hsupport
  intro hHA
  exact primeField_common_support_not_hereditarilyAtomic p D htr U' hU'
    (fun n => e (x n)) (fun n => e (t n)) hx' hstep' hsupport'
    (hereditarilyAtomic_fractionImage R K hHA)

end Abstract
end HereditaryAtomicity.DVRBase

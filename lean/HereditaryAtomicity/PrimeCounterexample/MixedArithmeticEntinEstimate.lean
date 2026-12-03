import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTwistMass
import HereditaryAtomicity.PrimeCounterexample.MixedUniformTwistMass
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedRationalOpen

/-! # Entin estimate from fixed arithmetic twists of the tagged family -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

open Polynomial Module MixedTaggedGeometricChart MixedTaggedBaseRationalPoints MixedTaggedSheetTransport
open MixedChebotarevTwists MixedOrbitRootFrobenius MixedSpecialization MixedFrobeniusDensity
open scoped Polynomial TensorProduct
noncomputable section

variable {K E I J : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Fintype I] [Fintype J] {r d : I → ℕ} (D : Family K E I J r d)
  (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Algebra K F] [Algebra E Ω] [Algebra F Ω]
  (L H : I → Type*) [∀ i, Field (L i)] [∀ i, Finite (L i)] [∀ i, Algebra K (L i)]
  [∀ i, Algebra (L i) E] [∀ i, IsScalarTower K (L i) E]
  [∀ i, Field (H i)] [∀ i, Finite (H i)] [∀ i, Algebra F (H i)]
  [∀ i, FiniteDimensional F (H i)] [∀ i, IsGalois F (H i)]
  [∀ i, Algebra (L i) (H i)] [∀ i, Algebra (H i) Ω] [∀ i, IsScalarTower F (H i) Ω]
  (hr : ∀ i, finrank K (L i) = r i+1) (hs : ∀ i, finrank F (H i) = r i+1)
  (e w : (i : I) → L i) (h : (i : I) → J → L i)

local notation "G₀" => growingGraph L H e w h D.slot D.m D.n
local notation "A₀" => family D.e D.w D.h D.slot D.m D.n

variable (hN : finrank K F ≡ 1 [MOD finrank K E])
  (hc : ∀ i (t : L i), algebraMap E Ω (algebraMap (L i) E t) =
    algebraMap (H i) Ω (algebraMap (L i) (H i) t))
  (he : D.e = conjugate r L hr e) (hw : D.w = conjugate r L hr w)
  (hh : ∀ s j, D.h s j = conjugate r L hr (fun i => h i j) s)

variable [Fintype Ω] [Algebra K Ω] [IsScalarTower K E Ω] [IsScalarTower K F Ω]
  [Nontrivial D.ParameterRing] [kchart : Algebra K D.SheetRing]
  [@IsScalarTower K D.ParameterRing D.SheetRing Algebra.toSMul
    (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul kchart.toSMul]
  [echart : Algebra E D.SheetRing]
  [@IsScalarTower E D.ParameterRing D.SheetRing Algebra.toSMul
    (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul echart.toSMul]
  [@IsScalarTower K E D.SheetRing Algebra.toSMul echart.toSMul kchart.toSMul]

include hr hs hN hc he hw hh in
open Classical in
/-- Uniform upper estimates for the fixed twists give the quantitative
irreducible-specialization bound for each sufficiently large field in the
chosen progression. The threshold uses only the splitting model over K. -/
theorem entin_of_slice_upper (p : ℕ) [Fact p.Prime] [CharP F p]
    (g A : MixedNumberedFrameMass.Twists r d → ℕ)
    (period : ∀ v, nextNumber r d v ^ finrank K E = 1)
    (hdeg : ∀ i, (if e i = 0 then D.n else D.m+D.n) = d i)
    (hΩ : ∀ (c : SquarefreeCubics (fun i => orbitPolynomial F (G₀ i))) (i : I),
      (((orbitPolynomial F (G₀ i)).eval (polynomial c.val)).map (algebraMap F Ω)).Splits)
    (hB : MixedUniformTwistMass.threshold p D.rationalOpenPolynomial.totalDegree g A < Nat.card F)
    (hu : ∀ v e s, Fintype.card F = p^e*s → p^e ≤ s → (g v)^2+3*g v+1 < p^e →
      Nat.card (D.Twist v (period v) →ₐ[K] F) ≤ (Fintype.card F)^4+A v*(Fintype.card F)^3*s) :
    (Nat.card F)^4 ≤ 2 * (∏ i, d i) * (irreducibleCubics (fun i => orbitPolynomial F (G₀ i))).card := by
  let count (v : MixedNumberedFrameMass.Twists r d) := Nat.card (D.Twist v (period v) →ₐ[K] F)
  let good := Nat.card (OpenTuple F Ω (jointParameter A₀))
  have mass : ∑ v, count v = Fintype.card (MixedNumberedFrameMass.Twists r d) * good :=
    D.sum_twist_points F Ω L H hr hs e w h hN hc he hw hh period hdeg hΩ
  have open_bound := MixedUniformTwistMass.openTuple_mass (E := E) (F := F) (Ω := Ω)
    D.rationalOpenPolynomial D.rationalOpenPolynomial_ne_zero
  rw [D.map_rationalOpenPolynomial] at open_bound
  apply D.entin_of_twist_points F Ω L H hr hs e w h hN hc he hw hh (period _) hdeg hΩ
  apply MixedUniformTwistMass.half_of_threshold p D.rationalOpenPolynomial.totalDegree g A F
    hB count good mass open_bound
  simpa only [Fintype.card_eq_nat_card] using hu

end
end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

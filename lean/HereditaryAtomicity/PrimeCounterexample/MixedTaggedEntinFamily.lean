import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticEntinEstimate
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticUpperData
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedVerticalIntegral
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedScalarTowers

/-! # Uniform quantitative Entin bound for the actual fixed tagged family -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

open Polynomial Module MixedTaggedGeometricChart MixedTaggedSheetTransport
open MixedChebotarevTwists MixedSpecialization MixedFrobeniusDensity
open scoped Polynomial TensorProduct

attribute [local instance] MvPolynomial.algebraMvPolynomial
attribute [local instance 2000] Algebra.toModule Algebra.toSMul

variable {K E I J : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Fintype I] [Fintype J] {r d : I → ℕ} (D : Family K E I J r d) [Nontrivial D.ParameterRing]
  (L : I → Type*) [∀ i, Field (L i)] [∀ i, Finite (L i)] [∀ i, Algebra K (L i)]
  [∀ i, Algebra (L i) E] [∀ i, IsScalarTower K (L i) E]
  (hr : ∀ i, finrank K (L i) = r i+1)
  (e w : (i : I) → L i) (h : (i : I) → J → L i)

open Classical in
/-- All sufficiently large extensions in one progression have many
irreducible cubic sections of the original descended orbit polynomials.
The fixed cutoff is independent of the growing field, its residue fields
and the auxiliary field used for counting roots. -/
theorem exists_entin_cutoff (p : ℕ) [Fact p.Prime] [CharP K p]
    (htags : Function.Injective D.h) (hslot : Function.Injective D.slot)
    (hm : 0 < D.m) (hslot_low : ∀ j, 6 < D.slot j)
    (period : ∀ v, nextNumber r d v ^ finrank K E = 1)
    (he : D.e = conjugate r L hr e) (hw : D.w = conjugate r L hr w)
    (hh : ∀ s j, D.h s j = conjugate r L hr (fun i => h i j) s)
    (hdeg : ∀ i, (if e i = 0 then D.n else D.m+D.n) = d i) :
    ∃ B : ℕ, ∀ (F Ω : Type*) [Field F] [Fintype F] [Algebra K F] [CharP F p]
      [Field Ω] [Fintype Ω] [Algebra K Ω] [Algebra E Ω] [Algebra F Ω]
      [IsScalarTower K E Ω] [IsScalarTower K F Ω]
      (H : I → Type*) [∀ i, Field (H i)] [∀ i, Finite (H i)] [∀ i, Algebra F (H i)]
      [∀ i, FiniteDimensional F (H i)] [∀ i, IsGalois F (H i)]
      [∀ i, Algebra (L i) (H i)] [∀ i, Algebra (H i) Ω] [∀ i, IsScalarTower F (H i) Ω],
      (∀ i, finrank F (H i) = r i+1) → finrank K F ≡ 1 [MOD finrank K E] →
      (∀ i (x : L i), algebraMap E Ω (algebraMap (L i) E x) =
        algebraMap (H i) Ω (algebraMap (L i) (H i) x)) →
      (∀ (c : SquarefreeCubics (fun i => orbitPolynomial F (growingGraph L H e w h D.slot D.m D.n i))) i,
        (((orbitPolynomial F (growingGraph L H e w h D.slot D.m D.n i)).eval (polynomial c.val)).map
          (algebraMap F Ω)).Splits) →
      B < Nat.card F →
      (Nat.card F)^4 ≤ 2 * (∏ i, d i) *
        (irreducibleCubics (fun i => orbitPolynomial F (growingGraph L H e w h D.slot D.m D.n i))).card := by
  classical
  let S := MixedSlopeCoefficientChart.Slopes K
  let T := FractionRing S
  let Z := AlgebraicClosure T
  let : Algebra S Z := .compHom Z (algebraMap S T)
  let : IsScalarTower S T Z := .of_algebraMap_eq fun _ => rfl
  have := D.parameterCoefficientTower K
  have := D.parameterCoefficientTower E
  have := D.parameterConstantTower
  let := D.sheetAlgebra K
  let := D.sheetAlgebra E
  have := D.sheetParameterTower K
  have := D.sheetParameterTower E
  have := D.sheetConstantTower
  obtain ⟨g,A,hu⟩ := D.exists_uniform_slice_bounds period p T Z
    (fun v => D.generic_vertical_integral v (period v) htags hslot hm hslot_low T Z)
  refine ⟨MixedUniformTwistMass.threshold p D.rationalOpenPolynomial.totalDegree g A, ?_⟩
  intro F Ω _ _ _ _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ hH hN hc hΩ hB
  exact D.entin_of_slice_upper F Ω L H hr hH e w h hN hc he hw hh p g A period hdeg hΩ hB
    (fun v => hu v F)

end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

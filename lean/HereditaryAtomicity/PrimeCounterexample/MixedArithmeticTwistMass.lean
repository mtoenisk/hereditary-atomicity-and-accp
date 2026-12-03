import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticOrbitComparison
import HereditaryAtomicity.PrimeCounterexample.MixedNumberedFrameMass

/-! # Joint-open mass of all the descended tagged affine twists -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

open Polynomial Module MixedTaggedGeometricChart MixedTaggedBaseRationalPoints MixedTaggedSheetTransport
open MixedChebotarevTwists MixedOrbitRootFrobenius MixedSpecialization MixedFrobeniusDensity
open scoped Polynomial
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
/-- Each tuple in the joint discriminant open supports one full set of
geometric numberings. Partitioning those numberings among the twists gives
the exact sum of the rational point counts of the actual fixed algebras. -/
theorem sum_twist_points
    (period : ∀ v, nextNumber r d v ^ finrank K E = 1)
    (hdeg : ∀ i, (if e i = 0 then D.n else D.m+D.n) = d i)
    (hΩ : ∀ (c : SquarefreeCubics (fun i => orbitPolynomial F (G₀ i))) (i : I),
      (((orbitPolynomial F (G₀ i)).eval (polynomial c.val)).map (algebraMap F Ω)).Splits) :
    ∑ v : MixedNumberedFrameMass.Twists r d, Nat.card (D.Twist v (period v) →ₐ[K] F) =
      Fintype.card (MixedNumberedFrameMass.Twists r d) * Nat.card (OpenTuple F Ω (jointParameter A₀)) := by
  classical
  let C := OpenTuple F Ω (jointParameter A₀)
  let Y (a : C) (i : I) (j : Fin (r i+1)) : Type _ :=
    (residueFactor F L H hs e w h D.slot D.m D.n a.val ⟨i,j⟩).rootSet Ω
  let Fr (a : C) (i : I) (j : Fin (r i+1)) : Y a i j ≃ Y a i (j+1) :=
    D.residueFactorFrobenius F Ω L H hs e w h a.val i j
  let : Fintype C := Fintype.ofFinite C
  have numbered (a : C) : Nonempty (MixedNumberedFrameMass.Numberings r d Y a) :=
    ⟨D.residueFactorNumbering F Ω L H hr hs e w h hN hc he hw hh hdeg hΩ a⟩
  refine Eq.trans (Finset.sum_congr rfl (fun v _ => ?_))
    (MixedNumberedFrameMass.sum_card_numberedFrames r d Y Fr numbered)
  apply Nat.card_congr
  refine (D.pointsEquivResidueFrames F Ω L H hr hs e w h v (period v) hN hc he hw hh hdeg).trans
    (Equiv.sigmaCongrRight fun a => Equiv.subtypeEquivRight fun u => ?_)
  constructor
  · intro hu i j x
    exact Subtype.ext (hu i j x)
  · intro hu i j x
    exact congrArg Subtype.val (hu i j x)

end
end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

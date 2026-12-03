import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart
import HereditaryAtomicity.PrimeCounterexample.MixedPointRootOrderings
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedBaseRationalPoints
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedCoefficientComparison

/-! # Rational parameters and conjugate residue factors on the arithmetic twist -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

open Polynomial MixedTaggedGeometricChart MixedTaggedBaseRationalPoints
open MixedSemilinearLabelledChart MixedTaggedSheetTransport MixedOrbitRootFrobenius
open MixedSpecialization

variable {K E I J : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Fintype I] [Fintype J] {r d : I → ℕ} (D : Family K E I J r d)
  (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Algebra K F] [Algebra E Ω] [Algebra F Ω]

private theorem frobenius_on_growing_constants
    (hN : Module.finrank K F ≡ 1 [MOD Module.finrank K E]) (a : E) :
    FiniteField.frobeniusAlgEquivOfAlgebraic K E a = a ^ Fintype.card F := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic K E
  have h : σ ^ Module.finrank K F = σ ^ 1 := pow_eq_pow_iff_modEq.mpr (by
    simpa only [σ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] using hN)
  rw [pow_one] at h
  change σ a = _
  rw [← h, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    Module.card_eq_pow_finrank (K := K) (V := F)]

private theorem parameter_frobenius_constant (hN : Module.finrank K F ≡ 1 [MOD Module.finrank K E])
    (a : E) : D.parameterFrobenius (algebraMap E D.ParameterRing a) =
      algebraMap E D.ParameterRing (a ^ Fintype.card F) := by
  rw [← frobenius_on_growing_constants F hN a]
  exact baseEquiv_C D.e D.w D.h D.slot D.m D.n _ _ D.e_next D.w_next D.h_next a

/-- The actual coefficient action on the splitting chart fixes precisely
the rational tuples in its principal open. -/
def parameterPointsEquiv (hN : Module.finrank K F ≡ 1 [MOD Module.finrank K E]) :
    Compatible F Ω (openParameter D.e D.w D.h D.slot D.m D.n) D.parameterFrobenius.toRingHom ≃
    OpenTuple F Ω (openParameter D.e D.w D.h D.slot D.m D.n) :=
  rationalPointsEquiv F Ω _ _ (D.parameter_frobenius_constant F hN)
    (baseEquiv_X D.e D.w D.h D.slot D.m D.n _ _ D.e_next D.w_next D.h_next)

theorem parameterPointsEquiv_x (hN : Module.finrank K F ≡ 1 [MOD Module.finrank K E])
    (c : Compatible F Ω (openParameter D.e D.w D.h D.slot D.m D.n) D.parameterFrobenius.toRingHom)
    (i : Fin 4) : algebraMap F Ω ((D.parameterPointsEquiv F Ω hN c).val i) =
      c.val (algebraMap (Coeff E) D.ParameterRing (MvPolynomial.X i)) :=
  rationalPointsEquiv_coord F Ω _ _ _ _ c i

section ActualFactors

variable (L H : I → Type*) [∀ i, Field (L i)] [∀ i, Finite (L i)] [∀ i, Algebra K (L i)]
  [∀ i, Algebra (L i) E] [∀ i, IsScalarTower K (L i) E]
  [∀ i, Field (H i)] [∀ i, Finite (H i)] [∀ i, Algebra F (H i)]
  [∀ i, Algebra (L i) (H i)] [∀ i, Algebra (H i) Ω] [∀ i, IsScalarTower F (H i) Ω]
  (hr : ∀ i, Module.finrank K (L i) = r i + 1) (hs : ∀ i, Module.finrank F (H i) = r i + 1)
  (e w : (i : I) → L i) (h : (i : I) → J → L i)

open scoped Polynomial in
/-- The specialized orbit factor on the growing field for a rational cubic tuple. -/
abbrev residueFactor (slot : J → ℕ) (m n : ℕ) (a : Fin 4 → F) (s : Label r) : (H s.1)[X] :=
  let f := algebraMap (L s.1) (H s.1)
  let G := taggedGraph (f (e s.1)) (f (w s.1)) (f ∘ h s.1) slot m n
  let p := MixedOrdinary.cubic (a 0) (a 1) (a 2) (a 3)
  (G.eval (p.map (algebraMap F (H s.1)))).map (frobeniusLabelsOfRank F (H s.1) (hs s.1) s.2).toRingHom

/-- Comparison of the localized universal chart with the exact polynomials
whose root sets occur in the finite-field Frobenius frame count. -/
theorem factor_at_parameter (hN : Module.finrank K F ≡ 1 [MOD Module.finrank K E])
    (hc : ∀ i (t : L i), algebraMap E Ω (algebraMap (L i) E t) =
      algebraMap (H i) Ω (algebraMap (L i) (H i) t))
    (he : D.e = conjugate r L hr e) (hw : D.w = conjugate r L hr w)
    (hh : ∀ s j, D.h s j = conjugate r L hr (fun i => h i j) s)
    (c : Compatible F Ω (openParameter D.e D.w D.h D.slot D.m D.n) D.parameterFrobenius.toRingHom)
    (s : Label r) : (D.factor s).map c.val.toRingHom =
      (residueFactor F L H hs e w h D.slot D.m D.n ((D.parameterPointsEquiv F Ω hN c).val) s).map
        (algebraMap (H s.1) Ω) := by
  let b := c.val.toRingHom.comp (algebraMap (Coeff E) D.ParameterRing)
  have hC : b.comp MvPolynomial.C = algebraMap E Ω := RingHom.ext (fun t => c.val.commutes t)
  have hX (i : Fin 4) : b (MvPolynomial.X i) = algebraMap F Ω ((D.parameterPointsEquiv F Ω hN c).val i) :=
    (D.parameterPointsEquiv_x F Ω hN c i).symm
  change ((MixedTangentLineMap.universalTagged (D.e s) (D.w s) (D.h s) D.slot D.m D.n).map _).map _ = _
  rw [Polynomial.map_map, congrFun he s, congrFun hw s, show D.h s = fun j => conjugate r L hr (fun i => h i j) s from funext (hh s)]
  exact MixedTaggedCoefficientComparison.universalTagged_specialization (hc s.1) (hr s.1) (hs s.1)
    hN s.2 (e s.1) (w s.1) (h s.1) D.slot D.m D.n _ b hC hX

open Classical in
omit [Fintype I] [∀ i, Finite (L i)] in
theorem residueFactor_monicOfDegree (slot : J → ℕ) (m n : ℕ) (hn : 6 < n)
    (hslot : ∀ j, slot j < n) (a : Fin 4 → F) (s : Label r) :
    (residueFactor F L H hs e w h slot m n a s).IsMonicOfDegree
      (if e s.1 = 0 then n else m+n) := by
  let f := algebraMap (L s.1) (H s.1)
  let ι := algebraMap F (H s.1)
  let σ := frobeniusLabelsOfRank F (H s.1) (hs s.1) s.2
  have hp : (MixedOrdinary.cubic (a 0) (a 1) (a 2) (a 3)).map ι =
      MixedOrdinary.cubic (ι (a 0)) (ι (a 1)) (ι (a 2)) (ι (a 3)) := by
    simp [MixedOrdinary.cubic]
  let B := taggedFibre (f (e s.1)) (f (w s.1)) (f ∘ h s.1) slot
    (ι (a 0)) (ι (a 1)) (ι (a 2)) (ι (a 3)) m n
  have hb := taggedFibre_isMonicOfDegree (m := m) (f (e s.1)) (f (w s.1)) (f ∘ h s.1) slot
    (ι (a 0)) (ι (a 1)) (ι (a 2)) (ι (a 3)) hn hslot
  have hz : f (e s.1) = 0 ↔ e s.1 = 0 := map_eq_zero f
  change (((taggedGraph (f (e s.1)) (f (w s.1)) (f ∘ h s.1) slot m n).eval _).map σ.toRingHom).IsMonicOfDegree _
  rw [hp, taggedGraph, eval_graph_cubic]
  change (B.map σ.toRingHom).IsMonicOfDegree _
  refine ⟨(hb.monic.natDegree_map _).trans ?_, hb.monic.map _⟩
  simpa only [hz] using hb.natDegree_eq

variable [Fintype Ω] [Algebra K Ω] [IsScalarTower K E Ω] [IsScalarTower K F Ω]
  [Nontrivial D.ParameterRing] [kchart : Algebra K D.SheetRing]
  [@IsScalarTower K D.ParameterRing D.SheetRing Algebra.toSMul
    (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul kchart.toSMul]
  [echart : Algebra E D.SheetRing]
  [@IsScalarTower E D.ParameterRing D.SheetRing Algebra.toSMul
    (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul echart.toSMul]
  [@IsScalarTower K E D.SheetRing Algebra.toSMul echart.toSMul kchart.toSMul]

open Classical in
/-- On the growing-field progression the affine points of the fixed twist
are exactly the numbered roots of all specialized residue graphs above
the rational cubic tuples on the joint discriminant open. -/
def pointsEquivResidueFrames (v : ∀ i, MixedFrobeniusDensity.Coset (d i) (r i))
    (period : nextNumber r d v ^ Module.finrank K E = 1)
    (hN : Module.finrank K F ≡ 1 [MOD Module.finrank K E])
    (hc : ∀ i (t : L i), algebraMap E Ω (algebraMap (L i) E t) =
      algebraMap (H i) Ω (algebraMap (L i) (H i) t))
    (he : D.e = conjugate r L hr e) (hw : D.w = conjugate r L hr w)
    (hh : ∀ s j, D.h s j = conjugate r L hr (fun i => h i j) s)
    (hdeg : ∀ i, (if e i = 0 then D.n else D.m+D.n) = d i) :
    (D.Twist v period →ₐ[K] F) ≃
      ((a : OpenTuple F Ω (openParameter D.e D.w D.h D.slot D.m D.n)) ×
        {u : (s : Label r) → Fin (d s.1) ≃
          (residueFactor F L H hs e w h D.slot D.m D.n a.val s).rootSet Ω //
          ∀ (i : I) (j : Fin (r i+1)) (b : Fin (d i)),
            (u ⟨i,j⟩ b : Ω) ^ Fintype.card F = (u ⟨i,j+1⟩ (v i j b) : Ω)}) :=
  (D.pointsOverEquiv v period F Ω hN).trans
    (numberedCoordinatesEquiv r d D.factor D.factor_degree D.parameterFrobenius D.factor_next v H
      (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω).toRingHom (D.parameterPointsEquiv F Ω hN)
      (fun a => residueFactor F L H hs e w h D.slot D.m D.n a.val)
      (D.factor_at_parameter F Ω L H hr hs e w h hN hc he hw hh)
      (fun a s => (residueFactor_monicOfDegree F L H hs e w h D.slot D.m D.n D.large D.slots a.val s).monic)
      (fun a s => (residueFactor_monicOfDegree F L H hs e w h D.slot D.m D.n D.large D.slots a.val s).natDegree_eq.trans
        ((hdeg s.1).trans (D.factor_degree s).symm)))

end ActualFactors
end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

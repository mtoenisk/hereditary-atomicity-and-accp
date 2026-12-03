import HereditaryAtomicity.PrimeCounterexample.MixedSemilinearCyclicTwist
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedSheetTransport
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedGeometricSymmetry
import HereditaryAtomicity.PrimeCounterexample.MixedLabelledChartPointCoordinates

/-! # Fixed affine twists for the actual conjugate tagged polynomials -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart

open Polynomial MixedTaggedSheetTransport MixedFrobeniusDensity MixedSemilinearLabelledChart
open scoped Polynomial TensorProduct

variable (K E I J : Type*) [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  (r d : I → ℕ)

open Classical in
/-- The family over one splitting field, indexed by Frobenius powers within
each residue orbit. -/
structure Family where
  e : Label r → E
  w : Label r → E
  h : Label r → J → E
  slot : J → ℕ
  m : ℕ
  n : ℕ
  large : 6 < n
  slots : ∀ j, slot j < n
  degree : ∀ s, (if e s = 0 then n else m+n) = d s.1
  e_next : ∀ s, FiniteField.frobeniusAlgEquivOfAlgebraic K E (e s) = e (nextLabel r s)
  w_next : ∀ s, FiniteField.frobeniusAlgEquivOfAlgebraic K E (w s) = w (nextLabel r s)
  h_next : ∀ s j, FiniteField.frobeniusAlgEquivOfAlgebraic K E (h s j) = h (nextLabel r s) j

variable {K E I J r d}

open Classical in
/-- Construct the family from the original residue fields and the actual
coefficients of the tagged graph at each orbit. -/
def ofLabelFields (L : I → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, Finite (L i)] [∀ i, Algebra (L i) E]
    (hr : ∀ i, Module.finrank K (L i) = r i + 1)
    (e w : (i : I) → L i) (h : (i : I) → J → L i) (slot : J → ℕ)
    (m n : ℕ) (hn : 6 < n) (hs : ∀ j, slot j < n) :
    Family K E I J r (fun i => if e i = 0 then n else m+n) where
  e := conjugate r L hr e
  w := conjugate r L hr w
  h s j := conjugate r L hr (fun i => h i j) s
  slot := slot
  m := m
  n := n
  large := hn
  slots := hs
  degree s := by simp [conjugate]
  e_next := conjugate_next r L hr e
  w_next := conjugate_next r L hr w
  h_next s j := conjugate_next r L hr (fun i => h i j) s

namespace Family

open MixedTaggedGeometricChart

variable [Fintype I] [Fintype J] (D : Family K E I J r d)

abbrev ParameterRing := Base D.e D.w D.h D.slot D.m D.n
abbrev factor := localized D.e D.w D.h D.slot D.m D.n
abbrev SheetRing := MixedLabelledRootAlgebra.Chart D.factor

theorem factor_degree [Nontrivial D.ParameterRing] (s : Label r) :
    (D.factor s).natDegree = d s.1 := by
  have hm := MixedTangentLineMap.universalTagged_monicOfDegree
    (D.e s) (D.w s) (D.h s) D.slot (m := D.m) D.large D.slots
  exact (hm.monic.natDegree_map _).trans (hm.natDegree_eq.trans (D.degree s))

variable [kparam : Algebra K D.ParameterRing]
  [@IsScalarTower K (Coeff E) D.ParameterRing Algebra.toSMul
    (inferInstance : Algebra (Coeff E) D.ParameterRing).toSMul kparam.toSMul]

def parameterFrobenius : D.ParameterRing ≃ₐ[K] D.ParameterRing :=
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic K E
  AlgEquiv.ofRingEquiv (f := baseEquiv D.e D.w D.h D.slot D.m D.n σ.toRingEquiv
    (nextLabel r) D.e_next D.w_next D.h_next) fun t => by
      rw [IsScalarTower.algebraMap_apply K (Coeff E) D.ParameterRing, MvPolynomial.algebraMap_apply,
        baseEquiv_C]
      exact congrArg (fun x => algebraMap (Coeff E) D.ParameterRing (MvPolynomial.C x)) (σ.commutes t)

theorem factor_next (j : Label r) :
    (D.factor j).map D.parameterFrobenius.toRingHom = D.factor (nextLabel r j) :=
  map_localized D.e D.w D.h D.slot D.m D.n _ _ D.e_next D.w_next D.h_next j

theorem parameterFrobenius_period : D.parameterFrobenius ^ Module.finrank K E = 1 := by
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic K E
  have hF : F ^ Module.finrank K E = 1 := by
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K E]
    exact pow_orderOf_eq_one F
  have hr : F.toRingEquiv ^ Module.finrank K E = 1 := by
    ext a
    have ha := DFunLike.congr_fun hF a
    rw [RingAut.coe_pow]
    rw [AlgEquiv.coe_pow] at ha
    exact ha
  have hβ := baseEquiv_pow_eq_one D.e D.w D.h D.slot D.m D.n _ _ D.e_next D.w_next D.h_next _ hr
  ext t
  have ht := DFunLike.congr_fun hβ t
  rw [RingAut.coe_pow] at ht
  change (D.parameterFrobenius ^ Module.finrank K E) t = t
  rw [AlgEquiv.coe_pow]
  exact ht

variable [Nontrivial D.ParameterRing] (v : ∀ i, Coset (d i) (r i))

def sheetTransport : Transport D.factor D.parameterFrobenius :=
  transport r d D.factor D.factor_degree D.parameterFrobenius D.factor_next v

variable [kchart : Algebra K D.SheetRing]
    [ktower : @IsScalarTower K D.ParameterRing D.SheetRing Algebra.toSMul
      (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul kchart.toSMul]
    (period : nextNumber r d v ^ Module.finrank K E = 1)

/-- Arithmetic Frobenius on the actual simultaneous ordered-root chart. -/
def sheetFrobenius : D.SheetRing ≃ₐ[K] D.SheetRing :=
  (D.sheetTransport v).periodicEquiv Module.finrank_pos D.parameterFrobenius_period
    (transport_period r d D.factor D.factor_degree D.parameterFrobenius D.factor_next v period)

theorem sheetFrobenius_period : D.sheetFrobenius v period ^ Module.finrank K E = 1 :=
  (D.sheetTransport v).periodicEquiv_pow _ _ _

theorem sheetFrobenius_root (s : Sheet D.factor) :
    D.sheetFrobenius v period (root D.factor s) = root D.factor ((D.sheetTransport v).nextSheet s) :=
  (D.sheetTransport v).ringHom_root s

theorem sheetFrobenius_base (t : D.ParameterRing) :
    D.sheetFrobenius v period (algebraMap D.ParameterRing D.SheetRing t) =
      algebraMap D.ParameterRing D.SheetRing (D.parameterFrobenius t) :=
  (D.sheetTransport v).ringHom_base t

variable [eparam : Algebra E D.ParameterRing]
    [@IsScalarTower E (Coeff E) D.ParameterRing Algebra.toSMul
      (inferInstance : Algebra (Coeff E) D.ParameterRing).toSMul eparam.toSMul]
    [echart : Algebra E D.SheetRing]
    [etower : @IsScalarTower E D.ParameterRing D.SheetRing Algebra.toSMul
      (inferInstance : Algebra D.ParameterRing D.SheetRing).toSMul echart.toSMul]

theorem sheetFrobenius_constants (t : E) :
    D.sheetFrobenius v period (algebraMap E D.SheetRing t) =
      algebraMap E D.SheetRing (FiniteField.frobeniusAlgEquivOfAlgebraic K E t) := by
  rw [IsScalarTower.algebraMap_apply E D.ParameterRing D.SheetRing,
    IsScalarTower.algebraMap_apply E D.ParameterRing D.SheetRing, D.sheetFrobenius_base]
  apply congrArg (algebraMap D.ParameterRing D.SheetRing)
  rw [IsScalarTower.algebraMap_apply E (Coeff E) D.ParameterRing,
    IsScalarTower.algebraMap_apply E (Coeff E) D.ParameterRing]
  exact baseEquiv_C D.e D.w D.h D.slot D.m D.n _ _ D.e_next D.w_next D.h_next t

variable [@IsScalarTower K E D.SheetRing Algebra.toSMul echart.toSMul kchart.toSMul]

def action : MixedAffineDescent.Action K E D.SheetRing :=
  MixedAffineDescent.cyclicAction _ (D.sheetFrobenius_period v period)
    (D.sheetFrobenius_constants v period)

/-- The fixed K-algebra does not depend on any growing field of parameters. -/
abbrev Twist := MixedAffineDescent.fixed (D.action v period)

/-- Extending the actual arithmetic twist to any geometric splitting field
recovers the simultaneous labelled ordered-root chart. -/
def geometricEquiv (Ω : Type*) [CommRing Ω] [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω] :
    Ω ⊗[K] D.Twist v period ≃ₐ[Ω] Ω ⊗[E] D.SheetRing :=
  MixedAffineDescent.furtherBaseChangeEquiv (D.action v period) Ω

/-- The F-points of this one arithmetic model are exactly the actual
parameter values and the roots of their individual specialized factors,
numbered according to the chosen lift of the residue rotations. -/
def pointsOverEquiv (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Fintype Ω]
    [Algebra K F] [Algebra K Ω] [Algebra E Ω] [Algebra F Ω]
    [IsScalarTower K E Ω] [IsScalarTower K F Ω]
    (hN : Module.finrank K F ≡ 1 [MOD Module.finrank K E]) :
    (D.Twist v period →ₐ[K] F) ≃ FrobeniusCoordinates (E := E) D.factor
      D.parameterFrobenius.toRingHom (D.sheetTransport v).nextSheet
        (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω).toRingHom :=
  (MixedAffineDescent.cyclicPointsOverEquiv (Ω := Ω) (D.sheetFrobenius v period)
    (D.sheetFrobenius_period v period) (D.sheetFrobenius_constants v period)
    (D.sheetFrobenius_period v period) hN).trans
    (frobeniusCoordinatesEquiv D.factor (D.sheetFrobenius v period).toRingHom
      D.parameterFrobenius.toRingHom (D.sheetTransport v).nextSheet
      (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω).toRingHom
      (D.sheetFrobenius_base v period) (D.sheetFrobenius_root v period))

end Family
end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart

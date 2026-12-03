import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedPoints
import HereditaryAtomicity.PrimeCounterexample.MixedResidueProductFrames
import HereditaryAtomicity.PrimeCounterexample.MixedActualFactorFrobenius

/-! # Rational affine points of the cyclic twist and tagged cubic counts

Specializing the simultaneous tagged chart identifies the descended arithmetic
orbit products with the blocks of conjugate polynomials in its joint discriminant.
Reindexing the same numbered roots identifies rational points of the fixed
affine twist with the original arithmetic twisted frames over that open.
-/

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

/-- The original graph with its three families of coefficients embedded in
the growing residue field. -/
abbrev growingGraph (slot : J → ℕ) (m n : ℕ) (i : I) : (H i)[X][X] :=
  let f := algebraMap (L i) (H i)
  taggedGraph (f (e i)) (f (w i)) (f ∘ h i) slot m n

local notation "G₀" => growingGraph L H e w h D.slot D.m D.n
local notation "A₀" => family D.e D.w D.h D.slot D.m D.n

variable (hN : finrank K F ≡ 1 [MOD finrank K E])
  (hc : ∀ i (t : L i), algebraMap E Ω (algebraMap (L i) E t) =
    algebraMap (H i) Ω (algebraMap (L i) (H i) t))
  (he : D.e = conjugate r L hr e) (hw : D.w = conjugate r L hr w)
  (hh : ∀ s j, D.h s j = conjugate r L hr (fun i => h i j) s)

include hr hs hN hc he hw hh in
/-- Each descended orbit specializes to a divisor of the complete geometric
product, including all slots whose conjugates lie in the other base fields. -/
theorem growingOrbit_dvd_geometric (a : Fin 4 → F) (i : I) :
    (((orbitPolynomial F (G₀ i)).eval (polynomial (tupleCubic a))).map (algebraMap F Ω)) ∣
      (∏ s, A₀ s).map (MvPolynomial.aeval (R := E) (fun v => algebraMap F Ω (a v))).toRingHom := by
  let b := (MvPolynomial.aeval (R := E) (fun v => algebraMap F Ω (a v))).toRingHom
  rw [Polynomial.map_prod]
  apply orbit_dvd_joint_conjugates H G₀ hs
  intro s
  have hC : b.comp MvPolynomial.C = algebraMap E Ω := RingHom.ext (fun t => MvPolynomial.aeval_C _ t)
  have hX (j : Fin 4) : b (MvPolynomial.X j) = algebraMap F Ω (a j) := MvPolynomial.aeval_X _ _
  change (MixedTangentLineMap.universalTagged (D.e s) (D.w s) (D.h s) D.slot D.m D.n).map b = _
  rw [he, hw, show D.h s = fun j => conjugate r L hr (fun i => h i j) s from funext (hh s)]
  exact MixedTaggedCoefficientComparison.universalTagged_specialization (hc s.1) (hr s.1) (hs s.1)
    hN s.2 (e s.1) (w s.1) (h s.1) D.slot D.m D.n a b hC hX

/-- On the actual growing residue field, adjacent factor roots are related by
the qth power automorphism of the common overfield. -/
def residueFactorFrobenius [Fintype Ω] (a : Fin 4 → F) (i : I) (j : Fin (r i+1)) :
    (residueFactor F L H hs e w h D.slot D.m D.n a ⟨i,j⟩).rootSet Ω ≃
      (residueFactor F L H hs e w h D.slot D.m D.n a ⟨i,j+1⟩).rootSet Ω :=
  factorFrobenius (hs i) ((G₀ i).eval ((polynomial (tupleCubic a)).map (algebraMap F (H i)))) j

include hr hs hN hc he hw hh in
open Classical in
/-- Every geometric factor over every rational cubic in the joint open has
an ordering of exactly its prescribed number of sheets. -/
def residueFactorNumbering [Fintype Ω]
    (hdeg : ∀ i, (if e i = 0 then D.n else D.m+D.n) = d i)
    (hΩ : ∀ (c : SquarefreeCubics (fun i => orbitPolynomial F (G₀ i))) (i : I),
      (((orbitPolynomial F (G₀ i)).eval (polynomial c.val)).map (algebraMap F Ω)).Splits)
    (a : OpenTuple F Ω (jointParameter A₀)) (s : Label r) :
    Fin (d s.1) ≃ (residueFactor F L H hs e w h D.slot D.m D.n a.val s).rootSet Ω := by
  let divis (v : OpenTuple F Ω (jointParameter A₀)) := fun i =>
    D.growingOrbit_dvd_geometric F Ω L H hr hs e w h hN hc he hw hh v.val i
  let c := jointOpenCubic (fun i => orbitPolynomial F (G₀ i)) A₀
    (family_monic D.e D.w D.h D.slot D.m D.n D.large D.slots) divis a
  have hQdeg : ((G₀ s.1).eval ((polynomial c.val).map (algebraMap F (H s.1)))).natDegree = d s.1 := by
    have ht := (residueFactor_monicOfDegree F L H hs e w h D.slot D.m D.n D.large D.slots a.val s).natDegree_eq
    change (((G₀ s.1).eval ((polynomial c.val).map _)).map _).natDegree = _ at ht
    exact (natDegree_map _).symm.trans (ht.trans (hdeg s.1))
  exact conjugateRootNumbering (MixedOrbitRootLabels.specialization_isOrbitProduct
    (G₀ s.1) (polynomial c.val)) (c.property.2 s.1) (hΩ c s.1) (hs s.1) hQdeg s.2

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
/-- The affine rational points of the cyclic twist are exactly the tagged
arithmetic frames above the joint geometric discriminant open. -/
def pointsEquivJointOpenOrbit (period : nextNumber r d (fun _ => cyclicEdges) ^ finrank K E = 1)
    (hdeg : ∀ i, (if e i = 0 then D.n else D.m+D.n) = d i)
    (hΩ : ∀ (c : SquarefreeCubics (fun i => orbitPolynomial F (G₀ i))) (i : I),
      (((orbitPolynomial F (G₀ i)).eval (polynomial c.val)).map (algebraMap F Ω)).Splits) :
    (D.Twist (fun _ => cyclicEdges) period →ₐ[K] F) ≃
      {z : orbitCubicTwist (K := F) H G₀ d // onJointOpen (Ω := Ω) _ A₀ z.1} := by
  let divis (a : OpenTuple F Ω (jointParameter A₀)) := fun i =>
    D.growingOrbit_dvd_geometric F Ω L H hr hs e w h hN hc he hw hh a.val i
  let mon := family_monic D.e D.w D.h D.slot D.m D.n D.large D.slots
  exact (D.pointsEquivResidueFrames F Ω L H hr hs e w h (fun _ => cyclicEdges) period
    hN hc he hw hh hdeg).trans <| (Equiv.sigmaCongrRight fun a =>
      actualCyclicFramesEquiv H G₀ hs d (jointOpenCubic _ A₀ mon divis a)).trans
    (jointOpenOrbitEquiv A₀ mon H G₀ d divis hΩ)

include hr hs hN hc he hw hh in
open Classical in
/-- The original arithmetic orbit count bounds all rational points of this
fixed affine model with no exceptional-set error in the comparison. -/
theorem card_twist_points_le_orbitCubicTwist (period : nextNumber r d (fun _ => cyclicEdges) ^ finrank K E = 1)
    (hdeg : ∀ i, (if e i = 0 then D.n else D.m+D.n) = d i)
    (hΩ : ∀ (c : SquarefreeCubics (fun i => orbitPolynomial F (G₀ i))) (i : I),
      (((orbitPolynomial F (G₀ i)).eval (polynomial c.val)).map (algebraMap F Ω)).Splits) :
    Nat.card (D.Twist (fun _ => cyclicEdges) period →ₐ[K] F) ≤ Nat.card (orbitCubicTwist (K := F) H G₀ d) := by
  let eq := D.pointsEquivJointOpenOrbit F Ω L H hr hs e w h hN hc he hw hh period hdeg hΩ
  let O i := orbitPolynomial F (G₀ i)
  let : Fintype (SquarefreeCubics O) := Fintype.ofFinite _
  let T (c : SquarefreeCubics O) (i : I) :=
    orbitRootTwist (MixedOrbitRootLabels.specialization_isOrbitProduct (G₀ i) (polynomial c.val))
      (c.property.2 i) (d i)
  have (c : SquarefreeCubics O) (i : I) : Finite (T c i) := finiteOrbitRootTwist _ _ _
  let : Finite (orbitCubicTwist (K := F) H G₀ d) :=
    inferInstanceAs (Finite ((c : SquarefreeCubics O) × ((i : I) → T c i)))
  exact Nat.card_le_card_of_injective _ (Subtype.val_injective.comp eq.injective)

include hr hs hN hc he hw hh in
open Classical in
/-- A half-main-term lower bound on the rational points of the fixed affine
twist implies the Entin premise on the original tagged orbit polynomials. -/
theorem entin_of_twist_points (period : nextNumber r d (fun _ => cyclicEdges) ^ finrank K E = 1)
    (hdeg : ∀ i, (if e i = 0 then D.n else D.m+D.n) = d i)
    (hΩ : ∀ (c : SquarefreeCubics (fun i => orbitPolynomial F (G₀ i))) (i : I),
      (((orbitPolynomial F (G₀ i)).eval (polynomial c.val)).map (algebraMap F Ω)).Splits)
    (hlower : (Nat.card F)^4 ≤ 2 * Nat.card (D.Twist (fun _ => cyclicEdges) period →ₐ[K] F)) :
    (Nat.card F)^4 ≤ 2 * (∏ i, d i) * (irreducibleCubics (fun i => orbitPolynomial F (G₀ i))).card := by
  classical
  let a i := algebraMap (L i) (H i) (e i)
  let b i := algebraMap (L i) (H i) (w i)
  let z i j := algebraMap (L i) (H i) (h i j)
  have eqd (i : I) : (if a i = 0 then D.n else D.m+D.n) = d i := by
    simpa only [a, map_eq_zero] using hdeg i
  have hc' := card_tagged_cubic_twist (K := F) H a b z D.slot D.large D.slots (m := D.m)
  dsimp only at hc'
  simp_rw [eqd] at hc'
  have le := D.card_twist_points_le_orbitCubicTwist F Ω L H hr hs e w h hN hc he hw hh period hdeg hΩ
  calc
    _ ≤ 2 * Nat.card (orbitCubicTwist (K := F) H G₀ d) := hlower.trans (Nat.mul_le_mul_left 2 le)
    _ = _ := by
      change 2 * Nat.card (orbitCubicTwist (K := F) H (taggedOrbitGraphs H a b z D.slot D.m D.n) d) = _
      rw [hc']
      change 2 * ((irreducibleCubics (fun i => orbitPolynomial F (G₀ i))).card * ∏ i, d i) = _
      ac_rfl

end
end HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart.Family

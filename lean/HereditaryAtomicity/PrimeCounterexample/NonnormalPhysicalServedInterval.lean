import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalCoverContinuation
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalSheetImages

/-! # The served request as a firing interval on its arithmetic normalization -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField

variable {p : ℕ} [Fact p.Prime]
variable {C Ω κ : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω] [Field κ] [IsAlgClosed κ]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
attribute [local instance] Polynomial.algebra

variable {S T U : PhysicalStage p C Ω}
local notation "NS" => PhysicalNormalImage S.fields.arithmetic
local notation "NT" => PhysicalNormalImage T.fields.arithmetic
local notation "NU" => PhysicalNormalImage U.fields.arithmetic

/-- Insert one literal served row between the normalized ordinary chart
leading to its old ring and the remaining integral batch. The output
uses its own powered coordinates rather than a fresh choice of roots. -/
def ServedAt.firingInterval [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω] {i cut : ℕ} {r : RawRequest i} {h : Ω} {A : Subring Ω}
    (e z : A) (W : ServedAt r (z:Ω) h cut S T) (positive : 0<r.power)
    (x y : NS) (O : NormalizedSpacer A (NS).toSubring e x y) (tail : BatchExtension T U) :
    let inc := Subring.inclusion (W.arithmeticNormal_le.trans tail.affineNormal_le)
    let b : NT := ⟨_,T.raw_le_arithmeticNormal W.row.X_mem⟩
    let c : NT := ⟨_,T.raw_le_arithmeticNormal W.row.Y_mem⟩
    let last := Subring.inclusion tail.affineNormal_le
    FiringInterval (κ := κ) A (NU).toSubring e z (inc x) (inc y) (last b) (last c) where
  before := (NS).toSubring
  after := (NT).toSubring
  old := O.old.trans O.later
  next := W.arithmeticNormal_le
  last := tail.affineNormal_le
  tailIntegral := tail.affineNormal_integral
  endpoint := x
  ratio := y
  endpointValue := rfl
  ratioValue := rfl
  ordinary := O
  first := ⟨_,T.raw_le_arithmeticNormal W.row.X_mem⟩
  second := ⟨_,T.raw_le_arithmeticNormal W.row.Y_mem⟩
  firstValue := rfl
  secondValue := rfl
  split g hg := W.powered_sheets positive ((O.old.trans O.later) z.property) g hg

/-- Enlarge only the recorded order while keeping the very same
unpowered roots and both equations. -/
def ChosenRootRow.enlarge {L : Type*} [Field L] {p i : ℕ} {O D : Subring L} (le : O≤D)
    {z h : L} {r : RawRequest i} (W : ChosenRootRow p O z h r) : ChosenRootRow p D z h r :=
  { W with X_mem := le W.X_mem, Y_mem := le W.Y_mem }

omit [Algebra (ZMod p) C] in
/-- A chart or stage after the remaining batch still contains the
unpowered roots used by the same row of the schedule. -/
theorem ServedAt.coordinates_after_batch {i cut : ℕ} {r : RawRequest i} {z h : Ω}
    (W : ServedAt r z h cut S T) (tail : BatchExtension T U) :
    W.row.X ∈ U.fields.arithmetic ∧ W.row.Y ∈ U.fields.arithmetic :=
  ⟨tail.arithmetic ((mem_physicalNormal _).mp W.unpowered_coordinates.1).1,
    tail.arithmetic W.otherCoordinate⟩

private def FiringInterval.reindexTarget {A D D' : Subring Ω} {e z : A} {x y b c : D}
    (W : FiringInterval (κ := κ) A D e z x y b c) (eqD : D=D') (x' y' b' c' : D')
    (hx : (x:Ω)=x') (hy : (y:Ω)=y') (hb : (b:Ω)=b') (hc : (c:Ω)=c') :
    FiringInterval (κ := κ) A D' e z x' y' b' c' := by
  subst D'
  obtain rfl : x=x' := Subtype.ext hx
  obtain rfl : y=y' := Subtype.ext hy
  obtain rfl : b=b' := Subtype.ext hb
  obtain rfl : c=c' := Subtype.ext hc
  exact W

variable [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω]
/-- The root sheet predicate in the cover assembly for the physically
served row. Only its position in the chronological normalized spacer and
the finite chart preceding it enter the hypotheses. -/
theorem ServedAt.rootRowSheets_on_history [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω]
    (E : ℕ →o IntermediateField (ZMod p) Ω) (A : ℕ →o Subring Ω)
    (rings : ∀ n, A n=(normalizedInField (E n)).toSubring) [∀ n, IsDedekindDomain (A n)]
    (e : ∀ n, A n) (y : ∀ n, A (n+1)) (prod : ∀ n, e (n+1)*y n=affineStepMap A n (e n))
    (ordinary : ActiveContinuation.Branches (κ := κ) A e y) (t j : ℕ) (htj : t ≤ j)
    {i cut : ℕ} {r : RawRequest i} {h : Ω} (W : ServedAt r (e t:Ω) h cut S T)
    (positive : 0<r.power) (xp yp : NS) (O : NormalizedSpacer (A j) (NS).toSubring (e j) xp yp)
    (tail : BatchExtension T U) (finalRing : (NU).toSubring=A (j+1))
    (hx : (xp:Ω)=e (j+1)) (hy : (yp:Ω)=y j) {S₀ : Subring Ω} (F : Finset S₀)
    (f : S₀ → A t) (ef : ∀ a ∈ F, (f a:Ω)=a) (hne : e t≠0) (nf : ∀ a ∈ F, f a≠0)
    (geom : ∀ v : IsDedekindDomain.HeightOneSpectrum (A t), ∃ P : SheetPoint (A t) κ, P.place=v) :
    RootRowSheets F (normalizedEndpointZeros (e t)) (fun a v => localMultiplicity v (f a))
      (fun v => localMultiplicity v (e t)) E (fun n => (y n:Ω)) (j+1) (W.row.X^r.rootPower p) r.power := by
  let old := Subring.inclusion (A.monotone htj)
  let seed := old (e t)
  let interval := W.firingInterval (κ := κ) (e j) seed positive xp yp O tail
  let mem' (a : Ω) (ha : a ∈ T.order) : a ∈ A (j+1) :=
    finalRing ▸ tail.affineNormal_le (T.raw_le_arithmeticNormal ha)
  let b : A (j+1) := ⟨_,mem' _ W.row.X_mem⟩
  let c : A (j+1) := ⟨_,mem' _ W.row.Y_mem⟩
  let realized := interval.reindexTarget finalRing (e (j+1)) (y j) b c hx hy rfl rfl
  have product : b*c=(Subring.inclusion (A.monotone (htj.trans (Nat.le_succ j))) (e t))^r.power := by
    apply Subtype.ext
    change W.row.X^r.rootPower p*W.row.Y^r.rootPower p=(e t:Ω)^r.power
    rw [← mul_pow,W.row.product,W.row.endpoint_root]
  exact rootRowSheets_of_interval E A rings e y prod ordinary F t j htj b c r.power f ef hne nf geom realized product

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

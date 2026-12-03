import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveRun
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricImage
import HereditaryAtomicity.PrimeCounterexample.MixedUnionSize

/-! # The normalized length on the arithmetic witness of an adaptive mixed run

Extend constants at every stage to their actual increasing union. Every one of
these constants already occurs in an arithmetic stage, so the geometric union
and the arithmetic witness are literally the same subring of the ambient field.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

open MixedDivisorDegree MixedGeometricImage CharTwoCounterexample.StageUnion
open scoped IntermediateField

variable {p : ℕ} [Fact p.Prime]
variable {U : Type*} [Field U] [Algebra (ConstantClosure p) U] {S : Subring U}
    {r : ℕ} {u : Fin r → S} {ρ : Type*} [Fintype ρ] {a : ρ → S}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))

/-- The constants generated along this particular run. -/
def finalConstants : IntermediateField (ZMod p) (ConstantClosure p) := ⨆ i, V.constants i

/-- Each final constant was already present at a finite round of the same run. -/
theorem final_constant_occurs (c : V.finalConstants) : ∃ i, algebraMap (ConstantClosure p) U c.val ∈ V.ring i := by
  have hc := c.property
  change c.val ∈ ((⨆ i, V.constants i : IntermediateField (ZMod p) (ConstantClosure p)) : Set (ConstantClosure p)) at hc
  rw [IntermediateField.coe_iSup_of_directed V.constants_increasing.directed_le, Set.mem_iUnion] at hc
  obtain ⟨i,hi⟩ := hc
  exact ⟨i,(V.state i).constants ⟨c.val,hi⟩⟩

/-- Promote the final-constant images of these same arithmetic stages to
subalgebras over their common polynomial seed. -/
def geometricRings {ι : Type*} [Algebra V.finalConstants U] [Algebra (Seed ι V.finalConstants) U]
    (hs : ∀ i (s : Seed ι V.finalConstants), algebraMap (Seed ι V.finalConstants) U s ∈
      Algebra.adjoin V.finalConstants (V.ring i : Set U)) : ℕ →o Subalgebra (Seed ι V.finalConstants) U :=
  geometricTower (l := V.finalConstants) ⟨_,V.increasing⟩ hs

variable {ι : Type*} [Algebra V.finalConstants U]
    [Algebra (Seed ι V.finalConstants) U]
variable (hs : ∀ i (s : Seed ι V.finalConstants), algebraMap (Seed ι V.finalConstants) U s ∈
      Algebra.adjoin V.finalConstants (V.ring i : Set U))


/-- Identity of the geometric union with the arithmetic witness; no scalar
extension of the witness is required. -/
theorem geometricUnion_eq (compat : ∀ c : V.finalConstants,
    algebraMap V.finalConstants U c = algebraMap (ConstantClosure p) U c.val) : (CharTwoCounterexample.StageUnion.ring (V.geometricRings hs)).toSubring = V.unionRing := by
  let P : ℕ →o Subring U := ⟨_, V.increasing⟩
  have h := iSup_geometricImages P (l := V.finalConstants) (fun c => by
    obtain ⟨i,hi⟩ := V.final_constant_occurs c
    exact ⟨i, (compat c).symm ▸ hi⟩)
  let C (i : ℕ) := (Algebra.adjoin V.finalConstants (P i : Set U)).toSubring
  have hm : Monotone C := fun _ _ hij => Algebra.adjoin_mono (P.monotone hij)
  calc
    _ = ⨆ i, C i := by
      ext x
      exact (mem_ring (V.geometricRings hs)).trans (Subring.mem_iSup_of_directed hm.directed_le).symm
    _ = V.unionRing := h


variable [∀ i, IsIntegrallyClosed (V.geometricRings hs i)]
    [∀ i, Module.Finite (Seed ι V.finalConstants) (V.geometricRings hs i)]
    [∀ i, FaithfulSMul (Seed ι V.finalConstants) (V.geometricRings hs i)]

private def moveLength {P Q : Subring U} (h : P = Q) (L : NonnegativeAdditiveLength P) :
    NonnegativeAdditiveLength Q := h ▸ L


/-- The glued norm size on the literal union ring used by the arithmetic run. -/
def normalizedLength (compat : ∀ c : V.finalConstants,
    algebraMap V.finalConstants U c = algebraMap (ConstantClosure p) U c.val) : NonnegativeAdditiveLength V.unionRing :=
  moveLength (V.geometricUnion_eq hs compat) (MixedUnionSize.length (V.geometricRings hs))

def inGeometricRing (i : ℕ) (x : V.ring i) : V.geometricRings hs i :=
  ⟨(x : U), (show (x : U) ∈ Algebra.adjoin V.finalConstants (V.ring i : Set U) from
    Algebra.subset_adjoin x.property)⟩

set_option maxHeartbeats 600000 in
/-- On each original arithmetic function this very same witness computes
its degree in the finite geometric model over the final constants. -/
theorem normalizedLength_old (compat : ∀ c : V.finalConstants,
    algebraMap V.finalConstants U c = algebraMap (ConstantClosure p) U c.val) (i : ℕ) (x : V.ring i) :
    (V.normalizedLength hs compat).degree (V.intoUnion i x) =
      MixedPrincipalSize.size (ι := ι) (k := V.finalConstants) (V.geometricRings hs i)
        (V.inGeometricRing hs i x) := by
  let B := V.geometricRings hs
  let y : B i := V.inGeometricRing hs i x
  have he := V.geometricUnion_eq hs compat
  have transport (P Q : Subring U) (h : P = Q) (L : NonnegativeAdditiveLength P)
      (v : P) (w : Q) (hvw : (v : U) = w) : (moveLength h L).degree w = L.degree v := by
    subst Q
    exact congrArg L.degree (Subtype.ext hvw.symm)
  exact (transport _ _ he (MixedUnionSize.length B) (inclusion B i y) _ rfl).trans
    (MixedUnionSize.length_inclusion B i y)

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

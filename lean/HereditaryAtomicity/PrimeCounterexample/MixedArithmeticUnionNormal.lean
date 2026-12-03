import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveUnion
import HereditaryAtomicity.CharTwoCounterexample.StageUnion

/-! # Normality of the arithmetic union along the actual inclusions -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

open CharTwoCounterexample
variable {p s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {ρ : Type*} [Fintype ρ] {a : ρ → S}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))

theorem arithmetic_normal (normal : ∀ i, IsIntegrallyClosed (V.ring i)) :
    IsIntegrallyClosed V.unionRing := by
  let A : ℕ →o Subalgebra ℤ U := ⟨fun i => subalgebraOfSubring (V.ring i), V.increasing⟩
  have he : (StageUnion.ring A).toSubring = V.unionRing := by
    ext x
    exact (StageUnion.mem_ring A).trans (Subring.mem_iSup_of_directed V.increasing.directed_le).symm
  exact IsIntegrallyClosed.of_equiv (R := (StageUnion.ring A).toSubring)
    (h := StageUnion.integrallyClosed A normal) (RingEquiv.subringCongr he)

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

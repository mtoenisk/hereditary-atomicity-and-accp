import HereditaryAtomicity.PrimeCounterexample.MixedAbsoluteRunLength
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricImage

/-! # The ordinary and refinement stages of the same adaptive run

Stage `2*i` is the geometric image of arithmetic stage `i`. Stage `2*i+1`
is the image of the selected ordinary successor, before its refinement.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

open MixedDivisorDegree MixedPoints MixedPrincipalSize

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {r : ℕ} {u : Fin r → S} {ρ : Type*} [Fintype ρ] {a : ρ → S}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))
local notation "k₀" => ConstantClosure p
variable {ι : Type*} [Algebra (Seed ι (ConstantClosure p)) U]
variable (hs : ∀ i (s : Seed ι (ConstantClosure p)), algebraMap (Seed ι (ConstantClosure p)) U s ∈
    Algebra.adjoin (ConstantClosure p) (V.ring i : Set U))
/-- The given arithmetic rings after adjoining every geometric constant. -/
def absoluteRings : ℕ →o Subalgebra (Seed ι k₀) U :=
  MixedGeometricImage.geometricTower (l := k₀) ⟨_,V.increasing⟩ hs

local notation "B" => V.absoluteRings hs

/-- The geometric image of the finite ring containing the selected ordinary pair. -/
def absoluteOrdinaryRing (i : ℕ) : Subalgebra (Seed ι k₀) U :=
  MixedGeometricImage.overSeed (l := k₀) (V.round i).chosen.A (fun s =>
    Algebra.adjoin_mono (V.round i).chosen.inc (hs i s))

theorem absoluteOrdinaryRing_le_next (i : ℕ) : V.absoluteOrdinaryRing hs i ≤ B (i+1) := by
  have h : (V.round i).chosen.A ≤ V.ring (i+1) := by
    change _ ≤ (V.state (i+1)).A
    rw [V.next_eq i]
    exact (V.post i).inc
  exact (show Algebra.adjoin k₀ ((V.round i).chosen.A : Set U) ≤ Algebra.adjoin k₀ (V.ring (i+1) : Set U)
    from Algebra.adjoin_mono h)

/-- The ordinary coordinate before applying the post-ordinary refinement. -/
def absoluteOrdinaryCoordinate (i : ℕ) : V.absoluteOrdinaryRing hs i :=
  ⟨(V.y i : U), (show (V.y i : U) ∈ Algebra.adjoin k₀ ((V.round i).chosen.A : Set U)
    from Algebra.subset_adjoin (V.round i).chosen.y.property)⟩

def absoluteHalf (j : ℕ) : Subalgebra (Seed ι k₀) U :=
  if j % 2 = 0 then B (j/2) else V.absoluteOrdinaryRing hs (j/2)

@[simp] theorem absoluteHalf_even (i : ℕ) : V.absoluteHalf hs (2*i) = B i := by
  simp [absoluteHalf]

@[simp] theorem absoluteHalf_odd (i : ℕ) :
    V.absoluteHalf hs (2*i+1) = V.absoluteOrdinaryRing hs i := by
  simp [absoluteHalf, show (2*i+1)/2=i by omega]

def absoluteHalves : ℕ →o Subalgebra (Seed ι k₀) U where
  toFun := V.absoluteHalf hs
  monotone' := monotone_nat_of_le_succ fun j => by
    obtain ⟨i,rfl | rfl⟩ := j.even_or_odd'
    · rw [V.absoluteHalf_even,V.absoluteHalf_odd]
      exact (show Algebra.adjoin k₀ (V.ring i : Set U) ≤ Algebra.adjoin k₀ ((V.round i).chosen.A : Set U)
        from Algebra.adjoin_mono (V.round i).chosen.inc)
    · rw [V.absoluteHalf_odd,show 2*i+1+1=2*(i+1) by omega,V.absoluteHalf_even]
      exact V.absoluteOrdinaryRing_le_next hs i

local notation "G" => V.absoluteHalves hs

/-- On an even step the geometric coordinate is exactly the chosen arithmetic
ratio. The same ratio also belongs to the following refinement. -/
def absoluteHalfCoordinate (j : ℕ) : G (j+1) := by
  refine ⟨(V.y (j/2) : U),?_⟩
  change _ ∈ V.absoluteHalf hs (j+1)
  obtain ⟨i,rfl | rfl⟩ := j.even_or_odd'
  · rw [show 2*i/2=i by omega,V.absoluteHalf_odd]
    exact (show (V.y i : U) ∈ Algebra.adjoin k₀ ((V.round i).chosen.A : Set U)
      from Algebra.subset_adjoin (V.round i).chosen.y.property)
  · rw [show (2*i+1)/2=i by omega,show 2*i+1+1=2*(i+1) by omega,V.absoluteHalf_even]
    exact (show (V.y i : U) ∈ Algebra.adjoin k₀ (V.ring (i+1) : Set U)
      from Algebra.subset_adjoin (V.y_prior i (i+1) (Nat.lt_succ_self i)))

@[simp] theorem absoluteHalfCoordinate_val (j : ℕ) :
    (V.absoluteHalfCoordinate hs j : U) = V.y (j/2) := rfl

theorem union_le_absoluteHalves : V.unionRing ≤ (CharTwoCounterexample.StageUnion.ring G).toSubring := by
  apply V.union_le_absolute G
  intro i
  refine ⟨2*i,?_⟩
  change V.ring i ≤ (V.absoluteHalf hs (2*i)).toSubring
  rw [V.absoluteHalf_even]
  exact fun x hx => Algebra.subset_adjoin hx

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

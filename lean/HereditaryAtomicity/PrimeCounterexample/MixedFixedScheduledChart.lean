import HereditaryAtomicity.PrimeCounterexample.MixedFixedOrbitSeparation
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedConjugateSeparation
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticTaggedChart

/-! # The simultaneous arithmetic chart on the old scheduled evaluations -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

open Module IntermediateField MixedTaggedSheetTransport MixedArithmeticTaggedChart MixedFrobeniusDensity
open Classical

section Chart

variable {A k Ω : Type*} [CommRing A] [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] (P : Labels A Ω) (m n : ℕ)

abbrev oldResidue (i : fixedRepresentatives (k := k) P m n) := coords P k {i.val.val}

local instance (i : fixedRepresentatives (k := k) P m n) : FiniteDimensional k (oldResidue P m n i) :=
  finite_coords P k _
local instance (i : fixedRepresentatives (k := k) P m n) : Finite (oldResidue P m n i) := Module.finite_of_finite k

/-- The last index in the Frobenius cycle on this residue field. -/
def residueLast (i : fixedRepresentatives (k := k) P m n) : ℕ := finrank k (oldResidue P m n i) - 1

theorem rank_oldResidue (i : fixedRepresentatives (k := k) P m n) :
    finrank k (oldResidue P m n i) = residueLast P m n i + 1 := by
  have hp : 0 < finrank k (oldResidue P m n i) := finrank_pos
  unfold residueLast
  omega

variable (E : IntermediateField k Ω) [Fintype E] (hE : ∀ i : fixedRepresentatives (k := k) P m n, oldResidue P m n i ≤ E)

def scheduledChart (hn : 6 < n) (hs : ∀ j : P.slots, j.val < n) :=
  let (i : fixedRepresentatives (k := k) P m n) : Algebra (oldResidue P m n i) E :=
    (inclusion (hE i)).toRingHom.toAlgebra
  ofLabelFields (K := k) (E := E) (J := P.slots) (r := residueLast (k := k) P m n) (fun i : fixedRepresentatives (k := k) P m n => oldResidue P m n i)
    (rank_oldResidue P m n) (fun i => point P k i.val.val P.e)
    (fun i => point P k i.val.val P.w) (fun i (j : P.slots) => point P k i.val.val (P.tags j))
    Subtype.val m n hn hs

end Chart

variable {A k Ω : Type*} [CommRing A] [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
  [Normal k Ω] (P : Labels A Ω) (m n : ℕ) (E : IntermediateField k Ω) [Fintype E]
  (hE : ∀ i : fixedRepresentatives (k := k) P m n, oldResidue P m n i ≤ E)

/-- The expanded tag tuples in the actual chart distinguish all conjugate
sheets over all the selected closed points. -/
theorem scheduledChart_tags_injective (hn : 6 < n)
    (hs : ∀ j : P.slots, j.val < n) :
    Function.Injective (scheduledChart P m n E hE hn hs).h := by
  let (i : fixedRepresentatives (k := k) P m n) : FiniteDimensional k (oldResidue P m n i) :=
    finite_coords P k _
  let (i : fixedRepresentatives (k := k) P m n) : Finite (oldResidue P m n i) :=
    Module.finite_of_finite k
  let (i : fixedRepresentatives (k := k) P m n) : Algebra (oldResidue P m n i) E :=
    (inclusion (hE i)).toRingHom.toAlgebra
  let (i : fixedRepresentatives (k := k) P m n) : IsScalarTower k (oldResidue P m n i) E :=
    IsScalarTower.of_algHom (inclusion (hE i))
  let (i : fixedRepresentatives (k := k) P m n) : IsScalarTower (oldResidue P m n i) E Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hgen : Algebra.adjoin ℤ (Set.range (fun z : P.slots => P.tags z)) = ⊤ := by
    have eq : Set.range (fun z : P.slots => P.tags z) = P.tags '' (P.slots : Set ℕ) := by
      ext x
      exact ⟨fun ⟨j,hj⟩ => ⟨j,j.property,hj⟩, fun ⟨j,hj,hx⟩ => ⟨⟨j,hj⟩,hx⟩⟩
    rw [eq,P.generate]
  apply injective_conjugate_tags_of_geometric_representatives
    (Ω := Ω) (E := E) (residueLast P m n) (fun i : fixedRepresentatives (k := k) P m n => oldResidue P m n i)
    (rank_oldResidue P m n) (fun j : P.slots => P.tags j) hgen
    (fun i => point P k i.val.val)
  · exact fun i => point_generates_coordinates P i.val.val
  · intro i j σ he
    exact fixedRepresentatives_separate P m n i j σ he

end HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

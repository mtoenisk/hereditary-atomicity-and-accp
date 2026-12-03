import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveRun
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricImage

/-! # The literal polynomial seed for the adaptive ordinary tower -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

open MixedRoundPreparation MixedGeometricSeed
open scoped Classical

variable (p s : ℕ) [Fact p.Prime]

/-- The constant embedding is the one used by the rational function field
and its fixed algebraic closure. -/
abbrev constantsMap := ambientConstants (Fin (s+1)) (ConstantClosure p)

local instance : Algebra (ConstantClosure p) (Ambient (Fin (s+1)) (ConstantClosure p)) := (constantsMap p s).toAlgebra

def ring := (seedMap (Fin (s+1)) (algebraMap (ZMod p) (ConstantClosure p))).range

def equiv : MvPolynomial (Fin (s+1)) (ZMod p) ≃+* ring p s := seedEquiv (Fin (s+1)) (algebraMap (ZMod p) (ConstantClosure p))

instance finite_type : Algebra.FiniteType ℤ (ring p s) := by
  let : Module.Finite ℤ (ZMod p) := Module.Finite.of_finite
  let hfinite : Algebra.FiniteType ℤ (MvPolynomial (Fin (s+1)) (ZMod p)) :=
    Algebra.FiniteType.trans (R := ℤ) (S := (ZMod p)) inferInstance inferInstance
  exact hfinite.equiv (equiv p s).toIntAlgEquiv

def coordinate (j : (Fin (s+1))) := equiv p s (MvPolynomial.X j)

def retained (j : Fin s) := coordinate p s j.succ

def start : State p (ring p s) 0 := by
  let K : IntermediateField (ZMod p) (ConstantClosure p) := ⊥
  letI : Finite K := Finite.of_equiv (ZMod p) (IntermediateField.botEquiv (ZMod p) (ConstantClosure p)).symm.toEquiv
  refine initial K ?_ (coordinate p s 0) ?_
  · intro z
    obtain ⟨α,hα⟩ := IntermediateField.mem_bot.mp z.property
    refine ⟨MvPolynomial.C α,?_⟩
    change seedMap (Fin (s+1)) (algebraMap (ZMod p) (ConstantClosure p)) (MvPolynomial.C α) = constantsMap p s z.val
    rw [← hα]
    exact seedMap_constants _ _ _ α
  · change seedMap (Fin (s+1)) (algebraMap (ZMod p) (ConstantClosure p)) (MvPolynomial.X 0) ≠ 0
    exact (map_ne_zero_iff _ (seedMap_injective (Fin (s+1)) _)).mpr (MvPolynomial.X_ne_zero _)

def tags : Tags (ring p s) := (exists_tags _).some

def generators (j : (tags p s).slots) : ring p s := (tags p s).a j

theorem generate : Algebra.adjoin ℤ (Set.range (generators p s)) = ⊤ := by
  have e : Set.range (generators p s) = (tags p s).a '' ((tags p s).slots : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j,j.property,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,hj⟩,rfl⟩
  rw [e,(tags p s).generate]

/-- From the finite-field inequality, the polynomial seed has an infinite
ordinary run in a fixed algebraic closure of its rational function field. -/
def tower (r : ∀ i (Z : State p (ring p s) i), Tags Z.A → Requests Z)
    (op : ∀ i (Z : State p (ring p s) i), Prepared Z (retained p s) →
      {h : MvPolynomial (Fin 4) (ConstantClosure p) // h ≠ 0})
    (count : Count (retained p s) (generators p s) (generate p s) (fun _ _ => PUnit)
      (basicPolicy r op)) :=
  chooseRun (basicPolicy r op) count (start p s) PUnit.unit

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

import HereditaryAtomicity.CharP.LevelDerivation

/-!
# The Euler derivation on one imperfect coordinate

The field is the actual intermediate field K^p(π), not all of K. Its degree
over the actual p-th powers of K is p, with no bound on the imperfection
degree or transcendence degree of K.
-/

noncomputable section
namespace HereditaryAtomicity.CharP.Cofinal

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The actual single-coordinate intermediate field used in COFINAL. -/
abbrev coordinateField (π : K) : IntermediateField (pthPowers K p) K :=
  IntermediateField.adjoin (pthPowers K p) {π}

/-- The specified coordinate as an element of its actual generated field. -/
def coordinate (π : K) : coordinateField K p π :=
  ⟨π, IntermediateField.subset_adjoin _ _ (Set.mem_singleton π)⟩

@[simp] theorem coordinate_coe (π : K) : (coordinate K p π : K) = π := rfl

theorem coordinateField_finrank (π : K) (hπ : π ∉ pthPowers K p) :
    Module.finrank (pthPowers K p) (coordinateField K p π) = p :=
  finrank_adjoin_pthPowers_of_not_mem (Fact.out : p.Prime) hπ

theorem coordinate_adjoin (π : K) :
    IntermediateField.adjoin (pthPowers K p) {coordinate K p π} = ⊤ := by
  let h := IsPurelyInseparable.isIntegral' (pthPowers K p) π
  let B := IntermediateField.adjoin.powerBasis h
  apply (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (coordinate K p π))).mpr
  simpa only [B, IntermediateField.adjoin.powerBasis_gen, coordinate,
    IntermediateField.AdjoinSimple.gen] using B.adjoin_gen_eq_top

theorem coordinate_not_mem_base (π : K) (hπ : π ∉ pthPowers K p) :
    coordinate K p π ∉ Set.range
      (algebraMap (pthPowers K p) (coordinateField K p π)) := by
  rintro ⟨c, hc⟩
  have he : (c : K) = π := congrArg (fun x : coordinateField K p π => (x : K)) hc
  exact hπ (he ▸ c.property)

theorem coordinate_ne_zero (π : K) (hπ : π ∉ pthPowers K p) :
    coordinate K p π ≠ 0 := by
  intro hz
  have he : π = 0 := congrArg (fun x : coordinateField K p π => (x : K)) hz
  exact hπ (he ▸ (pthPowers K p).zero_mem)

/-- The actual p-th-power-linear Euler derivation, normalized by δπ=π. -/
def eulerDerivation (π : K) (hπ : π ∉ pthPowers K p) :
    Derivation (pthPowers K p) (coordinateField K p π) (coordinateField K p π) :=
  coordinate K p π • normalizedDerivation (coordinate K p π)
    (Algebra.IsAlgebraic.isAlgebraic _) (coordinate_adjoin K p π)
    (minpoly_derivative_eq_zero_of_purelyInseparable p _ (coordinate_not_mem_base K p π hπ))

@[simp] theorem eulerDerivation_coordinate (π : K) (hπ : π ∉ pthPowers K p) :
    eulerDerivation K p π hπ (coordinate K p π) = coordinate K p π := by
  simp [eulerDerivation, normalizedDerivation_apply]

/-- The constants are exactly the actual p-th powers of the ambient K,
not the potentially smaller subfield of p-th powers inside K^p(π). -/
theorem eulerDerivation_eq_zero_iff (π : K) (hπ : π ∉ pthPowers K p)
    (x : coordinateField K p π) :
    eulerDerivation K p π hπ x = 0 ↔ (x : K) ∈ pthPowers K p := by
  have hrank : Nat.Prime (Module.finrank (pthPowers K p) (coordinateField K p π)) := by
    rw [coordinateField_finrank K p π hπ]
    exact Fact.out
  rw [derivation_eq_zero_iff_mem_range _ hrank (coordinate K p π)
    (by simpa only [eulerDerivation_coordinate] using coordinate_ne_zero K p π hπ)]
  constructor
  · rintro ⟨c, rfl⟩
    exact c.property
  · intro hx
    exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩

@[simp] theorem eulerDerivation_mul_constant (π : K) (hπ : π ∉ pthPowers K p)
    (c : pthPowers K p) :
    eulerDerivation K p π hπ
      (coordinate K p π * algebraMap (pthPowers K p) (coordinateField K p π) c) =
        coordinate K p π * algebraMap (pthPowers K p) (coordinateField K p π) c := by
  simp [Derivation.leibniz, mul_comm]

section Source
variable (S : Type*) [CommRing S] [Algebra S K]

/-- Restrict the actual source map to the actual coordinate intermediate field. -/
def coordinateLift (π : K)
    (hS : ∀ s : S, algebraMap S K s ∈ coordinateField K p π) :
    S →+* coordinateField K p π where
  toFun s := ⟨algebraMap S K s, hS s⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)
  map_mul' a b := Subtype.ext (map_mul _ a b)

@[simp] theorem coordinateLift_coe (π : K)
    (hS : ∀ s : S, algebraMap S K s ∈ coordinateField K p π) (s : S) :
    (coordinateLift K p S π hS s : K) = algebraMap S K s := rfl

/-- The actual derivation of an intrinsic source ring whose image lies in
K^p(π), with values in the original ambient field K. -/
def sourceDerivation (π : K) (hπ : π ∉ pthPowers K p)
    (hS : ∀ s : S, algebraMap S K s ∈ coordinateField K p π) : Derivation ℤ S K := by
  let L := coordinateField K p π
  letI : Algebra S L := (coordinateLift K p S π hS).toAlgebra
  letI : IsScalarTower S L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ((Algebra.linearMap L K).compDer
    ((eulerDerivation K p π hπ).restrictScalars ℤ)).compAlgebraMap S

@[simp] theorem sourceDerivation_apply (π : K) (hπ : π ∉ pthPowers K p)
    (hS : ∀ s : S, algebraMap S K s ∈ coordinateField K p π) (s : S) :
    sourceDerivation K p S π hπ hS s =
      (eulerDerivation K p π hπ (coordinateLift K p S π hS s) : K) := rfl

/-- The intrinsic source derivation kills exactly the elements whose
actual ambient image lies in K^p. -/
theorem sourceDerivation_eq_zero_iff (π : K) (hπ : π ∉ pthPowers K p)
    (hS : ∀ s : S, algebraMap S K s ∈ coordinateField K p π) (s : S) :
    sourceDerivation K p S π hπ hS s = 0 ↔ algebraMap S K s ∈ pthPowers K p := by
  rw [sourceDerivation_apply]
  have hz (x : coordinateField K p π) : (x : K) = 0 ↔ x = 0 :=
    ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  exact (hz _).trans (eulerDerivation_eq_zero_iff K p π hπ _)

/-- In particular every actual source coefficient in K^p is annihilated. -/
theorem sourceDerivation_constant (π : K) (hπ : π ∉ pthPowers K p)
    (hS : ∀ s : S, algebraMap S K s ∈ coordinateField K p π)
    (s : S) (hs : algebraMap S K s ∈ pthPowers K p) :
    sourceDerivation K p S π hπ hS s = 0 :=
  (sourceDerivation_eq_zero_iff K p S π hπ hS s).mpr hs

/-- Every source element which is π times an ambient p-th power has
Euler derivative equal to its own ambient image. -/
theorem sourceDerivation_eigenvector (π : K) (hπ : π ∉ pthPowers K p)
    (hS : ∀ s : S, algebraMap S K s ∈ coordinateField K p π)
    (s : S) (c : K) (hc : c ∈ pthPowers K p)
    (hs : algebraMap S K s = π * c) :
    sourceDerivation K p S π hπ hS s = algebraMap S K s := by
  have he : coordinateLift K p S π hS s = coordinate K p π *
      algebraMap (pthPowers K p) (coordinateField K p π) ⟨c, hc⟩ :=
    Subtype.ext hs
  rw [sourceDerivation_apply, he, eulerDerivation_mul_constant]
  exact hs.symm

end Source

end HereditaryAtomicity.CharP.Cofinal

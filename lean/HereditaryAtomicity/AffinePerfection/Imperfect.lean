import HereditaryAtomicity.AffinePerfection.AlgebraicUnits
import HereditaryAtomicity.AffinePerfection.Curve
import HereditaryAtomicity.AffinePerfection.ImperfectACCP

/-!
# Hereditary ACCP in an affine perfection with imperfect source fraction field

This proves the imperfect-field assertion on perfection of the fraction field.
It uses the logarithmic-derivative test at a fixed localization, since the
ordinary affine unit orders give finite rational coordinates for every top.
-/

namespace HereditaryAtomicity.AffinePerfection

variable (p : ℕ) [Fact p.Prime]

local instance imperfectPrimeAlgebra (R : Type*) [CommRing R] [CharP R p] :
    Algebra (ZMod p) R := ZMod.algebra R p

/-- A hereditarily atomic subring of an affine perfection over algebraic
finite-field constants is hereditarily ACCP if its fraction field is imperfect. -/
theorem hereditarilyACCP_of_affinePerfection_of_imperfect
    (k A Ω : Type*) [Field k] [CharP k p] [Algebra.IsAlgebraic (ZMod p) k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Field Ω] [CharP Ω p] [Algebra (FractionRing A) Ω] [Algebra A Ω]
    [IsScalarTower A (FractionRing A) Ω]
    (D : Subring (Subalgebra.perfectClosure A Ω p))
    (hHA : Factorization.IsHereditarilyAtomic D)
    (himperfect : ¬ Function.Surjective (fun x : FractionRing D => x ^ p)) :
    Factorization.IsHereditarilyACCP D := by
  let i := (Subalgebra.perfectClosure A Ω p).val.toRingHom.comp D.subtype
  let : CharP D p := i.charP (Subtype.val_injective.comp Subtype.val_injective) p
  let : CharP (FractionRing D) p := IsFractionRing.charP_of_isFractionRing D p
  rcases le_or_gt (Algebra.trdeg (ZMod p) (FractionRing D)) 1 with htr | htr
  · exact hereditarilyACCP_of_affinePerfection_of_trdeg_le_one p k A Ω D htr hHA
  let : Algebra k Ω := ((algebraMap A Ω).comp (algebraMap k A)).toAlgebra
  let : IsScalarTower k A Ω := IsScalarTower.of_algebraMap_eq' rfl
  apply hereditarilyACCP_of_wfDvdMonoid_of_trdeg_gt_one p htr hHA
  exact wfDvdMonoid_of_imperfect_of_away_coordinates p hHA htr himperfect
    (exists_localization_coordinates p k A Ω D.subtype Subtype.val_injective)

end HereditaryAtomicity.AffinePerfection

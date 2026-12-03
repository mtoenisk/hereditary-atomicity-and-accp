import HereditaryAtomicity.PrimeCounterexample.FixedCurveExistence
import HereditaryAtomicity.PrimeCounterexample.CurveRunBirational
import HereditaryAtomicity.PrimeCounterexample.CurveFibreBirational
import HereditaryAtomicity.PrimeCounterexample.CurveRunFibreSubring

/-! # Two explicit subrings of the same fixed-field counterexample

The Frobenius subring and the subring of functions constant on the first
endpoint fibre have the fraction field of the ambient curve. The former
has the specified pair without a maximal common divisor. In the latter
every unital subring satisfies ACCP.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample

open CurveSchedule

/-- Intrinsic factorization properties and geometric invariants of the
Frobenius subring of a fixed-field curve. -/
def BirationalWitness.CurveProperties {D : Type*} [CommRing D] [IsDomain D]
    (p : ℕ) [Fact p.Prime] [CharP D p] (e : ℕ → D) : Prop :=
  let S := BirationalWitness.ring p e
  IsFractionRing S (FractionRing D) ∧ IsIntegralClosure D S (FractionRing D) ∧
    ringKrullDim S = 1 ∧ e 0 ∉ S ∧
    (∀ w : D, w ∈ BirationalWitness.endpointIdeal p e ↔ ∀ a : D, w*a ∈ S) ∧
    Factorization.IsHereditarilyAtomic S ∧ ¬ Factorization.IsStronglyAtomicDomain S ∧
    ¬ Factorization.IsWeakACCP S ∧ ¬ WfDvdMonoid S ∧
    ∃ x y : S, (x : D) = e 0 ^ p ∧ (y : D) = e 0 ^ (p+1) ∧ BadResidualPair x y

/-- On this first-endpoint subring all subrings satisfy ACCP, even though
the ambient domain has the designated strict chain of endpoints. -/
def CurveFibreSubring.CurveProperties {D : Type*} [CommRing D] [IsDomain D]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) D] (e y : ℕ → D) : Prop :=
  let S := CurveFibreSubring.constantOnFibre p (e 1)
  IsFractionRing S (FractionRing D) ∧ Factorization.IsHereditarilyACCP S ∧
    ∀ h : ℕ, (y 0) ^ (p ^ h) ∉ S

/-- The prescribed-irreducible count yields one fixed-field curve and both
subrings, using its actual marked endpoints and ratios. -/
theorem exists_fixedFieldCurve_with_subrings_of_hsu (p : ℕ) [Fact p.Prime]
    (hsu : ∀ (k : Type) [Field k] [Fintype k] [CharP k p], HsuCoefficientEstimate k) :
    ∃ (D : Subalgebra (CurveSeed.Ring p) (CommonField p)) (e y : ℕ → D),
      letI : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
      letI : Algebra (ZMod p) D := ZMod.algebra D p
      letI : CharP (FractionRing D) p := IsFractionRing.charP_of_isFractionRing D p
      letI : Algebra (ZMod p) (FractionRing D) := ZMod.algebra _ p
      FixedFieldCurve p D e y ∧ BirationalWitness.CurveProperties p e ∧
        CurveFibreSubring.CurveProperties p e y := by
  classical
  obtain ⟨T, hseed, hpre, hmodels, hrep, hgap, _, _, _⟩ :=
    exists_fixed_field_run_with_floor p hsu (fun _ _ _ => 0)
  refine ⟨T.domain, T.endpoint, T.ratio, ?_⟩
  let : CharP T.domain p := T.domain.val.toRingHom.charP Subtype.val_injective p
  let : Algebra (ZMod p) T.domain := ZMod.algebra T.domain p
  let : CharP (FractionRing T.domain) p := IsFractionRing.charP_of_isFractionRing T.domain p
  let : Algebra (ZMod p) (FractionRing T.domain) := ZMod.algebra _ p
  let O i := (hmodels i).some
  have h₀ := congrArg Sigma.fst hseed
  have H := T.fixedFieldCurve_of_floor_run h₀ O (cutoff := fun _ _ _ => 0) hrep hgap
  refine ⟨H, T.geometric_birational_witness h₀ (hpre.trans hseed.symm) O ?_ H.hereditarilyAtomic, ?_⟩
  · intro i w h
    obtain ⟨a, rfl, M, _⟩ := hrep i w h
    exact M.presentedRepair
  · have hmiss := T.first_ratio_pow_not_mem (O 0)
    exact ⟨CurveFibreSubring.constantOnFibre_isFractionRing p (H.nonzeroNonunits 1).1.1,
      CurveFibreSubring.hereditarilyACCP_of_missing_powers p _ hmiss H.frobeniusReturn, hmiss⟩

/-- It suffices to prove the Hayes reciprocal-root bound over the standard
finite extensions of the chosen prime field. -/
theorem exists_fixedFieldCurve_with_subrings_of_canonical_hayesRH (p : ℕ) [Fact p.Prime]
    (h : CanonicalHayesRH p) :
    ∃ (D : Subalgebra (CurveSeed.Ring p) (CommonField p)) (e y : ℕ → D),
      letI : CharP D p := D.val.toRingHom.charP Subtype.val_injective p
      letI : Algebra (ZMod p) D := ZMod.algebra D p
      letI : CharP (FractionRing D) p := IsFractionRing.charP_of_isFractionRing D p
      letI : Algebra (ZMod p) (FractionRing D) := ZMod.algebra _ p
      FixedFieldCurve p D e y ∧ BirationalWitness.CurveProperties p e ∧
        CurveFibreSubring.CurveProperties p e y :=
  exists_fixedFieldCurve_with_subrings_of_hsu p fun k _ _ _ =>
    hsuCoefficientEstimate_of_canonical_hayesRH p k h

end HereditaryAtomicity.PrimeCounterexample

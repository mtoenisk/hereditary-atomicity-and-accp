import HereditaryAtomicity.PrimeCounterexample.MixedRegularAbsolute
import HereditaryAtomicity.PrimeCounterexample.MixedFairPolynomialSeed
import HereditaryAtomicity.PrimeCounterexample.MixedFairDivisorTails
import HereditaryAtomicity.PrimeCounterexample.MixedEndpointBirational
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticRadical
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticUnionNormal
import Mathlib.Algebra.MvPolynomial.Division

/-! # Hereditary factorization on the fair tower from the literal polynomial seed -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

attribute [local instance] FractionRing.liftAlgebra

/-- A completed balanced job records separability for its actual arithmetic inclusion. -/
theorem Served.separable_inclusion {p s i : ℕ} [Fact p.Prime]
    {U : Type} [Field U] [IsAlgClosed U] [Algebra (ConstantClosure p) U]
    [CharP U p] [Algebra (ZMod p) U] {S : Subring U} [Algebra.FiniteType ℤ S]
    {F : FixedSeed p S s} {u : Fin s → S} {Z : State p S i}
    {v : F.WitnessWithConstants u Z} {z : U} {P : Refinement Z}
    (h : Served F u v z P) : SeparableInclusion P.inc := by
  let : Algebra Z.A P.ring := (Subring.inclusion P.inc).toAlgebra
  let : FaithfulSMul Z.A P.ring :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (Subring.inclusion_injective P.inc)
  exact separableInclusion_of_fractionAlgebra P.inc rfl h.2.2

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed.PositiveDimension

open MixedGeometricSeed MixedDivisorDegree MixedPrincipalSize MixedCommonImage MixedEndpoints
open scoped MixedPrimeAlgebra
variable (p s : ℕ) [Fact p.Prime]
local notation "Ω" => ConstantClosure p
local notation "J" => Fin (s+1)
local notation "U" => Ambient J Ω
local notation "R" => Seed J Ω
local notation "S" => ring p s
local notation "a" => generators p s
local notation "ha" => generate p s
local notation "u" => retained p s
local notation "F" => geometrySeed p s
private local instance constantAction : Algebra Ω U := (constantsMap p s).toAlgebra
private local instance : CharP U p := charP_of_injective_algebraMap (algebraMap Ω U).injective p
private local instance : Algebra (ZMod p) U := ZMod.algebra U p
private local instance polynomialAction : Algebra R U := (F).embedding.toRingHom.toAlgebra
private local instance : @IsScalarTower Ω R U _ (polynomialAction p s).toSMul
    (constantAction p s).toSMul := IsScalarTower.of_algebraMap_eq fun c => ((F).embedding.commutes c).symm

variable (count : Count (retained p s) (generators p s) (generate p s)
    (fun _ Z => (geometrySeed p s).WitnessWithConstants (retained p s) Z)
    ((geometrySeed p s).regularPolicy (retained p s) (generators p s)
      (generate p s) (divisorMarks p s)))
local notation "V" => fairNormalizedTower p s count
local notation "T" => fairChildTower p s count
set_option quotPrecheck false in
local notation "hs" => (F).absoluteSeed_mem (by rfl) (V).toRun
set_option quotPrecheck false in
local notation "G" => (V).absoluteHalves hs
set_option quotPrecheck false in
local notation "facts" => (F).absoluteHalfFacts (by rfl) (V).toCertifiedRun (fun _ _ v => FixedSeed.WitnessWithConstants.toGeometry v)
set_option quotPrecheck false in
local notation "L" => (V).absoluteLength G ((V).union_le_absoluteHalves hs)
/-- The arithmetic witness is integrally closed in its own fraction field. -/
theorem fair_normal : IsIntegrallyClosed (T).unionRing :=
  (T).toRun.arithmetic_normal
    ((T).toCertifiedRun.normal_of_regularPolicy F u a ha (divisorMarks p s))

private theorem fair_seed_coordinate : ((V).e 0 : U) = (F).embedding (MvPolynomial.X 0) := by
  obtain ⟨initial,_⟩ := fairNormalizedTower_spec p s count
  change (((V).state 0).endpoint : U) = _
  rw [initial]
  exact (fullEmbedding_variable p s 0).symm

/-- The original polynomial coordinate remains radical in every arithmetic stage. -/
theorem fair_seed_radical_at (i : ℕ) :
    IsRadical (Subring.inclusion ((V).increasing (Nat.zero_le i)) ((V).state 0).endpoint) := by
  obtain ⟨initial,idle⟩ := fairNormalizedTower_spec p s count
  let z : MvPolynomial J (ZMod p) := MvPolynomial.X 0
  have base : IsRadical ((F).primePolynomialMap ((V).state 0) z) := by
    rw [initial]
    let e := fullEquiv p s
    have he : (F).primePolynomialMap (start p s) z = e (MvPolynomial.X 0) := by
      apply Subtype.ext
      change (F).embedding (MvPolynomial.map _ (MvPolynomial.X 0)) = fullEmbedding p s _
      rw [MvPolynomial.map_X]
      rfl
    rw [he]
    exact ((MulEquiv.prime_iff e).mpr (show Prime (MvPolynomial.X (0:J) : MvPolynomial J Ω) from MvPolynomial.X_prime)).isRadical
  apply ((V).state i).radical_of_geometric ((V).witness i).tensor
  have h := ((F).fair_seed_radical u a ha z V idle (MvPolynomial.X_ne_zero 0) base i).1
  convert h using 1
  apply Subtype.ext
  change ((V).e 0 : U) = (F).embedding (MvPolynomial.map _ (MvPolynomial.X 0))
  rw [MvPolynomial.map_X]
  exact fair_seed_coordinate p s count

/-- The reduced initial divisor persists in the arithmetic union. -/
theorem fair_union_seed_radical : IsRadical ((V).e 0) :=
  (V).toRun.seed_radical_of_stages (fair_seed_radical_at p s count)

set_option maxHeartbeats 1000000 in
/-- The actual ring and its explicit endpoint chain have all the mixed
factorization and dimension properties, given point counts on the exact
prepared rounds requested by the arithmetic scheduler. -/
theorem fair_conclusion : Conclusion p (s+1) (T).unionRing (T).e := by
  let (i : ℕ) : IsIntegrallyClosed (G i) := (facts i).normal
  let (i : ℕ) : Module.Finite R (G i) := (facts i).finite
  let (i : ℕ) : FaithfulSMul R (G i) := (facts i).faithful
  obtain ⟨_,idle⟩ := fairNormalizedTower_spec p s count
  let z : MvPolynomial J (ZMod p) := MvPolynomial.X 0
  have seed := fair_seed_coordinate p s count
  have radical (i : ℕ) := (V).toRun.endpoint_radical_of_initial i (fair_seed_radical_at p s count i)
  have post (i : ℕ) : SeparableInclusion ((V).post i).inc := by
    cases h : (V).job i with
    | none =>
      rw [idle i h]
      exact SeparableInclusion.refl _
    | some w =>
      obtain ⟨v,cert⟩ := ((V).repaired i w h).2
      exact cert.separable_inclusion
  have hseed : (L).degree ((V).e 0) = 8 :=
    ((V).toRun.absoluteLength_stage G ((V).union_le_absoluteHalves hs) 0 ((V).e 0) (algebraMap R (G 0) (MvPolynomial.X 0)) seed).trans
      (size_seed_coordinate (ι := J) (k := Ω) (G 0) 0)
  let childSeed := (F).absoluteSeed_mem (by rfl) (T).toRun
  let childFacts := (F).absoluteHalfFacts (by rfl) (T).toCertifiedRun
    (fun _ _ v => FixedSeed.WitnessWithConstants.toGeometry v)
  let (i : ℕ) : IsIntegrallyClosed ((T).absoluteHalves childSeed i) := (childFacts i).normal
  let (i : ℕ) : Module.Finite R ((T).absoluteHalves childSeed i) := (childFacts i).finite
  let (i : ℕ) : FaithfulSMul R ((T).absoluteHalves childSeed i) := (childFacts i).faithful
  have hsize := (T).regular_length_balance F u a ha (divisorMarks p s) rfl
  exact (T).conclusion_of_regular_absolute F u a ha (divisorMarks p s) rfl
    (equiv p s) ⟨0,seed⟩ radical post ((F).fair_divisor_tails u a ha z V rfl idle hseed hsize)

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed.PositiveDimension

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

/- Keep the original interface in dimension s+2. -/
abbrev fair_normal (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.fair_normal p (s+1) hp

abbrev fair_seed_radical_at (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.fair_seed_radical_at p (s+1) hp

abbrev fair_union_seed_radical (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.fair_union_seed_radical p (s+1) hp

abbrev fair_conclusion (p s : ℕ) [hp : Fact p.Prime] :=
  @PositiveDimension.fair_conclusion p (s+1) hp

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

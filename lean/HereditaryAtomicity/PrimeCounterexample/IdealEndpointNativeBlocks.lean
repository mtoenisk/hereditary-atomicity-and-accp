import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFullRound
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunBlocks
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeSurvival

/-! # Hereditary atomicity of the scheduled marked domain -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed.FairRun

open MixedAdaptiveTower MixedPoints MixedCommonImage MixedGeometricSeed MixedDivisorDegree MixedPrincipalSize
  IdealEndpointGap MixedAffineFormula MixedDivisorMarking MixedZeroOrders AffinePerfection
  CharTwoCounterexample CharTwoCounterexample.StageUnion CharTwoCounterexample.SmallDivisorDescent
open scoped MixedPrimeAlgebra IdealEndpointSeed
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.algebraMvPolynomial

variable {p d ℓ b : ℕ} [Fact p.Prime] {hl : 0<ℓ} {hb : 1<b} {hℓb : ℓ≤b}
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => MarkedSeed.U p d
local instance nativeBlocksInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {ρ : Type} [Fintype ρ] {a : ρ → MarkedSeed.ring p d ℓ b hl} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
    (W : FairRun hl hb hℓb a ha (onlineRequests p d hl hb))
local notation "V" => W.run
local notation "K∞" => FinalConstants p W.run.C
local notation "R₀" => Seed ι₀ K∞
local notation "T₀" => Seed ι₀ (ZMod p)
local instance nativeBlocksInstance2 : Algebra K∞ U₀ := ((V).unionRing.subtype.comp (V).scalar).toAlgebra
local instance nativeBlocksInstance3 : Algebra R₀ U₀ := finalPolynomialAlgebra hl hb W.run
local notation "G₀" => W.run.finalModels (known_coordinates hl hb W.run)
local notation "act" => final_action hl hb W.run
local notation "L₀" => nativeLength hl hb W.run W.geometric

local instance nativeBlocksInstance4 (i : ℕ) : IsNoetherianRing (G₀ i) := finalNoetherian hl hb (V) W.geometric i
local instance nativeBlocksInstance5 (i : ℕ) : FaithfulSMul R₀ (G₀ i) := finalFaithful hl hb (V) i
local instance nativeBlocksInstance6 (i : ℕ) : IsIntegrallyClosed (G₀ i) := (final_finite_normal hl hb (V) W.geometric i).1
local instance nativeBlocksInstance7 (i : ℕ) : Module.Finite R₀ (G₀ i) := (final_finite_normal hl hb (V) W.geometric i).2
local instance nativeBlocksInstance8 (i : ℕ) : Algebra K∞ (G₀ i) := finalCoefficients hl hb (V) i
local instance nativeBlocksInstance9 (i : ℕ) : IsScalarTower K∞ R₀ (G₀ i) := finalTower hl hb (V) i
local instance nativeBlocksInstance10 (i : ℕ) : Algebra T₀ (G₀ i) := .compHom (G₀ i) (algebraMap T₀ R₀)
local instance nativeBlocksInstance11 (i : ℕ) : IsScalarTower T₀ R₀ (G₀ i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
local instance nativeBlocksInstance12 (i : ℕ) : FaithfulSMul T₀ (G₀ i) := (faithfulSMul_iff_algebraMap_injective ..).mpr
  ((FaithfulSMul.algebraMap_injective R₀ (G₀ i)).comp (MvPolynomial.map_injective _ (algebraMap (ZMod p) K∞).injective))

theorem registered_at_mark (i : ℕ) (P : HeightOnePoint (G₀ i))
    (h : P ∈ marked (G₀ i) (equations p d) i) :
    ∃ x ∈ registeredEquations hl hb ((V).state i), x≠0 ∧ oldMap K∞ ((V).ring i) x ∈ P.val.asIdeal := by
  obtain ⟨n,hi,ne,mem⟩ := (mem_marked (equations p d) i P).mp h
  let Z := (V).state i
  let z := equations p d n
  let c := Subring.inclusion Z.base.inc (seedPolynomial hl hb z)
  have hmap : (algebraMap T₀ (G₀ i) z : U₀) = (c:U₀) := by
    change seedMap ι₀ (K∞).val.toRingHom (MvPolynomial.map (algebraMap (ZMod p) K∞) z) =
      IdealEndpointSeed.Embedded.embed (Fin d) (algebraMap (ZMod p) Ω₀) ℓ b hl
        (algebraMap T₀ (IdealEndpointSeed.Coordinates (Fin d) (ZMod p) ℓ b) z)
    rw [IdealEndpointSeed.Embedded.embed_polynomial,seedMap_change]
    exact congrArg (fun f : ZMod p →+* Ω₀ => seedMap ι₀ f z) (Subsingleton.elim _ _)
  refine ⟨c,polynomial_registered hl hb Z hi,?_,(Subtype.ext hmap : algebraMap T₀ (G₀ i) z = oldMap K∞ _ c) ▸ mem⟩
  exact (map_ne_zero_iff _ (Subring.inclusion_injective Z.base.inc)).mpr
    ((map_ne_zero_iff _ (seedPolynomial_injective hl hb)).mpr ne)

set_option maxHeartbeats 1400000 in
theorem native_blocks (hℓ : 16≤ℓ) {e : ℕ} (he : 0<e) (hbpow : b=p^e) (hcop : b.Coprime ℓ)
    (htame : ¬p∣ℓ) (x : (V).unionRing) (hx : x≠0) :
    HasSmallBlockDivisors L₀ K∞ (V).ratio x := by
  let τ : ℝ := (ℓ:ℝ)/16
  let m (i : ℕ) := ((V).round i).B.weights.m
  let M (i : ℕ) := m i+((V).round i).B.weights.n
  let (i : ℕ) : Algebra.IsIntegral T₀ (G₀ i) := integral_stage_over_original (k := ZMod p) (l := K∞)
  let al : Algebra K∞ (CharTwoCounterexample.StageUnion.ring G₀) := ((algebraMap R₀ (CharTwoCounterexample.StageUnion.ring G₀)).comp (algebraMap K∞ R₀)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := K∞) (S := R₀) (A := CharTwoCounterexample.StageUnion.ring G₀) fun _ => rfl
  have := IsScalarTower.of_algebraMap_eq (R := K∞) (S := CharTwoCounterexample.StageUnion.ring G₀) (A := U₀) fun c =>
    ((polynomialEmbedding (K∞).val.toRingHom act).commutes c).symm
  apply (V).marked_blocks_of_tails (known_coordinates hl hb (V)) _ _ x hx
  · intro i
    exact (intermediate_model_facts hl hb ((V).state i) (W.geometric i) K∞
      (oldConstants_le («V» := (V)) i) act).choose_spec.choose_spec.2.2
  · intro j z hz
    apply scaled_divisor_tails G₀ (equations p d) (equations_surjective p d) m M
      (fun i => ((V).round i).B.weights.loss) τ (by positivity)
      ((V).finalRatio (known_coordinates hl hb (V))) _ _ z hz
    · intro i P hit
      exact (W.full_divisor_step hℓ he hbpow hcop htame i).1 P (W.registered_at_mark i P hit)
    · intro i f g R hf hg small deg order
      have small' : constantValue (W.geometric (i+1)) K∞ act g<1 :=
        (constantValue_eq (W.geometric (i+1)) K∞ act (oldConstants_le («V» := (V)) (i+1)) g
          (final_finite_normal hl hb (V) W.geometric (i+1)).1
          (final_finite_normal hl hb (V) W.geometric (i+1)).2).trans_lt small
      exact (W.full_divisor_step hℓ he hbpow hcop htame i).2 f g R hf hg small' deg fun P hP =>
        ⟨W.registered_at_mark i P (order ⟨P,hP⟩).1,(order ⟨P,hP⟩).2⟩

/-- Every subring of the actual scheduled marked ring is atomic. -/
theorem hereditary (hℓ : 16≤ℓ) {e : ℕ} (he : 0<e) (hbpow : b=p^e) (hcop : b.Coprime ℓ)
    (htame : ¬p∣ℓ) : Factorization.IsHereditarilyAtomic (V).unionRing :=
  W.hereditary_of_small_blocks (fun i => (W.chronology hℓ he hbpow hcop htame i).2.2.1)
    (fun x hx _ => W.native_blocks hℓ he hbpow hcop htame x hx)
    (W.raw_floor hℓ he hbpow hcop htame)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed.FairRun

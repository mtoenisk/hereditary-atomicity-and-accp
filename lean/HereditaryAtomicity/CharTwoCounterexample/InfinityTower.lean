import HereditaryAtomicity.CharTwoCounterexample.OnePole
import HereditaryAtomicity.CharTwoCounterexample.Seed
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Infinity in a tower of function fields

Normalizing the old infinite integers in the new field gives the same subring
as normalizing at the original infinity. This identifies a totally ramified
relative branch with the unique rational infinite place in the new chart.
-/

namespace HereditaryAtomicity.CharTwoCounterexample.InfinityTower

noncomputable section

set_option backward.isDefEq.respectTransparency false

open FunctionField FunctionField.Chart IsDedekindDomain
open scoped Polynomial RatFunc

section SeedChart

variable (k : Type*) [Field k]
local instance seedDecidableEq : DecidableEq k⟮X⟯ := Classical.decEq _

/-- The normalization chart for the seed rational function field has one rational infinity. -/
def seedInfinity : OnePole.RationalInfinity k k⟮X⟯ := by
  classical
  apply Classical.choice
  let A := inftyValuationSubring k
  let S := infiniteIntegers k k⟮X⟯
  let p := IsLocalRing.maximalIdeal A
  have hp : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField (IsLocalRing.maximalIdeal.isMaximal A)
    (IsDiscreteValuationRing.not_isField A)
  have : FaithfulSMul A S := IsIntegralClosure.isTorsionFree A k⟮X⟯ |>.to_faithfulSMul
  let primes := IsDedekindDomain.primesOverFinset p S
  let weight (I : Ideal S) := (ramIdxInfty k k⟮X⟯ I : ℤ) * (I.inertiaDeg A : ℤ)
  obtain ⟨Q, hmax, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) p
  have hn : Q ≠ ⊥ := by
    intro h
    exact hp ((Q.over_def p).trans (by rw [h]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective A S)))
  let v : HeightOneSpectrum S := ⟨Q, hmax.isPrime, hn⟩
  have hmem : Q ∈ primes := (IsDedekindDomain.mem_primesOverFinset_iff hp S).mpr ⟨hmax.isPrime, hQ⟩
  have hv : weight Q ≤ primes.sum weight :=
    Finset.single_le_sum (fun I _ => (show 0 ≤ weight I by dsimp [weight]; positivity)) hmem
  have hsum : primes.sum weight ≤ (1 : ℤ) := by
    simpa only [deg_polarDivisor_XK_eq_primesOverFinset_sum, Module.finrank_self, Nat.cast_one]
      using deg_polarX_le_finrank k k⟮X⟯
  have hf : (1 : ℤ) ≤ Q.inertiaDeg A := by exact_mod_cast Ideal.inertiaDeg_pos v.asIdeal A
  have he : 0 < (ramIdxInfty k k⟮X⟯ Q : ℤ) := by exact_mod_cast ramificationIdx_pos_over_infty k k⟮X⟯ v
  have heq : (ramIdxInfty k k⟮X⟯ Q : ℤ) = 1 := by
    have hle := hv.trans hsum
    dsimp only [weight] at hle
    nlinarith
  refine ⟨OnePole.rationalInfinityOfFullIndex k k⟮X⟯ v ?_⟩
  rw [Module.finrank_self]
  exact_mod_cast heq

/-- Normalized norm degree of the endpoint in the absolute seed chart. -/
theorem seed_endpoint_poleSize :
    OnePole.poleSize k k⟮X⟯ (algebraMap k[X] k⟮X⟯ (Seed.endpoint k)) = 7 := by
  simp [OnePole.poleSize, Algebra.norm_self, Seed.natDegree_endpoint]

/-- The branch valuation on the seed chart gives the actual endpoint pole order seven. -/
theorem seed_endpoint_log_valuation :
    WithZero.log ((seedInfinity k).point.valuation k⟮X⟯
      (algebraMap k[X] k⟮X⟯ (Seed.endpoint k))) = 7 := by
  let x := Units.mk0 (algebraMap k[X] k⟮X⟯ (Seed.endpoint k)) (RatFunc.algebraMap_ne_zero (Seed.endpoint_ne_zero k))
  have h := OnePole.log_valuation_infty_eq_normDegree k k⟮X⟯ (seedInfinity k) x
  simpa only [placeValuation, x, Units.val_mk0, Algebra.norm_self, MonoidHom.id_apply,
    RatFunc.intDegree_polynomial, Seed.natDegree_endpoint, Nat.cast_ofNat] using h

/-- The seed endpoint meets the strict pole hypothesis of the finite-cover steps. -/
theorem one_lt_seed_endpoint_valuation :
    1 < (seedInfinity k).point.valuation k⟮X⟯
      (algebraMap k[X] k⟮X⟯ (Seed.endpoint k)) := by
  let v := (seedInfinity k).point.valuation k⟮X⟯
  have hn := RatFunc.algebraMap_ne_zero (Seed.endpoint_ne_zero k)
  apply (WithZero.log_lt_log one_ne_zero (v.ne_zero_iff.mpr hn)).mp
  rw [WithZero.log_one, seed_endpoint_log_valuation]
  decide

end SeedChart

/-- Normalization in a field is unchanged by an integral intermediate base. -/
theorem integralClosure_restrictScalars (A B E : Type*) [CommRing A] [CommRing B] [Field E]
    [Algebra A B] [Algebra B E] [Algebra A E] [IsScalarTower A B E]
    [Algebra.IsIntegral A B] :
    (integralClosure B E).restrictScalars A = integralClosure A E := by
  ext x
  exact ⟨isIntegral_trans x, IsIntegral.tower_top⟩

/-- Transfer a relative prime through the equality of normalizations while retaining
its ramification index over the original base. -/
theorem exists_prime_with_absolute_index
    (A B E : Type*) [CommRing A] [CommRing B] [IsDedekindDomain B] [Field E]
    [Algebra A B] [Algebra B E] [Algebra A E] [Algebra.IsIntegral A B]
    (htower : algebraMap A E = (algebraMap B E).comp (algebraMap A B))
    (hinj : Function.Injective (algebraMap B E))
    (p : Ideal B) (w : Ideal (integralClosure B E))
    (hw : w.IsPrime) (hw0 : w ≠ ⊥) (hover : w.LiesOver p) :
    ∃ J : Ideal (integralClosure A E), J.IsPrime ∧ J ≠ ⊥ ∧
      J.ramificationIdx A = p.ramificationIdx A * w.ramificationIdx B := by
  let T := integralClosure B E
  have : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq' htower
  let : Algebra A T := (T.restrictScalars A).algebra
  have : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq fun c =>
    Subtype.ext (IsScalarTower.algebraMap_apply A B E c)
  have : Module.IsTorsionFree B T :=
    (Module.isTorsionFree_iff_algebraMap_injective (R := B) (A := T)).2
      (fun _ _ h => hinj (congrArg (fun t : T => (t : E)) h))
  have he := Ideal.ramificationIdx_tower (R := A) (S := B) (T := T) p w
  rw [← integralClosure_restrictScalars A B E]
  exact ⟨w, hw, hw0, he⟩

private theorem isIntegral_iff_of_comp (A B E : Type*) [CommRing A] [CommRing B]
    [Field E] [Algebra A B] [Algebra B E] [Algebra A E] [Algebra.IsIntegral A B]
    (h : algebraMap A E = (algebraMap B E).comp (algebraMap A B)) (x : E) :
    IsIntegral B x ↔ IsIntegral A x := by
  have : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq' h
  exact ⟨isIntegral_trans x, IsIntegral.tower_top⟩

variable (k K E : Type*) [Field k] [Field K] [Field E]
  [Algebra k⟮X⟯ K] [Algebra k⟮X⟯ E] [Algebra K E] [IsScalarTower k⟮X⟯ K E]

local instance : DecidableEq k⟮X⟯ := Classical.decEq _

/-- The action used by branch constructions through the old fraction field. -/
abbrev relativeAlgebra : Algebra (infiniteIntegers k K) E :=
  ((algebraMap K E).comp (algebraMap (infiniteIntegers k K) K)).toAlgebra

attribute [local instance] relativeAlgebra

private theorem relativeMap_comp :
    algebraMap (inftyValuationSubring k) E =
      (algebraMap (infiniteIntegers k K) E).comp
        (algebraMap (inftyValuationSubring k) (infiniteIntegers k K)) := by
  ext c
  exact IsScalarTower.algebraMap_apply k⟮X⟯ K E (c : k⟮X⟯)

/-- The two integral closures have the same elements in the upper field. -/
theorem mem_relativeClosure_iff (x : E) :
    x ∈ integralClosure (infiniteIntegers k K) E ↔ x ∈ infiniteIntegers k E :=
  isIntegral_iff_of_comp (inftyValuationSubring k) (infiniteIntegers k K) E
    (relativeMap_comp k K E) x

variable [Algebra k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [Algebra k K] [IsScalarTower k k[X] K]
  [FiniteDimensional K E]

/-- A branch in the relative normalization whose index exhausts the relative degree
produces an infinite branch of the absolute chart with full absolute index. -/
theorem exists_fullIndex_of_relative
    (P : OnePole.RationalInfinity k K)
    (w : Ideal (integralClosure (infiniteIntegers k K) E)) (hw : w.IsPrime) (hw0 : w ≠ ⊥)
    (hover : w.LiesOver P.point.asIdeal)
    (hidx : Ideal.ramificationIdx (S := integralClosure (infiniteIntegers k K) E) w (infiniteIntegers k K) = Module.finrank K E) :
    ∃ q : HeightOneSpectrum (infiniteIntegers k E),
      ramIdxInfty k E q.asIdeal = Module.finrank k⟮X⟯ E := by
  have hinj : Function.Injective (algebraMap (infiniteIntegers k K) E) :=
    (algebraMap K E).injective.comp (IsFractionRing.injective (infiniteIntegers k K) K)
  obtain ⟨J, hJ, hJ0, he⟩ := exists_prime_with_absolute_index
    (inftyValuationSubring k) (infiniteIntegers k K) E (relativeMap_comp k K E) hinj
    P.point.asIdeal w hw hw0 hover
  have hP := OnePole.ramificationIdx_eq_finrank k K P
  change P.point.asIdeal.ramificationIdx (inftyValuationSubring k) = _ at hP
  rw [hidx, hP, Module.finrank_mul_finrank] at he
  exact ⟨⟨J, hJ, hJ0⟩, he⟩

variable [Algebra k[X] E] [IsScalarTower k[X] k⟮X⟯ E] [_root_.FunctionField k E]
  [Algebra.IsSeparable k⟮X⟯ E] [Algebra k E] [IsScalarTower k k[X] E]

/-- Transport full relative ramification into the one-pole chart of the upper stage. -/
def rationalInfinityOfRelativeFullIndex
    (P : OnePole.RationalInfinity k K)
    (w : Ideal (integralClosure (infiniteIntegers k K) E)) (hw : w.IsPrime) (hw0 : w ≠ ⊥)
    (hover : w.LiesOver P.point.asIdeal)
    (hidx : Ideal.ramificationIdx (S := integralClosure (infiniteIntegers k K) E) w (infiniteIntegers k K) = Module.finrank K E) :
    OnePole.RationalInfinity k E :=
  let h := exists_fullIndex_of_relative k K E P w hw hw0 hover hidx
  OnePole.rationalInfinityOfFullIndex k E h.choose h.choose_spec

end

end HereditaryAtomicity.CharTwoCounterexample.InfinityTower

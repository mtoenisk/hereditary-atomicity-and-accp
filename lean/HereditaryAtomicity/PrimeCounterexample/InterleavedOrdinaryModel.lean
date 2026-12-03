import HereditaryAtomicity.PrimeCounterexample.InterleavedRegisteredDescent
import HereditaryAtomicity.PrimeCounterexample.InterleavedOrdinaryEvaluation
import HereditaryAtomicity.PrimeCounterexample.InterleavedMovingChart

/-! # Small registered divisors evaluated on the two coordinates of the actual ordinary field -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation OrdinaryBasisSize FunctionField FunctionField.Chart CharTwoCounterexample
open scoped Polynomial RatFunc TensorProduct WithZero

/-- A positive pole prevents an inverse from being regular on the same affine order. -/
theorem nonunit_of_positive_regular_pole {B K : Type*} [CommRing B] [Field K] [Algebra B K]
    (v : Valuation K ℤᵐ⁰) (reg : ∀ b : B, 0 ≤ (v (algebraMap B K b)).log)
    {b : B} (pos : 0 < (v (algebraMap B K b)).log) : ¬IsUnit b := by
  rintro ⟨t,rfl⟩
  let j := (v.toMonoidWithZeroHom.comp (algebraMap B K).toMonoidWithZeroHom).toMonoidHom
  have ht : j (t:B) ≠ 0 := ((t.isUnit.map j).ne_zero)
  have hi : j (↑(t⁻¹):B) ≠ 0 := ((t⁻¹).isUnit.map j).ne_zero
  have h := congrArg (fun a : B => (j a).log) t.mul_inv
  simp only [map_mul,WithZero.log_mul ht hi,map_one,WithZero.log_one] at h
  exact (add_pos_of_pos_of_nonneg pos (reg (↑(t⁻¹):B))).ne' h

variable {p : ℕ} [Fact p.Prime]
variable {A B D K : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A]
    [seedAlg : Algebra (ZMod p)[X] A] [IsScalarTower (ZMod p) (ZMod p)[X] A] [CharP B p]
    [CommRing D] [Field K] [Algebra A K] [Algebra B K] [IsScalarTower A B K] [FaithfulSMul B K]
    {ι : Type*} [Fintype ι] {j : A →+* D} {e : A} {x y : D}
    {I : ι ↪ Ideal A} {c : Subfield (AlgebraicClosure (ZMod p))} [Fintype c] {i : ℕ}
    (q : InterleavedBlockReturn.Round p j (algebraMap (ZMod p)[X] A X) e x y I c i)

local notation "π" => algebraMap A B
local notation "C" => Ring (π e) (π 0) (q.lower.map π) q.choice.m q.choice.n
local notation "R" => Ring e 0 q.lower q.choice.m q.choice.n
local notation "X₁" => endpoint (π e) (π 0) (q.lower.map π) q.choice.m q.choice.n
local notation "Y₁" => ratio (π e) (π 0) (q.lower.map π) q.choice.m q.choice.n
local notation "X₀" => endpoint e 0 q.lower q.choice.m q.choice.n
local notation "Y₀" => ratio e 0 q.lower q.choice.m q.choice.n

include seedAlg in
set_option maxHeartbeats 1000000 in
theorem ordinary_registered_model_descent
    {A₀ : Type*} [CommRing A₀] [Algebra (ZMod p)[X] A₀] (lift : A₀ →ₐ[(ZMod p)[X]] A)
    (f : A₀) {b : (ZMod p)[X]} (hb : b≠0) (multiple : f ∣ algebraMap (ZMod p)[X] A₀ b) (served : b.natDegree ≤ i)
    (T : Finset A) (registered : lift f ∈ T) (inj : Function.Injective π) (hf : lift f ≠ 0)
    (hF : q.lower.natDegree < q.choice.n)
    (v : Valuation K ℤᵐ⁰) (hp : 0 < (v (algebraMap A K e)).log)
    (reg : ∀ a : B, 0 ≤ (v (algebraMap B K a)).log)
    (newton : q.choice.m*(v (algebraMap A K e)).log.natAbs < q.choice.m+q.choice.n)
    (first : ℕ) (cut : postPureRoundCut π T first v ≤ q.round)
    (k : Type*) [Field k] [Algebra k[X] B] [Module.Finite k[X] B] [FaithfulSMul k[X] B]
    {E : Type*} [Field E] [Algebra k[X] E] [Algebra k⟮X⟯ E] [IsScalarTower k[X] k⟮X⟯ E]
    [_root_.FunctionField k E] [Algebra.IsSeparable k⟮X⟯ E]
    [IsDedekindDomain C] [Algebra C E] [IsFractionRing C E] [IsScalarTower k[X] C E]
    [Algebra K E] [Algebra A E] [Algebra B E] [IsScalarTower A B E] [IsScalarTower B C E] [IsScalarTower B K E]
    (P : OnePole.RationalInfinity k E) (w : Valuation E ℤᵐ⁰) (hP : P.point.valuation E=w)
    (raw : R →ₐ[A] E) (sameX : raw X₀=algebraMap C E X₁) (sameY : raw Y₀=algebraMap C E Y₁)
    (res : ∀ a : K, w (algebraMap K E a)=(v a)^(q.choice.m+q.choice.n))
    (hy : (w (raw Y₀)).log=q.choice.m*(v (algebraMap A K e)).log)
    {s : ℚ} (hs : 0<s) (large : 1 ≤ s*(w (raw X₀)).log)
    (g : R) (hg : g ∣ algebraMap A R (lift f)) (small : s*(w (raw g)).log < 1) :
    ∃ (d : A) (a : ℕ), d ∣ lift f ∧ g=algebraMap A R d * Y₀ ^ a := by
  let normal := (Algebra.ofId C E).restrictScalars B
  have compat (a : A) : normal (algebraMap B C (π a)) = algebraMap K E (algebraMap A K a) := by
    rw [normal.commutes,IsScalarTower.algebraMap_apply A B K,←IsScalarTower.algebraMap_apply B K E]
  have prod : normal X₁*normal Y₁=algebraMap K E (algebraMap A K e) := by
    rw [← map_mul,mul_coordinates,compat]
  have he : e≠0 := fun h => by simp [h] at hp
  have hu := nonunit_of_positive_regular_pole v reg (b := π e)
    (by rwa [← IsScalarTower.algebraMap_apply A B K])
  obtain ⟨classes,_,balance⟩ := ordinary_classes_of_measured_ratio (A := B) v w q.choice.m_pos
    q.choice.prime hp newton res prod (sameY ▸ hy)
  apply ordinary_registered_descent q lift f hb multiple served T registered inj hf he hu hF v hp first cut k P g hg
  · change PoleClasses (A := B) ((P.point.valuation E).comap normal.toRingHom) X₁ Y₁ _ _
    rw [hP]
    exact classes.comap normal w
  · change _ * (((P.point.valuation E) (normal Y₁)).log : ℝ) = _ * (((P.point.valuation E) (normal _)).log : ℝ)
    rw [hP,compat]
    exact balance
  · change ((P.point.valuation E) (normal _)).log < ((P.point.valuation E) (normal X₁)).log
    rw [hP]
    exact normalized_pole_lt_of_scaled_size e 0 q.lower _ _ raw normal w sameX sameY g hs small large
  · refine ⟨q.choice.m+q.choice.n,q.choice.prime.pos,fun a => ?_⟩
    change (P.point.valuation E) (normal _) = _
    rw [hP,compat,res]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

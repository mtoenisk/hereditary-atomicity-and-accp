import HereditaryAtomicity.PrimeCounterexample.MixedUnionCutoffs
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveUnion

/-! # Restriction of the absolute geometric norm degree to an arithmetic union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

open CharTwoCounterexample MixedDivisorDegree MixedPrincipalSize
open CharTwoCounterexample.StageUnion (inclusion)

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {s : ℕ} {u : Fin s → S} {ρ : Type*} [Fintype ρ] {a : ρ → S}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))
local notation "Ω" => ConstantClosure p
variable {ι : Type*} [Algebra (Seed ι (ConstantClosure p)) U] (G : ℕ →o Subalgebra (Seed ι (ConstantClosure p)) U)
local notation "W" => StageUnion.ring G
variable (hG : V.unionRing ≤ (StageUnion.ring G).toSubring)

theorem union_le_absolute (cover : ∀ i, ∃ j, V.ring i ≤ (G j).toSubring) : V.unionRing ≤ (StageUnion.ring G).toSubring := by
  intro x hx
  obtain ⟨i,hi⟩ := V.stage_cover ⟨x,hx⟩
  obtain ⟨j,hj⟩ := cover i
  exact (le_iSup G j) (hj hi)

variable [∀ i, IsIntegrallyClosed (G i)] [∀ i, Module.Finite (Seed ι (ConstantClosure p)) (G i)]
    [∀ i, FaithfulSMul (Seed ι (ConstantClosure p)) (G i)]

private def restrictDegree {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    (L : NonnegativeAdditiveLength B) (f : A →+* B) (hf : Function.Injective f) :
    NonnegativeAdditiveLength A where
  degree x := L.degree (f x)
  nonneg x hx := L.nonneg (f x) ((map_ne_zero_iff f hf).mpr hx)
  map_mul x y hx hy := by
    rw [map_mul]
    exact L.map_mul (f x) (f y) ((map_ne_zero_iff f hf).mpr hx) ((map_ne_zero_iff f hf).mpr hy)

/-- The single arithmetic size used throughout the construction is the
restriction of the geometric norm degree on the absolute union. -/
def absoluteLength : NonnegativeAdditiveLength V.unionRing :=
  restrictDegree (MixedUnionSize.length G) (Subring.inclusion hG) (Subring.inclusion_injective hG)

/-- Compute the arithmetic degree on any old, ordinary, or balanced stage
containing that same ambient element. -/
theorem absoluteLength_stage (i : ℕ) (x : V.unionRing) (g : G i) (h : (x : U) = g) :
    (V.absoluteLength G hG).degree x = size (ι := ι) (k := Ω) (G i) g := by
  change (MixedUnionSize.length G).degree (Subring.inclusion hG x) = _
  have eq : Subring.inclusion hG x = inclusion G i g := Subtype.ext h
  rw [eq,MixedUnionSize.length_inclusion]

/-- The same calculation in a named geometric carrier identified with
a half stage, allowing its own normality and finiteness witnesses. -/
theorem absoluteLength_carrier (i : ℕ) (D : Subalgebra (Seed ι Ω) U)
    [IsIntegrallyClosed D] [Module.Finite (Seed ι Ω) D] [FaithfulSMul (Seed ι Ω) D]
    (hd : D = G i) (x : V.unionRing) (g : D) (h : (x : U) = g) :
    (V.absoluteLength G hG).degree x = size (ι := ι) (k := Ω) D g := by
  subst D
  exact V.absoluteLength_stage G hG i x g h

local instance absoluteFractionAlgebra (i : ℕ) : Algebra (FractionRing (Seed ι Ω)) (FractionRing (G i)) :=
  FractionRing.liftAlgebra (Seed ι Ω) (FractionRing (G i))

variable [Nonempty ι] [∀ i, Algebra (ConstantClosure p) (G i)] [∀ i, IsScalarTower (ConstantClosure p) (Seed ι (ConstantClosure p)) (G i)]
    [∀ i, Algebra.IsSeparable (FractionRing (Seed ι (ConstantClosure p))) (FractionRing (G i))]
    [Algebra (ConstantClosure p) (StageUnion.ring G)] [IsScalarTower (ConstantClosure p) (Seed ι (ConstantClosure p)) (StageUnion.ring G)]

/-- A zero-degree arithmetic function is integral over the prime field, even
though the size is computed after adjoining the full algebraic closure. -/
theorem absoluteLength_zero_integral [Algebra (ZMod p) V.unionRing]
    (unique : ∀ i, ∃ q : BoundaryFibre (ι := ι) (k := Ω) (G i), ∀ t, t = q)
    (x : V.unionRing) (hx : x ≠ 0) (hz : (V.absoluteLength G hG).degree x = 0) : IsIntegral (ZMod p) x := by
  let : Algebra (ZMod p) W := ((algebraMap Ω W).comp (algebraMap (ZMod p) Ω)).toAlgebra
  let : IsScalarTower (ZMod p) Ω W := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : V.unionRing →ₐ[ZMod p] W := ⟨Subring.inclusion hG,fun c => RingHom.congr_fun
    (Subsingleton.elim ((Subring.inclusion hG).comp (algebraMap (ZMod p) V.unionRing)) (algebraMap (ZMod p) W)) c⟩
  exact (isIntegral_algHom_iff j (Subring.inclusion_injective hG)).mp
    (MixedUnionSize.integral_over_prime_of_length_zero G unique (j x)
      ((map_ne_zero_iff _ (Subring.inclusion_injective hG)).mpr hx) hz)

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

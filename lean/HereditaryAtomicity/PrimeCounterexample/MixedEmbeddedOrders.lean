import HereditaryAtomicity.PrimeCounterexample.MixedFutureOrders
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Flat

/-! # A common future cutoff for elements of the embedded mixed run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedDivisorMarking

open AffinePerfection MixedAffineFormula MixedZeroOrders

variable {S R U : Type*} [CommRing S] [Nontrivial S] [CommRing R] [Field U]
    [Algebra S R] [Algebra R U]
variable (A : ℕ →o Subalgebra R U) [∀ i, IsIntegrallyClosed (A i)]
    [∀ i, IsNoetherianRing (A i)] [∀ i, Module.Finite R (A i)]
    [∀ i, Algebra S (A i)] [∀ i, IsScalarTower S R (A i)] [∀ i, FaithfulSMul S (A i)]

/-- Every dividend gets a uniform protected tail on its actual embedded run.
S is the original countable polynomial seed, and R may use the final constants.
The ordinary successor tests only the prescribed finite list at that round. -/
theorem embedded_future_orders (u : ℕ → S) (hu : Function.Surjective u) (ordinary : ℕ → Prop)
    (hord : ∀ i, ordinary i → ∀ P ∈ marked (A i) u i,
      (P.val.asIdeal.map (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom).IsRadical)
    (hbal : ∀ i, ¬ordinary i → (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom.Flat ∧
      (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom.Etale)
    {j : ℕ} (w : A j) (hw : w ≠ 0) (hint : IsIntegral S w) :
    ∃ c ≥ j, ∃ Rmax : ℕ, ∀ i (_ : c ≤ i) (hji : j ≤ i), ∀ P : Zeros
      (Subalgebra.inclusion (A.monotone hji) w), P.val ∈ marked (A i) u i ∧
      affineOrder (A i) P.val (Subalgebra.inclusion (A.monotone hji) w) ≤ (Rmax : ℤ) := by
  let D (i : ℕ) : Type _ := A (j+i)
  let φ (i : ℕ) := Subalgebra.inclusion (A.monotone (Nat.le_succ (j+i)))
  let (i : ℕ) : Algebra (D i) (D (i+1)) := (φ i).toAlgebra
  let (i : ℕ) : FaithfulSMul (D i) (D (i+1)) := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (Subalgebra.inclusion_injective _)
  let (i : ℕ) : IsScalarTower R (D i) (D (i+1)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let (i : ℕ) : Module.Finite (D i) (D (i+1)) := .of_restrictScalars_finite R _ _
  let (i : ℕ) : IsScalarTower S (D i) (D (i+1)) := IsScalarTower.of_algebraMap_eq fun s => by
    rw [IsScalarTower.algebraMap_apply S R (D i), IsScalarTower.algebraMap_apply S R (D (i+1))]
    exact (φ i).commutes (algebraMap S R s) |>.symm
  let f (i : ℕ) : D i := Subalgebra.inclusion (A.monotone (Nat.le_add_right j i)) w
  obtain ⟨c,N,h⟩ := future_orders D u hu j ordinary f hw hint (fun _ => rfl)
    (fun i => hord (j+i)) (fun i => hbal (j+i))
  refine ⟨j+c,Nat.le_add_right _ _,N,fun i hi hji => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hji
  exact (h n (by omega)).1

end HereditaryAtomicity.PrimeCounterexample.MixedDivisorMarking

import HereditaryAtomicity.PrimeCounterexample.MixedUnionCutoffs
import HereditaryAtomicity.PrimeCounterexample.MixedEndpointConclusion
import HereditaryAtomicity.PrimeCounterexample.MixedPrimeAlgebra

/-! # True geometric size for the one-endpoint arithmetic union -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedEndpoints

open CharTwoCounterexample StageUnion SmallDivisorDescent MixedDivisorDegree MixedPrincipalSize MixedInfinityNorm
open scoped WithZero nonZeroDivisors
open scoped MixedPrimeAlgebra
attribute [local instance] FractionRing.liftAlgebra

variable {ι k : Type*} [Field k] [Finite ι] [Nonempty ι]
variable (B : Type*) [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra (Seed ι k) B]
  [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
  [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B)]

omit [Finite ι] in
/-- Restrict the actual geometric boundary to an embedded arithmetic stage.
All arithmetic functions of positive normalized size have positive pole
order there, including after enlargement of the constant field. -/
theorem exists_arithmetic_pole {A : Type*} [CommRing A] [IsDomain A] (f : A →+* B)
    (hf : Function.Injective f) (Q : BoundaryFibre (ι := ι) (k := k) B) (hQ : ∀ q, q = Q) :
    ∃ v : Valuation (FractionRing A) ℤᵐ⁰, ∀ x : A, x ≠ 0 →
      0 < size (ι := ι) (k := k) B (f x) → 0 < (v (algebraMap A _ x)).log := by
  let K := FractionRing (Seed ι k)
  let L := FractionRing B
  let V := BoundaryBase ι k (K := K)
  let P := IsDiscreteValuationRing.maximalIdeal V
  let : FiniteDimensional K L := .of_isLocalization (Seed ι k) B (Seed ι k)⁰
  let : IsDedekindDomain (integralClosure V L) := integralClosure.isDedekindDomain V K L
  let : IsFractionRing (integralClosure V L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension V K L _
  let : Module.Finite V (integralClosure V L) := IsIntegralClosure.finite V K L _
  let : Module.IsTorsionFree V L := Module.IsTorsionFree.trans_faithfulSMul V K L
  let : Module.IsTorsionFree V (integralClosure V L) := IsIntegralClosure.isTorsionFree V L
  let g := (algebraMap B L).comp f
  have hg : Function.Injective g := (IsFractionRing.injective B L).comp hf
  refine ⟨((above P Q).valuation L).comap (IsFractionRing.lift hg),fun x hx hs => ?_⟩
  change 0 < (((above P Q).valuation L) (IsFractionRing.lift hg (algebraMap A (FractionRing A) x))).log
  rw [IsFractionRing.lift_algebraMap]
  change 0 < boundaryPole B Q (f x)
  rw [size_eq_boundary B Q hQ (f x) ((map_ne_zero_iff _ hf).mpr hx)] at hs
  have hp : 0 < 8 * (boundaryPole B Q (f x) : ℝ) :=
    (div_pos_iff_of_pos_right (by exact_mod_cast (Q.val.ramificationIdx_pos V))).mp hs
  exact_mod_cast (show (0 : ℝ) < boundaryPole B Q (f x) by linarith)

section Union

open MixedPoints

variable {p s : ℕ} [Fact p.Prime]
  {C : ℕ → IntermediateField (ZMod p) (Geometry p)}

variable {U : Type} [Field U] [Algebra (Seed (Fin (s+1)) (FinalConstants p C)) U] (G : ℕ →o Subalgebra (Seed (Fin (s+1)) (FinalConstants p C)) U)
  [∀ i, IsIntegrallyClosed (G i)] [∀ i, Module.Finite (Seed (Fin (s+1)) (FinalConstants p C)) (G i)] [∀ i, FaithfulSMul (Seed (Fin (s+1)) (FinalConstants p C)) (G i)]
  [∀ i, Algebra (FinalConstants p C) (G i)] [∀ i, IsScalarTower (FinalConstants p C) (Seed (Fin (s+1)) (FinalConstants p C)) (G i)]

private abbrev geometricFractionAlgebra (T : Type*) [CommRing T] [IsDomain T]
    [Algebra (Seed ι k) T] [FaithfulSMul (Seed ι k) T] :
    Algebra (FractionRing (Seed ι k)) (FractionRing T) := FractionRing.liftAlgebra _ _

local instance (i : ℕ) : Algebra (FractionRing (Seed (Fin (s+1)) (FinalConstants p C))) (FractionRing (G i)) :=
  geometricFractionAlgebra (ι := Fin (s+1)) (k := (FinalConstants p C)) (G i)

variable [∀ i, Algebra.IsSeparable (FractionRing (Seed (Fin (s+1)) (FinalConstants p C))) (FractionRing (G i))]
  [Algebra (FinalConstants p C) (ring G)] [IsScalarTower (FinalConstants p C) (Seed (Fin (s+1)) (FinalConstants p C)) (ring G)] [CharP (ring G) p] [Algebra (ZMod p) (ring G)]

variable {A : ℕ → Subring (ring G)} {e : (i : ℕ) → A i} {y : (i : ℕ) → A (i+1)}
  {u : Fin s → (ring G)} {θ : ℕ → (FinalConstants p C)} {N : ℕ → ℕ}

/-- The single-boundary formula and the geometric small-divisor descent
give factorization in the same union as the registered arithmetic rounds.
The old finite rings may use different finite fields of constants. -/
theorem conclusion_of_geometric_tails
    [∀ i, Algebra.FiniteType (ZMod p) (A i)] [∀ i, IsIntegrallyClosed (A i)]
    [∀ i, IsDomain (TensorProduct (FinalConstants p C) (Geometry p) (G i))]
    (T : OrdinaryRounds A (fun i => (e i : (ring G))) (fun i => (y i : (ring G))) u θ N)
    {K : Type*} [Field K] [Algebra (FinalConstants p C) K] (f : (ring G) →ₐ[(FinalConstants p C)] K) (P : ProjectionData T f)
    (seed : MvPolynomial (Fin (s+1)) (ZMod p) →+* (ring G)) (hsi : Function.Injective seed)
    (hse : seed.IsIntegral) (hint : ∀ i, (A i).subtype.IsIntegral)
    (mono : Monotone A) (cover : ∀ z : (ring G), ∃ i, z ∈ A i)
    (sep : ∀ {r : ℕ} (b : ℕ → BoundedRatioBlock (FinalConstants p C) r), BoundedRatioBlock.Ordered b →
      ∀ f g : (ring G) →+* Geometry p, (∀ n, f ((b n).value (fun i => (y i : (ring G)))) =
        g ((b n).value (fun i => (y i : (ring G))))) → f = g)
    (lifts : Lifts A e y p mono) (rad : ∀ i, IsRadical (e i)) (he : ∀ i, (e i : (ring G)) ≠ 0)
    (hy : ∀ i, 0 < (MixedUnionSize.length G).degree (y i : (ring G)))
    (unique : ∀ i, ∃ Q : BoundaryFibre (ι := Fin (s+1)) (k := (FinalConstants p C)) (G i), ∀ q, q = Q)
    (geo : ℕ → ℕ) (embed : ∀ i, A i →+* G (geo i))
    (fixes : ∀ i x, inclusion G (geo i) (embed i x) = (x : (ring G)))
    (ordinary : ℕ → Prop) (coord : ∀ i, G (i+1)) (index : ℕ → ℕ)
    (hinj : Set.InjOn index {i | ordinary i})
    (ht : ∀ i, ordinary i → (y (index i) : (ring G)) = inclusion G (i+1) (coord i))
    (tails : MixedUnionSize.DivisorTails G ordinary coord)
    (split : ∀ i (z : A i), (∀ w : FractionRing (A i), w^p ≠ algebraMap (A i) _ z) → e i ∣ z →
      ∃ (b c : (ring G)) (m n : ℕ), b*c = z ∧ ¬ p ∣ m ∧ p ∣ m+n ∧ b^m+c^n=1 ∧
        Survives A e p b ∧ Survives A e p c) :
    Conclusion p (s+1) (ring G) (fun i => (e i : (ring G))) := by
  let : IsScalarTower (ZMod p) (FinalConstants p C) (ring G) := IsScalarTower.of_algebraMap_eq fun z => RingHom.congr_fun
    (Subsingleton.elim (algebraMap (ZMod p) (ring G)) ((algebraMap (FinalConstants p C) (ring G)).comp (algebraMap (ZMod p) (FinalConstants p C)))) z
  have hc (z : (ring G)) (hz : z ≠ 0) (hs : (MixedUnionSize.length G).degree z = 0) :
      IsIntegral (ZMod p) z :=
    MixedUnionSize.integral_over_prime_of_length_zero (p := p) G unique z hz hs
  have hin (i : ℕ) : Function.Injective (embed i) := fun a b h => Subtype.ext
    ((fixes i a).symm.trans ((congrArg (inclusion G (geo i)) h).trans (fixes i b)))
  choose Q hQ using unique
  choose v hv using fun i => exists_arithmetic_pole (G (geo i)) (embed i) (hin i) (Q (geo i)) (hQ (geo i))
  apply conclusion_of_mixed_rounds T f P seed hsi hse hint mono cover sep lifts rad he
    (MixedUnionSize.length G) hy hc _ v _ split
  · intro z hz _
    exact MixedUnionSize.small_blocks_of_tails (Ω := Geometry p) G (fun i => ⟨Q i,hQ i⟩) ordinary coord index hinj
      (fun i => (y i : (ring G))) ht tails z hz
  · intro i x hx
    have hn : (x : (ring G)) ≠ 0 := fun h => hx (h ▸ isIntegral_zero)
    apply hv i x (fun h => hn (congrArg Subtype.val h))
    have hs : 0 < (MixedUnionSize.length G).degree (x : (ring G)) := lt_of_le_of_ne
      ((MixedUnionSize.length G).nonneg _ hn) (fun h => hx (hc _ hn h.symm))
    rw [← fixes i x, MixedUnionSize.length_inclusion] at hs
    exact hs

end Union

end HereditaryAtomicity.PrimeCounterexample.MixedEndpoints

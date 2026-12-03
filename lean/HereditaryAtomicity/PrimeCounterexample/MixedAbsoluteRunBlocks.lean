import HereditaryAtomicity.PrimeCounterexample.MixedAbsoluteRunHalves
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticState
import HereditaryAtomicity.PrimeCounterexample.MixedProportionalConstants

/-! # Descend absolute bounded ratio blocks to their actual finite coefficient fields -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

open CharTwoCounterexample MixedDivisorDegree MixedPrincipalSize MixedPoints
open CharTwoCounterexample.StageUnion (inclusion)
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {s : ℕ} {u : Fin s → S} {ρ : Type*} [Fintype ρ] {a : ρ → S}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))
local notation "Ω" => ConstantClosure p

/-- Two elements and their whole ratio-block denominator belong to a single
arithmetic stage. Proportionality over the closure puts their coefficient in
the very constant field selected at that stage. -/
theorem proportional_constant (tensor : ∀ i, (V.state i).geometricallyIntegral)
    (c : Ω) (z b : V.unionRing) (hb : b ≠ 0) (hz : (z : U) = algebraMap Ω U c * (b : U)) :
    c ∈ FinalConstants p V.C := by
  obtain ⟨i,hi⟩ := V.stage_cover z
  obtain ⟨j,hj⟩ := V.stage_cover b
  let d := max i j
  let Z := V.state d
  let z' : Z.A := ⟨(z : U), V.increasing (le_max_left i j) hi⟩
  let b' : Z.A := ⟨(b : U), V.increasing (le_max_right i j) hj⟩
  let := Z.ambientAlgebra
  let := Z.coefficientAlgebra
  let := Z.ambientTower
  let := Z.coefficientTower
  let : Algebra.IsIntegral Z.k Ω := Algebra.IsIntegral.tower_top (ZMod p)
  let : IsDomain (Ω ⊗[Z.k] Z.A) := tensor d
  obtain ⟨c',hc'⟩ := MixedCommonImage.scalar_of_proportional (k := Z.k) Z.A c z' b'
    (fun h => hb (Subtype.ext (congrArg (fun v : Z.A => (v : U)) h))) hz
  rw [← hc',V.final_constants_eq]
  exact le_iSup V.constants d c'.property

variable {ι : Type*} [Nonempty ι] [Algebra (Seed ι (ConstantClosure p)) U] [IsScalarTower (ConstantClosure p) (Seed ι (ConstantClosure p)) U]
    (G : ℕ →o Subalgebra (Seed ι (ConstantClosure p)) U)
local notation "W" => StageUnion.ring G
variable (hG : V.unionRing ≤ (StageUnion.ring G).toSubring)
    [∀ i, IsIntegrallyClosed (G i)] [∀ i, Module.Finite (Seed ι (ConstantClosure p)) (G i)]
    [∀ i, FaithfulSMul (Seed ι (ConstantClosure p)) (G i)] [∀ i, Algebra (ConstantClosure p) (G i)] [∀ i, IsScalarTower (ConstantClosure p) (Seed ι (ConstantClosure p)) (G i)]
local instance absoluteFractionAlgebra' (i : ℕ) : Algebra (FractionRing (Seed ι Ω)) (FractionRing (G i)) :=
  FractionRing.liftAlgebra (Seed ι Ω) (FractionRing (G i))
variable [∀ i, Algebra.IsSeparable (FractionRing (Seed ι (ConstantClosure p))) (FractionRing (G i))]
    [Algebra (ConstantClosure p) (StageUnion.ring G)] [IsScalarTower (ConstantClosure p) (Seed ι (ConstantClosure p)) (StageUnion.ring G)]

/-- The arithmetic union inherits the bounded-divisor result for exactly
the same geometric cutoffs, size, exponents and ordinary ratios. -/
theorem absolute_small_blocks_of_tails (tensor : ∀ i, (V.state i).geometricallyIntegral)
    (unique : ∀ i, ∃ q : BoundaryFibre (ι := ι) (k := Ω) (G i), ∀ t, t = q)
    (ordinary : ℕ → Prop) (coord : ∀ i, G (i+1)) (index : ℕ → ℕ)
    (hinj : Set.InjOn index {i | ordinary i})
    (hratio : ∀ i, ordinary i → (V.y (index i) : U) = (coord i : U))
    (tails : MixedUnionSize.DivisorTails G ordinary coord) (z : V.unionRing) (hz : z ≠ 0) :
    HasSmallBlockDivisors (V.absoluteLength G hG) (FinalConstants p V.C) V.y z := by
  let E := Subring.inclusion hG
  let t (i : ℕ) := E (V.y i)
  let (i : ℕ) : IsDomain (Ω ⊗[Ω] G i) := (Algebra.TensorProduct.lid Ω (G i)).injective.isDomain _
  obtain ⟨R,ε,hε,form⟩ := MixedUnionSize.small_blocks_of_tails («Ω» := Ω) G unique ordinary coord index hinj t
    (fun i hi => Subtype.ext (hratio i hi)) tails (E z) ((map_ne_zero_iff E (Subring.inclusion_injective hG)).mpr hz)
  refine ⟨R,ε,hε,?_⟩
  intro w hw hp hsmall
  obtain ⟨J,n,c,hc,eq,hn⟩ := form (E w) (map_dvd E hw) hp hsmall
  let b : V.unionRing := ∏ j ∈ J, V.y j ^ n j
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    pow_ne_zero _ (fun h => (V.round j).chosen.y_ne (congrArg Subtype.val h))
  have hcast (d : Ω) : (algebraMap Ω W d : U) = algebraMap Ω U d := ((W).val.restrictScalars Ω).commutes d
  have he : (w : U) = algebraMap Ω U c * (b : U) := by
    change E w = algebraMap Ω W c * ∏ j ∈ J, t j ^ n j at eq
    have eb : E b = ∏ j ∈ J, t j ^ n j := by simp only [b,map_prod,map_pow,t]
    rw [← eb] at eq
    have heq := congrArg (fun x : W => (x : U)) eq
    change (w : U) = ((algebraMap Ω W c : W) : U) * (b : U) at heq
    exact heq.trans (congrArg (· * (b : U)) (hcast c))
  let c' : FinalConstants p V.C := ⟨c,V.proportional_constant tensor c w b hb he⟩
  refine ⟨J,n,c',fun h => hc (congrArg Subtype.val h),?_,hn⟩
  apply Subtype.ext
  change (w : U) = ((algebraMap (FinalConstants p V.C) V.unionRing c' *
    ∏ j ∈ J, V.y j ^ n j : V.unionRing) : U)
  exact he

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

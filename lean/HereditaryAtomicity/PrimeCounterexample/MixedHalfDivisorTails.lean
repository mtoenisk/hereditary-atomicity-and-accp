import HereditaryAtomicity.PrimeCounterexample.MixedRunBudget
import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedOrders
import HereditaryAtomicity.PrimeCounterexample.MixedRoundBlocks

/-! # Divisor cutoffs in the interleaved half stages of a realized mixed run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

open MixedDivisorDegree MixedDivisorMarking MixedUnionSize MixedPrincipalSize MixedAffineFormula MixedZeroOrders
open AffinePerfection

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {s : ℕ} {u : Fin s → S} {ρ : Type*} [Fintype ρ] {a : ρ → S}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
variable (V : Run (p := p) (u := u) (a := a) (ha := ha))
variable {ι k T : Type*} [Field k] [CommRing T] [Nontrivial T] [Algebra T (Seed ι k)] [Algebra (Seed ι k) U]
    (G : ℕ →o Subalgebra (Seed ι k) U) [∀ i, IsIntegrallyClosed (G i)] [∀ i, IsNoetherianRing (G i)]
    [∀ i, Module.Finite (Seed ι k) (G i)] [∀ i, FaithfulSMul (Seed ι k) (G i)]
    [∀ i, Algebra T (G i)] [∀ i, IsScalarTower T (Seed ι k) (G i)] [∀ i, FaithfulSMul T (G i)]
    [∀ i, Algebra.IsIntegral T (G i)]

omit [Nontrivial T] in
/-- Repeating the seed enumeration at odd half stages exposes exactly the
first i+1 hypersurfaces to coefficient selection at ordinary round i. -/
theorem half_marks {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Algebra T A] [FaithfulSMul T A] (enum : ℕ → T) (j : ℕ) (P : HeightOnePoint A) :
    P ∈ marked A (fun n => enum (n/2)) j ↔ P ∈ marked A enum (j/2) := by
  rw [mem_marked,mem_marked]
  constructor
  · rintro ⟨n,hn,hz,hP⟩
    exact ⟨n/2, by omega,hz,hP⟩
  · rintro ⟨n,hn,hz,hP⟩
    exact ⟨2*n,by omega,by simpa using hz,by simpa using hP⟩

/-- The geometric half-stage count can grow twice as fast as the arithmetic
round count. Multiplicity stabilization is measured on the half stages, while
the dyadic degree estimates are measured in the actual ordinary round. -/
theorem half_divisor_tails (L : NonnegativeAdditiveLength V.unionRing)
    (hseed : L.degree (V.e 0) = 8)
    (hsize : ∀ i, (((V.round i).prep.weights.m + (V.round i).prep.weights.n : ℕ) : ℝ) * L.degree (V.y i) =
      (V.round i).prep.weights.m * L.degree (V.e i))
    (enum : ℕ → T) (henum : Function.Surjective enum) (t : ∀ j, G (j+1))
    (hord : ∀ j, j%2=0 → ∀ P ∈ marked (G j) enum (j/2),
      (P.val.asIdeal.map (Subalgebra.inclusion (G.monotone (Nat.le_succ j))).toRingHom).IsRadical)
    (hbal : ∀ j, j%2≠0 → (Subalgebra.inclusion (G.monotone (Nat.le_succ j))).toRingHom.Flat ∧
      (Subalgebra.inclusion (G.monotone (Nat.le_succ j))).toRingHom.Etale)
    (hgap : ∀ j, j%2≠0 → ∀ g : G (j+1), (g : U) ∉ G j → 1 ≤ size (ι := ι) (k := k) (G (j+1)) g)
    (hone : ∀ j, j%2=0 → ∀ (b : G j) (g : G (j+1)) (R : ℕ), b ≠ 0 →
      g ∣ Subalgebra.inclusion (G.monotone (Nat.le_succ j)) b →
      size (ι := ι) (k := k) (G (j+1)) g < 1 →
      2*(V.round (j/2)).prep.weights.m*R ≤ (V.round (j/2)).prep.weights.m+(V.round (j/2)).prep.weights.n →
      2*size (ι := ι) (k := k) (G j) b < (V.round (j/2)).prep.weights.m * L.degree (V.e (j/2)) →
      (∀ P : Zeros b, P.val ∈ marked (G j) enum (j/2) ∧ affineOrder (G j) P.val b ≤ (R : ℤ)) →
      ∃ (x : G j) (d : ℕ), x ∣ b ∧ d ≤ R ∧ (g : U) = (x : U)*(t j : U)^d) :
    DivisorTails G (fun j => j%2=0) t := by
  apply divisorTails_of_eventual_descent G _ t hgap
  intro j f hf
  let enum' (n : ℕ) := enum (n/2)
  have hsurj : Function.Surjective enum' := by
    intro z
    obtain ⟨n,rfl⟩ := henum z
    exact ⟨2*n,by simp [enum']⟩
  obtain ⟨b₀,hj,R,orders⟩ := embedded_future_orders G enum' hsurj (fun n => n%2=0)
    (fun n h P hP => hord n h P ((half_marks enum n P).mp hP)) hbal f hf (Algebra.IsIntegral.isIntegral f)
  obtain ⟨C,hC,num⟩ := V.ordinary_numerical_cutoff L b₀ R (size (ι := ι) (k := k) (G j) f) hseed hsize
  refine ⟨2*C,by omega,R,fun i hi hji hmod g hg hsmall => ?_⟩
  obtain ⟨hdeg,htop⟩ := num (i/2) (by omega)
  let b := Subalgebra.inclusion (G.monotone hji) f
  have hb : b ≠ 0 := (map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr hf
  have hbs : size (ι := ι) (k := k) (G i) b = size (ι := ι) (k := k) (G j) f :=
    size_inclusion G hji f
  exact hone i hmod b g R hb hg hsmall hdeg (by rw [hbs]; exact htop) (fun P => by
    obtain ⟨hm,hmul⟩ := orders i (by omega) hji P
    exact ⟨(half_marks enum i P.val).mp hm,hmul⟩)

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.Run

import HereditaryAtomicity.PrimeCounterexample.TwoEndpointChosenTags
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointFactorization
import HereditaryAtomicity.PrimeCounterexample.MixedHalfDivisorTails

/-! # Divisor cutoffs measured in actual alternating ordinary rounds -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History
open MixedAdaptiveTower MixedRoundPreparation MixedDivisorDegree MixedDivisorMarking
open MixedUnionSize MixedPrincipalSize MixedAffineFormula MixedZeroOrders AffinePerfection

variable {p s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {eligible : (i : ℕ) → Adaptive.State p S i → U → Prop}
    (V : History u eligible)

theorem ordinary_m_increases (i : ℕ) : (V.choice i).data.weights.m < (V.choice (i+1)).data.weights.m := by
  let W := (V.choice (i+1)).data.weights
  have hm : (V.choice i).data.weights.m ≤ priorPeak (V.beforeOrdinary (i+1)) := by
    apply le_trans _ (Finset.le_sup (f := (V.stage (i+1)).m) (Finset.mem_univ (Fin.last i)))
    rw [V.next_eq i]
    simp [Choice.next,Selected.next]
  exact (hm.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0<16) W.positive))).trans_lt W.decreases

theorem ordinary_numerical_cutoff (L : NonnegativeAdditiveLength V.run.domain) (start R : ℕ) (top : ℝ)
    (hseed : ∀ c, L.degree (V.run.ep 0 c) = 8)
    (hsize : ∀ i, let W := (V.choice i).data.weights
      L.degree (V.run.y i) = L.degree (V.run.ep i (colour i)) * W.m / ((W.m+W.n : ℕ) : ℝ)) :
    ∃ C ≥ start, ∀ i ≥ C, let W := (V.choice i).data.weights
      2*W.m*R ≤ W.m+W.n ∧ 2*top < W.m*L.degree (V.run.ep i (colour i)) := by
  let m i := (V.choice i).data.weights.m
  let M i := m i + (V.choice i).data.weights.n
  have hn c : (V.run.atStage 0).endpoint c ≠ 0 := fun h => (V.stage 0).nonzero_at c (congrArg Subtype.val h)
  have budget := V.run.pole_budget L hn m M (fun i => Nat.zero_lt_of_lt (V.choice i).data.weights.m_large)
    (fun i => (V.choice i).data.weights.loss) hseed hsize
  obtain ⟨C,hC,good⟩ := MixedDivisorMarking.numerical_cutoff start 0 R top
  refine ⟨C,by simpa using hC,fun i hi => ?_⟩
  have hm (j : ℕ) : j ≤ m j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact ih.trans_lt (V.ordinary_m_increases j)
  have hpow : 2^(i+3) ≤ 2^(i+4) := Nat.pow_le_pow_right (by decide) (by omega)
  have he : 1 ≤ L.degree (V.run.ep i (colour i)) := (by norm_num : (1:ℝ) ≤ 7).trans ((budget i).1 _).1.le
  exact (good i (m i) (M i) _ hi (hm i) ((Nat.mul_le_mul_right _ hpow).trans_lt (V.choice i).data.weights.loss) he).2

variable {ι k T : Type*} [Field k] [CommRing T] [Nontrivial T] [Algebra T (Seed ι k)] [Algebra (Seed ι k) U]
    (G : ℕ →o Subalgebra (Seed ι k) U) [∀ i, IsIntegrallyClosed (G i)] [∀ i, IsNoetherianRing (G i)]
    [∀ i, Module.Finite (Seed ι k) (G i)] [∀ i, FaithfulSMul (Seed ι k) (G i)]
    [∀ i, Algebra T (G i)] [∀ i, IsScalarTower T (Seed ι k) (G i)] [∀ i, FaithfulSMul T (G i)]
    [∀ i, Algebra.IsIntegral T (G i)]

/-- The geometric half-stage count can grow twice as fast as the arithmetic
round count. Multiplicity stabilization is measured on the half stages, while
the dyadic degree estimates are measured in the actual ordinary round. -/
theorem half_divisor_tails (L : NonnegativeAdditiveLength V.run.domain)
    (hseed : ∀ c, L.degree (V.run.ep 0 c) = 8)
    (hsize : ∀ i, let W := (V.choice i).data.weights
      L.degree (V.run.y i) = L.degree (V.run.ep i (colour i)) * W.m / ((W.m+W.n : ℕ) : ℝ))
    (enum : ℕ → T) (henum : Function.Surjective enum) (t : ∀ j, G (j+1))
    (hord : ∀ j, j%2=1 → ∀ P ∈ marked (G j) enum (j/2),
      (P.val.asIdeal.map (Subalgebra.inclusion (G.monotone (Nat.le_succ j))).toRingHom).IsRadical)
    (hbal : ∀ j, j%2≠1 → (Subalgebra.inclusion (G.monotone (Nat.le_succ j))).toRingHom.Flat ∧
      (Subalgebra.inclusion (G.monotone (Nat.le_succ j))).toRingHom.Etale)
    (hgap : ∀ j, j%2≠1 → ∀ g : G (j+1), (g : U) ∉ G j → 1 ≤ size (ι := ι) (k := k) (G (j+1)) g)
    (hone : ∀ j, j%2=1 → ∀ (b : G j) (g : G (j+1)) (R : ℕ), b ≠ 0 →
      g ∣ Subalgebra.inclusion (G.monotone (Nat.le_succ j)) b →
      size (ι := ι) (k := k) (G (j+1)) g < 1 →
      2*(V.choice (j/2)).data.weights.m*R ≤ (V.choice (j/2)).data.weights.m+(V.choice (j/2)).data.weights.n →
      2*size (ι := ι) (k := k) (G j) b < (V.choice (j/2)).data.weights.m * L.degree (V.run.ep (j/2) (colour (j/2))) →
      (∀ P : Zeros b, P.val ∈ marked (G j) enum (j/2) ∧ affineOrder (G j) P.val b ≤ (R : ℤ)) →
      ∃ (x : G j) (d : ℕ), x ∣ b ∧ d ≤ R ∧ (g : U) = (x : U)*(t j : U)^d) :
    DivisorTails G (fun j => j%2=1) t := by
  apply divisorTails_of_eventual_descent G _ t hgap
  intro j f hf
  let enum' (n : ℕ) := enum (n/2)
  have hsurj : Function.Surjective enum' := by
    intro z
    obtain ⟨n,rfl⟩ := henum z
    exact ⟨2*n,by simp [enum']⟩
  obtain ⟨b₀,hj,R,orders⟩ := embedded_future_orders G enum' hsurj (fun n => n%2=1)
    (fun n h P hP => hord n h P ((MixedAdaptiveTower.Run.half_marks enum n P).mp hP)) hbal f hf (Algebra.IsIntegral.isIntegral f)
  obtain ⟨C,hC,num⟩ := V.ordinary_numerical_cutoff L b₀ R (size (ι := ι) (k := k) (G j) f) hseed hsize
  refine ⟨2*C,by omega,R,fun i hi hji hmod g hg hsmall => ?_⟩
  obtain ⟨hdeg,htop⟩ := num (i/2) (by omega)
  let b := Subalgebra.inclusion (G.monotone hji) f
  have hb : b ≠ 0 := (map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr hf
  have hbs : size (ι := ι) (k := k) (G i) b = size (ι := ι) (k := k) (G j) f :=
    size_inclusion G hji f
  exact hone i hmod b g R hb hg hsmall hdeg (by rw [hbs]; exact htop) (fun P => by
    obtain ⟨hm,hmul⟩ := orders i (by omega) hji P
    exact ⟨(MixedAdaptiveTower.Run.half_marks enum i P.val).mp hm,hmul⟩)

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Adaptive.History

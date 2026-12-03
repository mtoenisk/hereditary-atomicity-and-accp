import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunModels
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunPair
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointMarkedPair

/-! # Descending the actual common divisors to the final-constant seed -/

noncomputable section
set_option maxHeartbeats 1200000
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

open CharTwoCounterexample SmallDivisorDescent StageUnion MixedPoints IdealEndpointPair Factorization
open scoped Classical nonZeroDivisors

variable {p ℓ s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (MixedAdaptiveTower.ConstantClosure p) U]
    {S : Subring U} {u : Fin s → S} {hℓ : 0 < ℓ} (V : IdealEndpointAdaptiveTower.Run p u hℓ)
local notation "k" => FinalConstants p V.C
local instance runCutoffInstance1 : Algebra k U := (V.unionRing.subtype.comp V.scalar).toAlgebra
variable {R : Type*} [CommRing R] [Algebra R U]
  (known : ∀ z : R, algebraMap R U z ∈ Algebra.adjoin (FinalConstants p V.C) (V.ring 0 : Set U))
local notation "G" => V.finalModels known

def finalRatio (i : ℕ) : V.finalModels known (i+1) :=
  ⟨(V.ratio i : U), show (V.ratio i : U) ∈ Algebra.adjoin k (V.ring (i+1) : Set U) from
    Algebra.subset_adjoin (V.y_prior i (i+1) (Nat.lt_succ_self i))⟩

/-- The inclusion of the complete initial model, with its final coefficients. -/
def seedModelToUnion : V.finalModels known 0 →+* V.unionRing :=
  (V.finalModelsEquiv known).toRingHom.comp (inclusion G 0).toRingHom

/-- A divisor of the actual seed parameter descends to the full initial
affine ring. Its coefficient belongs to that ring even when the fixed
polynomial projection is a proper subring of the initial model. -/
theorem classified_pair_of_seed_cutoff (L : NonnegativeAdditiveLength V.unionRing)
    (t₀ s₀ : V.ring 0) (ht₀ : t₀ ≠ 0) (hs₀ : s₀ ≠ 0)
    (hgen : (V.state 0).J = Ideal.span {t₀,s₀}) (hH : (V.state 0).base.endpoint = t₀)
    (hred : ∀ i, ∃ j ≥ i, ((V.state 0).J.map (Subring.inclusion (V.increasing (Nat.zero_le j)))).IsRadical)
    (positive : ∀ i, 0 < L.degree (V.ratio i)) (budget : L.degree (V.intoUnion 0 t₀)/(ℓ : ℝ) < 1)
    (gap : ∀ c : G 0, seedModelToUnion V known c ≠ 0 → ¬ IsUnit (seedModelToUnion V known c) →
      1 ≤ L.degree (seedModelToUnion V known c))
    (size : U → ℝ) (compat : ∀ d : V.unionRing, size d = L.degree d) (bound : ℕ)
    (steps : InterleavedDivisorSteps G (⟨(t₀:U),show (t₀:U) ∈ Algebra.adjoin k (V.ring 0 : Set U) from Algebra.subset_adjoin t₀.property⟩ : G 0)
      (fun _ => True) (finalRatio V known) size bound) :
    let T := V.intoUnion 0 t₀
    let S := V.intoUnion 0 s₀
    BadResidualPair T S ∧ (∀ d, ¬IsMaximalCommonDivisor ({T,S} : Finset V.unionRing) d) ∧
      ¬ IsStronglyAtomicDomain V.unionRing ∧ ¬ IsWeakACCP V.unionRing ∧
      ∀ d : V.unionRing, d ∣ T ∧ d ∣ S ↔ ∃ I : Finset ℕ, Associated d (∏ i ∈ I,V.ratio i) := by
  let f := V.intoUnion 0
  let g := seedModelToUnion V known
  let e := V.finalModelsEquiv known
  let t : G 0 := ⟨t₀,Algebra.subset_adjoin t₀.property⟩
  have ht : t ≠ 0 := fun h => ht₀ (Subtype.ext (congrArg (fun z : G 0 => (z:U)) h))
  have ht' : f t₀ ≠ 0 := (map_ne_zero_iff f (Subring.inclusion_injective _)).mpr ht₀
  have raw := (V.state 0).power
  rw [hgen,hH] at raw
  have raw' : (Ideal.span {t₀,s₀} : Ideal (V.ring 0))^ℓ = Ideal.span {t₀} := raw
  have hp := congrArg (Ideal.map f) raw'
  simp only [Ideal.map_pow,Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at hp
  have desc (d : V.unionRing) (hdt : d ∣ f t₀) (hds : d ∣ f s₀) :
      ∃ I : Finset ℕ, ∃ a : ℕ → ℕ, Associated d (∏ i ∈ I,V.ratio i^a i) := by
    apply monomial_of_marked_descent L hℓ ht' hp budget V.ratio g.range _ ht' _ hdt hds
    · rintro ⟨_,c,rfl⟩
      exact gap c
    · intro x hd hx
      have hd' := map_dvd e.symm.toRingHom hd
      change e.symm x ∣ inclusion G 0 t at hd'
      obtain ⟨c,I,a,_,_,_,he⟩ := steps.union_divisor_form ht (e.symm x) hd' ((compat x).trans_lt hx)
      refine ⟨⟨g c,c,rfl⟩,I,a,Subtype.ext ?_⟩
      change (x:U) = V.unionRing.subtype (g c * ∏ i ∈ I, V.ratio i^a i)
      have hxval : (e.symm x : U) = (x : U) := rfl
      have hcval : (c : U) = V.unionRing.subtype (g c) := rfl
      have hyval (i : ℕ) : (finalRatio V known i : U) = V.unionRing.subtype (V.ratio i) := rfl
      rw [hxval,hcval] at he
      simp only [hyval] at he
      simpa only [map_mul,map_prod,map_pow] using he
  have nonunit (i : ℕ) (hu : IsUnit (V.ratio i)) := (positive i).ne' (L.map_unit _ hu)
  obtain ⟨res,mcd,strong,weak⟩ := V.bad_pair t₀ s₀ ht₀ hs₀ hgen hred nonunit desc
  have gens : V.residual 0 = Ideal.span {f t₀,f s₀} := by
    change (V.state 0).J.map f = _
    rw [hgen]
    change (Ideal.span {t₀,s₀} : Ideal (V.ring 0)).map f = _
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  exact ⟨res,mcd,strong,weak,common_dvd_iff_squarefree V.ratio V.residual gens
    (V.radical_zero hred) V.invertible_zero nonunit V.residual_step desc⟩

theorem bad_pair_of_seed_cutoff (L : NonnegativeAdditiveLength V.unionRing)
    (t₀ s₀ : V.ring 0) (ht₀ : t₀ ≠ 0) (hs₀ : s₀ ≠ 0)
    (hgen : (V.state 0).J = Ideal.span {t₀,s₀}) (hH : (V.state 0).base.endpoint = t₀)
    (hred : ∀ i, ∃ j ≥ i, ((V.state 0).J.map (Subring.inclusion (V.increasing (Nat.zero_le j)))).IsRadical)
    (positive : ∀ i, 0 < L.degree (V.ratio i)) (budget : L.degree (V.intoUnion 0 t₀)/(ℓ : ℝ) < 1)
    (gap : ∀ c : G 0, seedModelToUnion V known c ≠ 0 → ¬ IsUnit (seedModelToUnion V known c) →
      1 ≤ L.degree (seedModelToUnion V known c))
    (size : U → ℝ) (compat : ∀ d : V.unionRing, size d = L.degree d) (bound : ℕ)
    (steps : InterleavedDivisorSteps G (⟨(t₀:U),show (t₀:U) ∈ Algebra.adjoin k (V.ring 0 : Set U) from Algebra.subset_adjoin t₀.property⟩ : G 0)
      (fun _ => True) (finalRatio V known) size bound) :
    let T := V.intoUnion 0 t₀
    let S := V.intoUnion 0 s₀
    BadResidualPair T S ∧ (∀ d, ¬IsMaximalCommonDivisor ({T,S} : Finset V.unionRing) d) ∧
      ¬ IsStronglyAtomicDomain V.unionRing ∧ ¬ IsWeakACCP V.unionRing := by
  obtain ⟨res,mcd,strong,weak,_⟩ := V.classified_pair_of_seed_cutoff known L t₀ s₀ ht₀ hs₀
    hgen hH hred positive budget gap size compat bound steps
  exact ⟨res,mcd,strong,weak⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

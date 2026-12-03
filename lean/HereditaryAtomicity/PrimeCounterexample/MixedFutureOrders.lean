import HereditaryAtomicity.PrimeCounterexample.MixedDivisorMarking
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointUnion
import Mathlib.RingTheory.Etale.Basic

/-! # Frozen mixed divisor multiplicities on the ordinary and balanced tail

Starting at any stage, the single seed multiple of a dividend gives an actual
finite protection round. The orders at that round bound every subsequent
ordinary and balanced sheet. Enlarging this cutoff also supplies both strict
numerical inequalities used for ordinary divisor descent.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedDivisorMarking

open AffinePerfection MixedZeroOrders MixedAffineFormula

variable {S : Type*} [CommRing S] [Nontrivial S]
variable (D : ℕ → Type*) [∀ i, CommRing (D i)] [∀ i, IsDomain (D i)]
    [∀ i, IsNoetherianRing (D i)] [∀ i, IsIntegrallyClosed (D i)]
    [∀ i, Algebra S (D i)] [∀ i, FaithfulSMul S (D i)]
    [∀ i, Algebra (D i) (D (i+1))] [∀ i, FaithfulSMul (D i) (D (i+1))]
    [∀ i, Module.Finite (D i) (D (i+1))] [∀ i, IsScalarTower S (D i) (D (i+1))]

/-- In a flat finite balanced cover, étaleness itself supplies every
protected-prime hypothesis of the affine order lemma. -/
theorem radical_of_etale {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] [Module.Finite A B] [Algebra.Etale A B] (P : Ideal A) [P.IsPrime] :
    (P.map (algebraMap A B)).IsRadical :=
  IdealEndpointUnion.map_prime_isRadical_of_unramified_generic_fibre P

/-- A fresh tail of a mixed run has a single finite cutoff after which the
images of f are marked and the exact set of affine orders is constant.
`start` is the absolute round at which this tail begins. -/
theorem future_orders (u : ℕ → S) (hu : Function.Surjective u) (start : ℕ)
    (ordinary : ℕ → Prop) (f : ∀ i, D i) (hf : f 0 ≠ 0) (hint : IsIntegral S (f 0))
    (hpull : ∀ i, f (i+1) = algebraMap (D i) (D (i+1)) (f i))
    (hord : ∀ i, ordinary (start+i) → ∀ P ∈ marked (D i) u (start+i),
      (P.val.asIdeal.map (algebraMap (D i) (D (i+1)))).IsRadical)
    (hbal : ∀ i, ¬ordinary (start+i) → Module.Flat (D i) (D (i+1)) ∧ Algebra.Etale (D i) (D (i+1))) :
    ∃ c R : ℕ, ∀ i ≥ c,
      (∀ P : Zeros (f i), P.val ∈ marked (D i) u (start+i) ∧ affineOrder (D i) P.val (f i) ≤ (R : ℤ)) ∧
      Set.range (fun P : Zeros (f i) => affineOrder (D i) P.val (f i)) =
        Set.range (fun P : Zeros (f c) => affineOrder (D c) P.val (f c)) := by
  obtain ⟨b, hb, hd⟩ := exists_seed_multiple (f 0) hf hint
  obtain ⟨c,hc⟩ := hu b
  have hd' (i : ℕ) : f i ∣ algebraMap S (D i) b := by
    induction i with
    | zero => exact hd
    | succ i ih =>
      simpa only [hpull i, IsScalarTower.algebraMap_apply S (D i) (D (i+1)) b] using
        map_dvd (algebraMap (D i) (D (i+1))) ih
  have hnonzero (i : ℕ) : f i ≠ 0 := by
    induction i with
    | zero => exact hf
    | succ i ih => exact hpull i ▸ (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr ih
  have hmark (i : ℕ) (hi : c ≤ i) (P : Zeros (f i)) : P.val ∈ marked (D i) u (start+i) :=
    (mem_marked u _ _).mpr ⟨c,by omega,hc ▸ hb, hc ▸ P.val.val.asIdeal.mem_of_dvd (hd' i) P.property⟩
  have horder (i : ℕ) (hi : c ≤ i) (P : Zeros (f (i+1))) :
      affineOrder (D (i+1)) P.val (f (i+1)) = affineOrder (D i) (contract (hpull i) P).val (f i) := by
    apply order_pullback_of_radical (hnonzero i)
    by_cases ho : ordinary (start+i)
    · exact hord i ho _ (hmark i hi _)
    · obtain ⟨hflat,hetale⟩ := hbal i ho
      exact radical_of_etale _
  obtain ⟨R, hR⟩ := exists_order_bound (hnonzero c)
  refine ⟨c,R,fun i hi => ?_⟩
  have he : Set.range (fun P : Zeros (f i) => affineOrder (D i) P.val (f i)) =
      Set.range (fun P : Zeros (f c) => affineOrder (D c) P.val (f c)) := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [← ih]
      ext x
      constructor
      · rintro ⟨P,rfl⟩
        exact ⟨_,(horder i hi P).symm⟩
      · rintro ⟨P,rfl⟩
        obtain ⟨Q,hQ⟩ := contract_surjective (hpull i) P
        exact ⟨Q,hQ ▸ horder i hi Q⟩
  refine ⟨fun P => ⟨hmark i hi P, ?_⟩, he⟩
  have hm : affineOrder (D i) P.val (f i) ∈ Set.range (fun Q : Zeros (f c) => affineOrder (D c) Q.val (f c)) :=
    he ▸ Set.mem_range_self P
  obtain ⟨Q,hQ⟩ := hm
  exact hQ ▸ hR Q.val Q.property

/-- A further, explicit absolute cutoff at which the same multiplicity R
also satisfies both inequalities for the ordinary exponents and endpoint. -/
theorem numerical_cutoff (start c R : ℕ) (top : ℝ) :
    ∃ C ≥ start+c, ∀ (i m M : ℕ) (e : ℝ), C ≤ i → i ≤ m → 2^(i+3)*m < M → 1 ≤ e →
      start+c ≤ i ∧ 2*m*R ≤ M ∧ 2*top < m*e := by
  let C := DivisorCutoff.ordinaryDivisorCutoff (start+c) R top
  refine ⟨C+1, ?_, fun i m M e hi hm hM he => ?_⟩
  · exact (Nat.le_max_left _ _).trans (Nat.le_succ C)
  · obtain ⟨h,hR,hsize⟩ := DivisorCutoff.ordinaryDivisorCutoff_spec (show C < i from hi) hm hM he
    exact ⟨h.le,hR,hsize⟩

end HereditaryAtomicity.PrimeCounterexample.MixedDivisorMarking

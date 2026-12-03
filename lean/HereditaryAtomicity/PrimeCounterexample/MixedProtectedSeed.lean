import HereditaryAtomicity.PrimeCounterexample.MixedDivisorMarking
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBalancedRadical
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Preserving the original endpoint throughout the mixed tower -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedDivisorMarking

open AffinePerfection

/-- Retain the original endpoint in every finite prefix while enumerating all seed equations. -/
def prependSeed {S : Type*} (z : S) (u : ℕ → S) : ℕ → S
  | 0 => z
  | n+1 => u n

theorem prependSeed_surjective {S : Type*} (z : S) {u : ℕ → S} (hu : Function.Surjective u) :
    Function.Surjective (prependSeed z u) := fun a => by
  obtain ⟨n,rfl⟩ := hu a
  exact ⟨n+1,rfl⟩

/-- Every component of the pullback of the initial endpoint is marked even at round zero. -/
theorem marked_of_seed {S A : Type*} [CommRing S] [Nontrivial S] [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Algebra S A] [FaithfulSMul S A] (z : S) (hz : z ≠ 0)
    (u : ℕ → S) (i : ℕ) (P : HeightOnePoint A) (hP : algebraMap S A z ∈ P.val.asIdeal) :
    P ∈ marked A (prependSeed z u) i := (mem_marked _ _ _).mpr ⟨0,Nat.zero_le _,hz,hP⟩

/-- On a projective successor, radicality along the finite list suffices for
the pullback of the original endpoint to remain reduced. -/
theorem seed_radical_successor {S A B : Type*} [CommRing S] [Nontrivial S] [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Algebra S A] [FaithfulSMul S A] [CommRing B] [Algebra A B] [Module.Projective A B]
    (z : S) (hz : z ≠ 0) (u : ℕ → S) (i : ℕ)
    (hred : IsRadical (algebraMap S A z))
    (hmark : ∀ P ∈ marked A (prependSeed z u) i, (P.val.asIdeal.map (algebraMap A B)).IsRadical) :
    IsRadical (algebraMap A B (algebraMap S A z)) := by
  let x := algebraMap S A z
  have hx : x ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective S A)).mpr hz
  have h := IdealEndpointUnion.map_isRadical_of_projective_minimalPrimes (B := B) (Ideal.span {x})
    (isRadical_iff_span_singleton.mp hred) (fun P hm => by
      let hp := hm.isPrime
      have hdim : P.height = 1 := le_antisymm
        (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hm)
        ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hx)).trans
          (Ideal.height_mono hm.le))
      let Q : HeightOnePoint A := ⟨⟨P,hp⟩,hdim⟩
      exact hmark Q (marked_of_seed z hz u i Q (hm.le (Ideal.subset_span (Set.mem_singleton x)))))
  apply isRadical_iff_span_singleton.mpr
  simpa only [Ideal.map_span,Set.image_singleton] using h

/-- Radicality over the geometric model descends to the actual arithmetic stage
whenever the change of constants is faithfully flat. -/
theorem radical_of_faithfullyFlat {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] {z : A} (h : IsRadical (algebraMap A B z)) : IsRadical z := by
  have hI : ((Ideal.span {z}).map (algebraMap A B)).IsRadical := by
    simpa only [Ideal.map_span,Set.image_singleton] using isRadical_iff_span_singleton.mp h
  exact isRadical_iff_span_singleton.mpr ((Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (Ideal.span {z})) ▸
    hI.comap (algebraMap A B))

end HereditaryAtomicity.PrimeCounterexample.MixedDivisorMarking

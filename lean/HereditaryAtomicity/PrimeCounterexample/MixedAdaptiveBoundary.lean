import HereditaryAtomicity.PrimeCounterexample.MixedBoundaryChoice
import HereditaryAtomicity.PrimeCounterexample.MixedRoundPreparation

/-! # Simultaneous exponent margins and the geometric ordinary open

The common old residue field, tag bounds, endpoint pole and previous slopes
come from the old stage. The degree on the second coordinate can depend on the
already chosen first exponent. The resulting open works for every cubic of
the new constants and is chosen before those constants.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrdinarySuccessor.Data

open scoped Polynomial WithZero
open Polynomial IsDedekindDomain MixedRoundPreparation

variable {A ι k K V : Type*} [CommRing A] [Fintype ι] [Field k] [Algebra k A]
  [Field K] [Algebra A K] [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]

theorem exists_protected_normal_open {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra.FinitePresentation k A]
    [IsDomain A] [IsFractionRing A K] [CharP K p]
    (D : Data A ι) (v : HeightOneSpectrum V) (hN : 0 < D.N)
    (hslot : Function.Injective D.slot) (hpos : ∀ j, 0 < D.slot j)
    (hpole : 0 < (v.valuation K (algebraMap A K D.e)).log)
    (hconst : ∀ x : k, v.valuation K (algebraMap A K (algebraMap k A x)) ≤ 1)
    {S : Type*} [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] [IsNoetherianRing S]
    [Algebra S A] [Module.Finite S A] [Module.Flat S A]
    (s : ℕ) [Algebra (MixedIncidence.Retained s k)[X] A]
    [FaithfulSMul (MixedIncidence.Retained s k)[X] A]
    [IsScalarTower k (MixedIncidence.Retained s k)[X] A]
    [Algebra.HasGoingDown (MixedIncidence.Retained s k)[X] A]
    (hold : ∀ q : PrimeSpectrum A, q.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k q.asIdeal)
    (θ : k) (hgen : Algebra.adjoin k (Set.range D.tag) = ⊤)
    (he : algebraMap (MixedIncidence.Retained s k)[X] A X = D.e)
    (hb : algebraMap (MixedIncidence.Retained s k)[X] A
      (C (MixedOrdinary.transverse θ (fun j : Fin (s+1) =>
        (MvPolynomial.X j : MixedIncidence.Retained s k)))) = D.b)
    (i genBound slotHeight pole common prior extra : ℕ) (hgenBound : 8*genBound ≤ D.N) :
    ∃ W : Weights p i genBound slotHeight pole common prior extra, W.N = D.N ∧
      let T := D.withExponents W.m W.n
      T.Admissible p ∧ T.Boundary (k := k) (K := K) v ∧
        ∃ H : MixedIncidence.Parameters k, H ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c H ≠ 0 →
          T.NormalStep (K := K) v c := by
  let Good (m n : ℕ) : Prop := let T := D.withExponents m n
    T.Admissible p ∧ T.Boundary (k := k) (K := K) v ∧
      ∃ H : MixedIncidence.Parameters k, H ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c H ≠ 0 →
        T.NormalStep (K := K) v c
  apply exists_weights_with p i genBound slotHeight pole common prior extra D.N hN hgenBound Good
  intro firstMin
  obtain ⟨m,hm,hn⟩ := D.exists_exponents_normal_step_open (S := S) Fact.out v hN hslot hpos hpole hconst
    s hold θ hgen he hb firstMin
  refine ⟨m,hm,fun secondMin loss => ?_⟩
  obtain ⟨n,hn,hl,adm,good⟩ := hn secondMin loss
  exact ⟨n,hn,hl,adm.tame,adm.prime,adm.ne_char.symm,adm,good⟩

end HereditaryAtomicity.PrimeCounterexample.MixedOrdinarySuccessor.Data

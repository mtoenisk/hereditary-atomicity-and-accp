import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverDescent
import Factorization.WeakACCP

/-! # Weak ACCP from finite common-divisor covers of chain tuples -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Factorization

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem hasAtomicFactorization_of_acc {x : R} (hx : x ≠ 0) (h : Acc DvdNotUnit x) :
    HasAtomicFactorization x := by
  induction h with
  | intro x _ ih =>
    by_cases hu : IsUnit x
    · exact hasAtomicFactorization_of_isUnit hu
    rcases irreducible_or_factor hu with hi | ⟨a,b,ha,hb,hab⟩
    · exact hasAtomicFactorization_of_irreducible hi
    obtain ⟨ha0,hb0⟩ := mul_ne_zero_iff.mp (hab ▸ hx)
    have hfa := ih a ⟨ha0,b,hb,hab⟩ ha0
    have hfb := ih b ⟨hb0,a,ha,hab.trans (mul_comm _ _)⟩ hb0
    exact hab ▸ hfa.mul hfb

/-- For finite nonempty sets whose every entry starts a strict chain, one
common divisor of bounded factorization length and one bounded residual
suffice. The singleton case proves atomicity as well as the two-factor claim. -/
theorem weakACCP_and_bounded_split_of_chain_tuples
    (hcover : ∀ s : Finset R, s.Nonempty → (∀ f ∈ s, HasStrictPrincipalIdealChainAt f) →
      ∃ B : R, HasBoundedFactorizations B ∧ (∀ f ∈ s, B ∣ f) ∧
        ∃ f ∈ s, ∃ c : R, f = B * c ∧ HasBoundedFactorizations c) :
    IsWeakACCP R ∧
      ∀ f : R, HasStrictPrincipalIdealChainAt f → ∃ B c : R, f = B * c ∧
        HasBoundedFactorizations B ∧ HasBoundedFactorizations c := by
  classical
  have hsplit (f : R) (hf : HasStrictPrincipalIdealChainAt f) :
      ∃ B c : R, f = B * c ∧ HasBoundedFactorizations B ∧ HasBoundedFactorizations c := by
    obtain ⟨B,hB,_,y,hy,c,hyc,hc⟩ := hcover {f} (by simp) (by simpa using hf)
    exact ⟨B,c,Finset.mem_singleton.mp hy ▸ hyc,hB,hc⟩
  refine ⟨⟨?_,?_⟩,hsplit⟩
  · intro f h0
    by_cases hf : Acc DvdNotUnit f
    · exact hasAtomicFactorization_of_acc h0 hf
    obtain ⟨B,c,he,hB,hc⟩ := hsplit f ((not_acc_dvdNotUnit_iff_hasStrictPrincipalIdealChainAt h0).mp hf)
    exact he ▸ hB.hasAtomicFactorization.mul hc.hasAtomicFactorization
  · intro s hs hne
    by_cases h : ∃ f ∈ s, Acc DvdNotUnit f
    · obtain ⟨f,hf,ha⟩ := h
      exact ⟨1, fun y _ => one_dvd y, f,hf,f,(one_mul f).symm,ha⟩
    have hchain (y : R) (hy : y ∈ s) : HasStrictPrincipalIdealChainAt y :=
      (not_acc_dvdNotUnit_iff_hasStrictPrincipalIdealChainAt (hne y hy)).mp (fun ha => h ⟨y,hy,ha⟩)
    obtain ⟨B,_,hB,y,hy,c,he,hc⟩ := hcover s hs hchain
    exact ⟨B,hB,y,hy,c,he,hc.acc_dvdNotUnit⟩

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
variable (S D : Subring K)

/-- The arithmetic and marked-fibre data of one scheduled common-divisor
cover, before descent to the chosen subring. Bounded lengths are the two
active-sheet tests for its chosen factor and its minimizing residual. -/
structure RawTupleCover (F : Finset S) where
  a : K
  h : S
  B : K
  C : K
  s : ℕ
  Q : ℕ
  L : ℕ
  n : ℕ
  a_ne : a ≠ 0
  product : B * C = a
  B_order : B ∈ D
  C_order : C ∈ D
  regular : ∀ f ∈ F, (f : K) / a ∈ D
  coprime : ¬ p ∣ L
  n_pos : 0 < n
  p_dvd_Q : p ∣ Q
  Q_dvd_n : Q ∣ n
  old_power : a ^ Q ∈ S
  root_power : ∃ d : ℕ, B ^ (p ^ d) ∈ S
  eliminant : B ^ L = (1 + (h : K) ^ (p ^ s) - h) * B ^ n - a ^ n
  marked : ∀ M : MaximalSpectrum S, (⟨a ^ Q, old_power⟩ : S) ∈ M.asIdeal →
    D ≤ (LocalSubring.ofPrime S M.asIdeal).toSubring
  factor_bound : ∀ hB : B ∈ S, HasBoundedFactorizations (⟨B,hB⟩ : S)
  residual_bound : ∃ f ∈ F, ∀ hc : (f : K) / B ∈ S, HasBoundedFactorizations (⟨(f : K) / B,hc⟩ : S)

/-- Covers are required only for tuples all of whose entries start strict
chains. Their descended factors give intrinsic weak ACCP and the two bounded
factors for every element starting a strict chain. -/
theorem weakACCP_and_bounded_split_of_raw_covers
    (hcover : ∀ F : Finset S, F.Nonempty → (∀ f ∈ F, HasStrictPrincipalIdealChainAt f) →
      Nonempty (RawTupleCover p S D F)) :
    IsWeakACCP S ∧ ∀ f : S, HasStrictPrincipalIdealChainAt f →
      ∃ B c : S, f = B * c ∧ HasBoundedFactorizations B ∧ HasBoundedFactorizations c := by
  apply weakACCP_and_bounded_split_of_chain_tuples
  intro F hF hchain
  obtain ⟨W⟩ := hcover F hF hchain
  let G : Set K := Subtype.val '' (F : Set S)
  have hGS : G ⊆ S := fun _ ⟨f,_,hf⟩ => hf ▸ f.property
  have hdiv (x : K) (hx : x ∈ G) : x / W.a ∈ D := by
    obtain ⟨f,hf,rfl⟩ := hx
    exact W.regular f hf
  obtain ⟨hB,hc⟩ := raw_factor_and_divisions_global S p D G hGS hdiv W.a_ne W.product
    W.B_order W.C_order W.coprime W.n_pos W.p_dvd_Q W.Q_dvd_n W.old_power W.h.property
    W.root_power W.eliminant W.marked
  have hB0 := left_ne_zero_of_mul (W.product.trans_ne W.a_ne)
  let b : S := ⟨W.B,hB⟩
  have hquot (f : S) (hf : f ∈ F) : (f : K) / W.B ∈ S := hc f ⟨f,hf,rfl⟩
  have he (f : S) (hf : f ∈ F) : f = b * (⟨(f : K) / W.B,hquot f hf⟩ : S) :=
    Subtype.ext (by change (f : K) = W.B * ((f : K) / W.B); field_simp)
  obtain ⟨f,hf,hbound⟩ := W.residual_bound
  exact ⟨b,W.factor_bound hB,fun y hy => ⟨_,he y hy⟩,f,hf,_,he f hf,hbound (hquot f hf)⟩

/-- Applying the cover criterion to the embedded image of each unital
subring gives hereditary weak ACCP of the order itself. -/
theorem hereditarilyWeakACCP_of_raw_covers
    (hcover : ∀ S : Subring K, S ≤ D → ∀ F : Finset S, F.Nonempty →
      (∀ f ∈ F, HasStrictPrincipalIdealChainAt f) → Nonempty (RawTupleCover p S D F)) :
    IsHereditarilyWeakACCP D := by
  intro T
  let S := T.map D.subtype
  have hSD : S ≤ D := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  exact (weakACCP_and_bounded_split_of_raw_covers p S D (hcover S hSD)).1.of_ringEquiv
    (T.equivMapOfInjective D.subtype Subtype.val_injective)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

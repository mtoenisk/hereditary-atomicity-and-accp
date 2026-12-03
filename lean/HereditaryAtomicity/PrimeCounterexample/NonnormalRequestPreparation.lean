import HereditaryAtomicity.PrimeCounterexample.NonnormalBlockCoordinate
import HereditaryAtomicity.PrimeCounterexample.NonnormalCoverParameter
import HereditaryAtomicity.PrimeCounterexample.NonnormalPureNormalization

/-! # One pure step prepares every common-divisor request of its round -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation IsDedekindDomain
open scoped Polynomial IntermediateField

/-- The chosen pure depth works simultaneously for every earlier
factor of every request on this finite list. -/
theorem RawRequest.extra_root_dvd_round (p : ℕ) [hp : Fact p.Prime] {i : ℕ} (a : RawRequest i) :
    p*a.rootPower p ∣ p^(i+1) := by
  have he : a.exponent i ≤ i := by
    rw [RawRequest.exponent,dite_eq_left (Nat.lt_succ_self _)]
    exact Nat.le_of_lt_succ (Fin.isLt _)
  have h := (Nat.le_mul_of_pos_left (padicValNat p (a.exponent i)) hp.out.pos).trans
    (mul_padicValNat_le (p := p) (n := a.exponent i))
  rw [RawRequest.rootPower,← pow_succ']
  exact pow_dvd_pow p (Nat.succ_le_succ (h.trans he))

/-- Every integral element of the preordinary field admits its required
root in the actual normalized pure successor, and the root remains there
after the subsequent enlargements of the field. -/
theorem RawRequest.root_in_later_normalization {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] [Algebra k[X] Ω] [IsScalarTower k k[X] Ω] (p : ℕ) [Fact p.Prime]
    [CharP Ω p] [PerfectRing Ω p] {i : ℕ} (a : RawRequest i) (F G : IntermediateField k Ω)
    (hc : ∀ c : k,c^(p^(i+1))=c) (hFG : F.comap (constantFixingFrobenius p (i+1) hc) ≤ G)
    (x : Ω) (hx : x ∈ normalizedInField F) :
    ∃ w : normalizedInField G, (w : Ω)^(p*a.rootPower p)=x := by
  obtain ⟨u,hu⟩ := (iterateFrobeniusEquiv Ω p (i+1)).surjective x
  change u^(p^(i+1))=x at hu
  have hmem : u ∈ F.comap (constantFixingFrobenius p (i+1) hc) := by
    change u^(p^(i+1)) ∈ F
    rw [hu]
    exact hx.1
  have hInt : IsIntegral k[X] u := (hu.symm ▸ hx.2).of_pow (pow_pos (Fact.out : p.Prime).pos _)
  obtain ⟨l,hl⟩ := a.extra_root_dvd_round p
  refine ⟨(⟨u,hFG hmem,hInt⟩ : normalizedInField G)^l,?_⟩
  change (u^l)^(p*a.rootPower p)=x
  rw [← pow_mul,Nat.mul_comm,← hl,hu]

/-- The same request determines the rooted endpoint, the separating block
root and the translated coefficient. One residue period works at every
zero of its endpoint before the conductor or prime degree is chosen. -/
theorem RawRequest.exists_prepared_parameters (p : ℕ) [hp : Fact p.Prime] {A K : Type*}
    [CommRing A] [IsDedekindDomain A] [Algebra (ZMod p) A] [Algebra.Smooth (ZMod p) A]
    [Algebra.FiniteType (ZMod p) A] [Field K] [Algebra A K] [IsFractionRing A K]
    [CharP A p] [CharP K p] {i : ℕ} (a : RawRequest i)
    (e z : A) (he : e≠0) (hez : e ∣ z) (y : ℕ → A)
    (eroot : ∃ x : A,x^(p*a.rootPower p)=e)
    (yroot : ∀ j < i, ∃ x : A,x^(p*a.rootPower p)=y j)
    (β : A →ₐ[ZMod p] AlgebraicClosure (ZMod p))
    (hv : β (a.block y)≠0) (hy : ¬ CriticalAt β (y i)) :
    ∃ T g H : A, ∃ s : ℕ, 0<s ∧ T^(a.rootPower p)=e^a.power ∧
      g^(a.rootPower p)=a.block y ∧ algebraMap A K g ∉ HereditaryAtomicity.CharP.pthPowers K p ∧ T≠0 ∧
      H=1+g^(p^s)-g ∧ (∀ Q : HeightOneSpectrum A,T ∈ Q.asIdeal → z ∈ Q.asIdeal ∧ H-1 ∈ Q.asIdeal) ∧
      H^(a.rootPower p)=1+(a.block y)^(p^s)-a.block y := by
  obtain ⟨x,hx⟩ := eroot
  let T := (x^p)^a.power
  have hTe : T^(a.rootPower p)=e^a.power := by
    calc
      T^(a.rootPower p) = ((x^p)^(a.rootPower p))^a.power := pow_right_comm _ _ _
      _ = e^a.power := congrArg (·^a.power) ((pow_mul x p (a.rootPower p)).symm.trans hx)
  have hT : T≠0 := by
    intro hz
    exact (pow_ne_zero a.power he) (hTe.symm.trans (by rw [hz,zero_pow (show a.rootPower p≠0 from (pow_pos hp.out.pos _).ne')]))
  obtain ⟨g,hg,hsep⟩ := a.exists_separating_terminal_root (K := K) p y β yroot hv hy
  obtain ⟨s,hs,hres,_,hpow⟩ := exists_separating_parameter_at_zeros p T g hT hsep
  refine ⟨T,g,1+g^(p^s)-g,s,hs,hTe,hg,hsep,hT,rfl,fun Q hQ => ?_,?_⟩
  · have heQ : e ∈ Q.asIdeal := Q.isPrime.mem_of_pow_mem a.power (hTe ▸
      Q.asIdeal.pow_mem_of_mem hQ _ (show 0<a.rootPower p from pow_pos hp.out.pos _))
    exact ⟨Q.asIdeal.mem_of_dvd hez heQ,hres Q hQ⟩
  · rw [← hg]
    change (1+g^(p^s)-g)^(p^padicValNat p (a.exponent i))=_
    exact hpow (padicValNat p (a.exponent i))

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

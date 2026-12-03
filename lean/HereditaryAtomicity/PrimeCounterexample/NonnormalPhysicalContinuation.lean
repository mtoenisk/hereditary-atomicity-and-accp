import HereditaryAtomicity.PrimeCounterexample.NonnormalActivePaths
import HereditaryAtomicity.PrimeCounterexample.NonnormalRawCoverAssembly

/-! # Ramification along a finite active path in the affine normalizations -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain Polynomial
open scoped WithZero Polynomial

/-- A geometric point of a normalized curve with its nonzero centre. -/
structure SheetPoint (A κ : Type*) [CommRing A] [Field κ] where
  hom : A →+* κ
  nonzero : RingHom.ker hom ≠ ⊥

def SheetPoint.place {A κ : Type*} [CommRing A] [IsDedekindDomain A] [Field κ]
    (P : SheetPoint A κ) : HeightOneSpectrum A := ⟨_,RingHom.ker_isPrime P.hom,P.nonzero⟩

/-- The same ramification index scales every old value on a prolongation.
Injectivity protects the nonzero centre, also through purely inseparable stages. -/
theorem SheetPoint.extend_orders {A B κ : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Field κ] (P : SheetPoint A κ)
    (j : A →+* B) (inj : Function.Injective j) (g : B →+* κ) (ext : g.comp j = P.hom) :
    ∃ Q : SheetPoint B κ, Q.hom=g ∧ ∃ r>0, ∀ a,
      Q.place.intValuation (j a) = P.place.intValuation a ^ (r : ℕ) := by
  let := j.toAlgebra
  let : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  obtain ⟨a,ha,h₀⟩ := (RingHom.ker P.hom).ne_bot_iff.mp P.nonzero
  have hq : RingHom.ker g ≠ ⊥ := (RingHom.ker g).ne_bot_iff.mpr
    ⟨j a,(DFunLike.congr_fun ext a).trans ha,(map_ne_zero_iff j inj).mpr h₀⟩
  let Q : SheetPoint B κ := ⟨g,hq⟩
  let : Q.place.asIdeal.LiesOver P.place.asIdeal := ⟨by
    ext b
    exact (DFunLike.congr_fun ext b).symm.congr_left⟩
  let r := P.place.asIdeal.ramificationIdx' Q.place.asIdeal
  exact ⟨Q,rfl,r,Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
    Q.place.asIdeal P.place.ne_bot),fun b => (P.place.intValuation_liesOver Q.place b).symm⟩

namespace ActiveContinuation

variable {Ω κ : Type*} [Field Ω] [Field κ] (A : ℕ →o Subring Ω)
    [∀ i, IsDedekindDomain (A i)] (e : ∀ i, A i) (y : ∀ i, A (i+1))
local notation "up" => fun i => Subring.inclusion (A.monotone (Nat.le_succ i))

/-- Exactly the two geometric specializations supplied by an ordinary
spacer, possibly followed by any integral sequence of inserted covers. -/
def Branches : Prop :=
  ∀ i (φ : A i →+* κ), φ (e i)=0 → ∃ α β : A (i+1) →+* κ,
    α.comp (up i)=φ ∧ β.comp (up i)=φ ∧
    α (e (i+1))=0 ∧ α (y i)≠0 ∧ β (y i)=0 ∧ β (e (i+1))≠0

private theorem unit_value {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : SheetPoint R κ) {a : R} (ha : P.hom a≠0) : P.place.intValuation a=1 :=
  (P.place.intValuation_eq_one_iff_mem_primeCompl a).mpr ha

/-- Prolong along the vanishing-endpoint sheet for as many ordinary
steps as needed. Every original value is scaled by a common positive
integer, and the surviving endpoint retains the original endpoint order. -/
theorem active_prefix (prod : ∀ i, e (i+1)*y i=up i (e i))
    (lift : Branches (κ := κ) A e y) (t : ℕ) (P : SheetPoint (A t) κ) (hz : P.hom (e t)=0)
    (i : ℕ) (hi : t ≤ i) : ∃ Q : SheetPoint (A i) κ, Q.hom (e i)=0 ∧ ∃ r>0,
      Q.place.intValuation (e i)=P.place.intValuation (e t)^(r:ℕ) ∧
      ∀ a : A t, Q.place.intValuation (Subring.inclusion (A.monotone hi) a)=P.place.intValuation a^r := by
  induction i,hi using Nat.le_induction with
  | base => exact ⟨P,hz,1,by decide,by simp,fun a => (pow_one (P.place.intValuation a)).symm⟩
  | succ i hi ih =>
    obtain ⟨Q,hQ,r,hr,he,old⟩ := ih
    obtain ⟨α,_,hα,_,hzero,hunit,_,_⟩ := lift i Q.hom hQ
    obtain ⟨Q',hQ',s,hs,H⟩ := Q.extend_orders (up i) (Subring.inclusion_injective _) α hα
    have hy := unit_value Q' (hQ' ▸ hunit)
    have hxy := congrArg Q'.place.intValuation (prod i)
    rw [map_mul,hy,mul_one,H,he,← pow_mul] at hxy
    refine ⟨Q',hQ' ▸ hzero,r*s,Nat.mul_pos hr hs,hxy,fun a => ?_⟩
    exact (H (Subring.inclusion (A.monotone hi) a)).trans (by rw [old,pow_mul])

/-- After the terminal switch, the newly vanishing ratio measures the
original endpoint. All other old functions are compared on that same
finite normalization with precisely the same ramification. -/
theorem switched_orders (prod : ∀ i, e (i+1)*y i=up i (e i))
    (lift : Branches (κ := κ) A e y) (t : ℕ) (P : SheetPoint (A t) κ) (hz : P.hom (e t)=0)
    (i : ℕ) (hi : t ≤ i) : ∃ Q : SheetPoint (A (i+1)) κ, ∃ r>0,
      Q.place.intValuation (y i)=P.place.intValuation (e t)^(r:ℕ) ∧
      ∀ a : A t, Q.place.intValuation (Subring.inclusion (A.monotone (hi.trans (Nat.le_succ i))) a)=
        P.place.intValuation a^r := by
  obtain ⟨Q,hQ,r,hr,he,old⟩ := active_prefix A e y prod lift t P hz i hi
  obtain ⟨_,β,_,hβ,_,_,_,hunit⟩ := lift i Q.hom hQ
  obtain ⟨Q',hQ',s,hs,H⟩ := Q.extend_orders (up i) (Subring.inclusion_injective _) β hβ
  have hu := unit_value Q' (hQ' ▸ hunit)
  have hxy := congrArg Q'.place.intValuation (prod i)
  rw [map_mul,hu,one_mul,H,he,← pow_mul] at hxy
  refine ⟨Q',r*s,Nat.mul_pos hr hs,hxy,fun a => ?_⟩
  exact (H (Subring.inclusion (A.monotone hi) a)).trans (by rw [old,pow_mul])

end ActiveContinuation
end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

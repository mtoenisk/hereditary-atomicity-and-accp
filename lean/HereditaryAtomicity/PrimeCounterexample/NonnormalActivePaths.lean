import HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation
import HereditaryAtomicity.PrimeCounterexample.OrdinaryBasisSize
import HereditaryAtomicity.CharTwoCounterexample.EndpointFibres

/-! # Finite active paths and the switched ordinary sheet

Every finite ordinary prefix admits both genuine closed-point lifts. The
terminal switch preserves all old orders up to a common ramification
index. Integral intermediate covers may be absorbed into the inclusion
from each signed presentation to the next normalized stage.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation IsDedekindDomain
open scoped Polynomial WithZero

/-- Both ordinary sheets over a zero of the old endpoint extend to any
integral overring of the actual ordinary presentation. The corrected pure
slot is allowed in the lower polynomial. -/
theorem ordinary_two_sheets_through_overring {A B Ω : Type*} [CommRing A] [CommRing B]
    [Field Ω] [IsAlgClosed Ω] (e : A) (F : A[X]) {m n : ℕ} (hm : 0<m) (hF : F.natDegree<n)
    (h₀ : F.coeff 0=1) (i : Ring e 0 F m n →+* B) (hi : Function.Injective i) (hint : i.IsIntegral)
    (φ : A →+* Ω) (he : φ e=0) :
    ∃ α β : B →+* Ω, α.comp (i.comp (algebraMap A _))=φ ∧ β.comp (i.comp (algebraMap A _))=φ ∧
      α (i (endpoint e 0 F m n))=0 ∧ α (i (ratio e 0 F m n))≠0 ∧
      β (i (ratio e 0 F m n))=0 ∧ β (i (endpoint e 0 F m n))≠0 := by
  let := φ.toAlgebra
  have hn := (Nat.zero_le _).trans_lt hF
  obtain ⟨ψ,hψ⟩ := exists_ratio_zero_lift (k := Ω) e 0 F hm hn he
  have hx : ψ (endpoint e 0 F m n)≠0 := by
    intro hz
    have h := congrArg ψ (coordinate_equation e 0 F m n)
    simp only [map_add,map_pow,hz,hψ,zero_pow hm.ne',zero_pow hn.ne',zero_add,
      ← aeval_algHom_apply,← coeff_zero_eq_aeval_zero',h₀] at h
    simp at h
  have hdiff : F.map φ≠C (φ 0) := by
    intro h
    have hc := congrArg (fun f : Polynomial Ω => f.coeff 0) h
    simp [h₀] at hc
  obtain ⟨ρ,hρx,hρy⟩ := exists_endpoint_zero_lift (k := Ω) e 0 F hm hF he hdiff
  obtain ⟨α,hα⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral i hi hint ρ.toRingHom
  obtain ⟨β,hβ⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral i hi hint ψ.toRingHom
  exact ⟨α,β,(congrArg (fun f : Ring e 0 F m n →+* Ω => f.comp (algebraMap A _)) hα).trans ρ.comp_algebraMap,
    (congrArg (fun f : Ring e 0 F m n →+* Ω => f.comp (algebraMap A _)) hβ).trans ψ.comp_algebraMap,
    (DFunLike.congr_fun hα _).trans hρx,(DFunLike.congr_fun hα _).trans_ne hρy,
    (DFunLike.congr_fun hβ _).trans hψ,(DFunLike.congr_fun hβ _).trans_ne hx⟩

/-- The actual composite of the intervening affine ring maps. -/
def finiteStageInclusion {A : ℕ → Type*} [∀ i, CommRing (A i)]
    (f : ∀ i,A i →+* A (i+1)) (i : ℕ) : ∀ j, A i →+* A (i+j)
  | 0 => RingHom.id _
  | j+1 => (f (i+j)).comp (finiteStageInclusion f i j)

/-- Starting at any vanishing endpoint, continue along the zero-endpoint
sheet for a prescribed number of steps, then switch to the zero-ratio
sheet. The conclusion fixes the original geometric point exactly. -/
theorem exists_late_switched_sheet {A : ℕ → Type*} [∀ i, CommRing (A i)]
    {Ω : Type*} [Field Ω] (f : ∀ i,A i →+* A (i+1)) (e : ∀ i,A i) (y : ∀ i,A (i+1))
    (hlift : ∀ i (φ : A i →+* Ω), φ (e i)=0 →
      ∃ α β : A (i+1) →+* Ω, α.comp (f i)=φ ∧ β.comp (f i)=φ ∧
        α (e (i+1))=0 ∧ α (y i)≠0 ∧ β (y i)=0 ∧ β (e (i+1))≠0)
    (i : ℕ) (φ : A i →+* Ω) (hφ : φ (e i)=0) (j : ℕ) :
    ∃ α : A (i+j) →+* Ω, ∃ β : A (i+j+1) →+* Ω,
      α.comp (finiteStageInclusion f i j)=φ ∧ α (e (i+j))=0 ∧ β.comp (f (i+j))=α ∧
      β (y (i+j))=0 ∧ β (e (i+j+1))≠0 := by
  induction j with
  | zero =>
    obtain ⟨_,β,_,hb,_,_,hy,he⟩ := hlift i φ hφ
    exact ⟨φ,β,rfl,hφ,hb,hy,he⟩
  | succ j ih =>
    obtain ⟨α,_,hα,ha,_,_,_⟩ := ih
    obtain ⟨γ,_,hγ,_,he,_,_,_⟩ := hlift _ α ha
    obtain ⟨_,β,_,hb,_,_,hy,hb'⟩ := hlift _ γ he
    exact ⟨γ,β,(congrArg (fun a : A (i+j) →+* Ω => a.comp (finiteStageInclusion f i j)) hγ).trans hα,
      he,hb,hy,hb'⟩

/-- On the switched sheet, its zero ratio has the same order as the seed
whenever the old endpoint has the seed's order. Both old orders are
multiplied by the exact same ramification index, including inseparable
ramification. -/
theorem switched_sheet_values {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B]
    (P : HeightOneSpectrum A) (Q : HeightOneSpectrum B) [Q.asIdeal.LiesOver P.asIdeal]
    (e z a : A) (x y : B) (hxy : x*y=algebraMap A B e) (hx : x ∉ Q.asIdeal)
    (he : P.intValuation e=P.intValuation z) :
    ∃ r : ℕ, 0<r ∧ Q.intValuation y=P.intValuation z^r ∧
      Q.intValuation (algebraMap A B a)=P.intValuation a^r := by
  let r := P.asIdeal.ramificationIdx' Q.asIdeal
  have hr : 0<r := Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver Q.asIdeal P.ne_bot)
  have hx' : Q.intValuation x=1 := (Q.intValuation_eq_one_iff_mem_primeCompl x).mpr hx
  refine ⟨r,hr,?_,(P.intValuation_liesOver Q a).symm⟩
  rw [← he,P.intValuation_liesOver Q e,← hxy,map_mul,hx',one_mul]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

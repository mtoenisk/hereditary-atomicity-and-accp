import HereditaryAtomicity.PrimeCounterexample.MixedEndpointFactorization
import HereditaryAtomicity.PrimeCounterexample.BalancedCover
import HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation

/-! # Geometric endpoint lifts and survival on the embedded mixed models -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedEndpoints

open CharTwoCounterexample Polynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {D : Type*} [CommRing D]
  {A : ℕ → Subring D} {e : (i : ℕ) → A i} {y : (i : ℕ) → A (i+1)}

private theorem endpoint_zero_lift {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω]
    [IsAlgClosed Ω] (a w : R) (F : R[X]) {m n : ℕ} (hm : 0 < m) (hF : F.natDegree < n)
    (he : algebraMap R Ω a = 0) :
    ∃ φ : OrdinaryPresentation.Ring a w F m n →ₐ[R] Ω,
      φ (OrdinaryPresentation.endpoint a w F m n) = 0 := by
  by_cases h : F.map (algebraMap R Ω) = C (algebraMap R Ω w)
  · have hv : F.aeval (0 : Ω) = algebraMap R Ω w := by
      rw [← eval_map_algebraMap,h,eval_C]
    have hn : 0 < n := (Nat.zero_le _).trans_lt hF
    have hrel : (0 : Ω)^m + (0 : Ω)^n + F.aeval (0 : Ω) = algebraMap R Ω w := by
      simpa only [zero_pow hm.ne', zero_pow hn.ne', zero_add] using hv
    exact ⟨OrdinaryPresentation.lift a w F m n 0 0 (by simp [he]) hrel, by simp⟩
  · obtain ⟨φ,hφ,_⟩ := OrdinaryPresentation.exists_endpoint_zero_lift a w F hm hF he h
    exact ⟨φ,hφ⟩

/-- A preceding integral preparation can enlarge constants or perform a
balanced split. The following ordinary presentation lifts each old endpoint
point to both coordinate zero fibres on the embedded successor. -/
theorem ordinary_lifts_of_model (P Q R : Subring D) (hPQ : P ≤ Q) (hQR : Q ≤ R)
    (hfin : (Subring.inclusion hPQ).IsIntegral) (a : P) (w : Q) (F : Q[X]) {m n : ℕ}
    (hm : 0 < m) (hF : F.natDegree < n)
    (ι : OrdinaryPresentation.Ring (Subring.inclusion hPQ a) w F m n ≃+* R)
    (fixes : ∀ z : Q, ι (algebraMap Q _ z) = Subring.inclusion hQR z)
    (φ : P →+* AlgebraicClosure (ZMod p)) (hφ : φ a = 0) :
    (∃ ψ : R →+* AlgebraicClosure (ZMod p), ψ.comp (Subring.inclusion (hPQ.trans hQR)) = φ ∧
      ψ (ι (OrdinaryPresentation.endpoint (Subring.inclusion hPQ a) w F m n)) = 0) ∧
    (∃ ψ : R →+* AlgebraicClosure (ZMod p), ψ.comp (Subring.inclusion (hPQ.trans hQR)) = φ ∧
      ψ (ι (OrdinaryPresentation.ratio (Subring.inclusion hPQ a) w F m n)) = 0) := by
  obtain ⟨χ,hχ⟩ := exists_extend_geometric_point_of_isIntegral (Subring.inclusion hPQ)
    (Subring.inclusion_injective _) hfin φ
  let := χ.toAlgebra
  have hχa : algebraMap Q (AlgebraicClosure (ZMod p)) (Subring.inclusion hPQ a) = 0 :=
    (RingHom.congr_fun hχ a).trans hφ
  have transport (b : OrdinaryPresentation.Ring (Subring.inclusion hPQ a) w F m n)
      (η : OrdinaryPresentation.Ring (Subring.inclusion hPQ a) w F m n →ₐ[Q] AlgebraicClosure (ZMod p))
      (hη : η b = 0) :
      ∃ ψ : R →+* AlgebraicClosure (ZMod p), ψ.comp (Subring.inclusion (hPQ.trans hQR)) = φ ∧
        ψ (ι b) = 0 := by
    refine ⟨η.toRingHom.comp ι.symm.toRingHom, RingHom.ext fun z => ?_,by simpa using hη⟩
    change η (ι.symm (Subring.inclusion hQR (Subring.inclusion hPQ z))) = φ z
    rw [← fixes,ι.symm_apply_apply,η.commutes]
    exact RingHom.congr_fun hχ z
  obtain ⟨α,hα⟩ := endpoint_zero_lift (Subring.inclusion hPQ a) w F hm hF hχa
  obtain ⟨β,hβ⟩ := OrdinaryPresentation.exists_ratio_zero_lift (Subring.inclusion hPQ a) w F hm
    ((Nat.zero_le _).trans_lt hF) hχa
  exact ⟨transport _ α hα,transport _ β hβ⟩

/-- Balanced children survive at the next ordinary endpoint: specialize
the actual two coordinates to (1,0) and (0,1), then lift both points. -/
theorem split_of_balanced_model (j : ℕ) (P : Subring D) (hP : A j ≤ P) (hT : P ≤ A (j+1))
    (z : A j) (hz : e j ∣ z) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hp : ¬ p ∣ m) (hsum : p ∣ m+n)
    (ι : FactorCover.Ring z m n ≃+* P)
    (fixes : ∀ a : A j, ι (algebraMap (A j) _ a) = Subring.inclusion hP a)
    (φ : A j →+* AlgebraicClosure (ZMod p)) (hφ : φ (e j) = 0)
    (lift : ∀ χ : P →+* AlgebraicClosure (ZMod p), χ (Subring.inclusion hP (e j)) = 0 →
      ∃ ψ : A (j+1) →+* AlgebraicClosure (ZMod p), ψ.comp (Subring.inclusion hT) = χ ∧ ψ (e (j+1)) = 0) :
    ∃ (b c : D) (m n : ℕ), b*c = z ∧ ¬ p ∣ m ∧ p ∣ m+n ∧ b^m+c^n=1 ∧
      Survives A e p b ∧ Survives A e p c := by
  have hφz : φ z = 0 := by obtain ⟨d,hd⟩ := hz; rw [hd,map_mul,hφ,zero_mul]
  obtain ⟨left,right,hl,hr,hlb,_,_,hrc⟩ := BalancedCover.zero_fibre_lifts φ hφz hm hn
  let f := P.subtype.comp ι.toRingHom
  have survives (x : FactorCover.Ring z m n) (χ : FactorCover.Ring z m n →+* AlgebraicClosure (ZMod p))
      (hχ : χ.comp (algebraMap (A j) _) = φ) (hx : χ x = 1) : Survives A e p (f x) := by
    let χ' := χ.comp ι.symm.toRingHom
    have he : χ' (Subring.inclusion hP (e j)) = 0 := by
      change χ (ι.symm _) = 0
      rw [← fixes,ι.symm_apply_apply]
      exact (RingHom.congr_fun hχ _).trans hφ
    obtain ⟨ψ,hψ,hψe⟩ := lift χ' he
    refine ⟨j+1, Subring.inclusion hT (ι x), ψ,rfl,hψe,?_⟩
    have h := RingHom.congr_fun hψ (ι x)
    exact h.trans_ne (by simpa [χ'] using hx.trans_ne one_ne_zero)
  refine ⟨f (FactorCover.B z m n),f (FactorCover.C z m n),m,n,?_,hp,hsum,?_,
    survives _ left hl hlb,survives _ right hr hrc⟩
  · rw [← map_mul,FactorCover.mul_coordinates]
    exact congrArg Subtype.val (fixes z)
  · rw [← map_pow,← map_pow,← map_add,FactorCover.add_powers,map_one]

end HereditaryAtomicity.PrimeCounterexample.MixedEndpoints

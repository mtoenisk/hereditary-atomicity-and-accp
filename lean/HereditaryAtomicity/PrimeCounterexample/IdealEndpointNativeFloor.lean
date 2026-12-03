import HereditaryAtomicity.PrimeCounterexample.IdealEndpointOrdinaryPoleStep
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointIntrinsicFloor

/-! # The intrinsic signed pole gives the scaled marked ideal minimum -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open IdealEndpointGap Polynomial
open scoped Polynomial WithZero
attribute [local instance] FractionRing.liftAlgebra

variable {A B U : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Field U] [Algebra A B] [Algebra A U] [FaithfulSMul A B]

/-- On the actual finite model the loss is measured in the original scaled
affine size. No valuation needs to be separately specified on its fraction field. -/
theorem SignedNewtonPole.ideal_floor (j : B →ₐ[A] U) (hj : Function.Injective j)
    (J : Ideal A) (y : B) (generated : j.range = extension J (j y)) (J' : Ideal B)
    (recurrence : J.map (algebraMap A B) = Ideal.span {y}*J')
    (H W : A) (F : A[X]) {m n q ℓ : ℕ} (hm : 0 < m) (hl : 0 < ℓ)
    (hmq : m=ℓ*q) (hF : F.natDegree < n) (hy : y ≠ 0) (hH : H ≠ 0)
    (power : J^ℓ = Ideal.span {H}) (root : aeval y (eliminant H W F m n q)=0)
    (L : NonnegativeAdditiveLength A) (sizeB : B → ℝ) (τ μ : ℝ) (hτ : 0 < τ) (hμ : 0 ≤ μ)
    (compat : ∀ a : A, a≠0 → sizeB (algebraMap A B a)=L.degree a)
    (signed : SignedNewtonPole (algebraMap A B) H y m n q L.degree sizeB)
    (old : ∀ a ∈ J, a≠0 → μ ≤ τ*L.degree a) :
    ∀ z ∈ J', z≠0 → (1-((m:ℝ)/(m+n:ℕ)))*μ ≤ τ*sizeB z := by
  let E := FractionRing B
  let scaled : NonnegativeAdditiveLength A :=
    ⟨fun a => τ*L.degree a,fun a ha => mul_nonneg hτ.le (L.nonneg a ha),
      fun a b ha hb => by rw [L.map_mul _ _ ha hb,mul_add]⟩
  obtain ⟨v,γ,hγ,faith,classes,primitive,sizes,rat⟩ := signed
  obtain ⟨w,c,hc,res,unit,sw,ry⟩ := fraction_pole_data (E := E) L.degree sizeB H y hm hl hmq v γ τ
    hγ hτ faith classes primitive sizes hy rat
  have inj : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A B E]
    exact (IsFractionRing.injective B E).comp (FaithfulSMul.algebraMap_injective A B)
  have hM : (0 : ℝ) < (m+n:ℕ) := by exact_mod_cast Nat.add_pos_left hm n
  apply selected_component_ideal_floor j hj J y generated J' recurrence H W F hm hl hmq hF hy hH
    power root w inj res unit scaled (fun b => τ*sizeB b) c ((m:ℝ)/(m+n:ℕ)) μ hc.le
    (by positivity) ((div_le_one hM).mpr (by exact_mod_cast Nat.le_add_right m n)) hμ _ sw old ry
  intro a ha
  change τ*L.degree a = _
  rw [←compat a ha,IsScalarTower.algebraMap_apply A B E]
  exact sw _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr ha)

/-- The numerical conditions needed to exclude negative signed terms and
long positive terms hold uniformly from the propagated floor and the true
ratio degree. -/
theorem signed_cutoff_thresholds {m n ℓ q : ℕ} (hℓ : 16 ≤ ℓ) (hm : 8 ≤ m) (hn : m ≤ n)
    (hmq : m=ℓ*q) {τ sH sy : ℝ} (ht : 7/16 < τ*sH/ℓ)
    (ratio : ((m+n:ℕ):ℝ)*sy=(q:ℝ)*sH) :
    1 ≤ (1-(m:ℝ)/(m+n:ℕ))*((ℓ:ℝ)*(τ*sH/ℓ)) ∧ 1 ≤ n*(τ*sy) := by
  have hMr : (0:ℝ)<(m+n:ℕ) := by exact_mod_cast (show 0<m+n by omega)
  have hl : (0:ℝ)<ℓ := by exact_mod_cast (show 0<ℓ by omega)
  have hlr : (16:ℝ)≤ℓ := by exact_mod_cast hℓ
  have hmr : (8:ℝ)≤m := by exact_mod_cast hm
  have hmn : (m:ℝ)≤n := by exact_mod_cast hn
  have hM : ((m+n:ℕ):ℝ) = (m:ℝ)+n := Nat.cast_add _ _
  have hfrac : (m:ℝ)/(m+n:ℕ) ≤ 1/2 := (div_le_iff₀ hMr).mpr (by rw [hM]; linarith)
  have hnum := mul_le_mul_of_nonneg_right hlr (show 0 ≤ τ*sH/ℓ by linarith)
  refine ⟨?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-(m:ℝ)/(m+n:ℕ) by linarith)
      (show 0 ≤ (ℓ:ℝ)*(τ*sH/ℓ) by linarith)
    linarith
  · have he : (τ*sy)*((m+n:ℕ):ℝ)=(m:ℝ)*(τ*sH/ℓ) := by
      calc
        _ = τ*(((m+n:ℕ):ℝ)*sy) := by ring
        _ = τ*((q:ℝ)*sH) := by rw [ratio]
        _ = _ := by rw [hmq,Nat.cast_mul]; field_simp [hl.ne']
    have pos : 0 ≤ τ*sy := by
      apply nonneg_of_mul_nonneg_left (b := ((m+n:ℕ):ℝ)) _ hMr
      rw [he]
      positivity
    have twice : ((m+n:ℕ):ℝ)*(τ*sy) ≤ 2*((n:ℝ)*(τ*sy)) := by
      have h := mul_le_mul_of_nonneg_right hmn pos
      rw [hM,add_mul]
      linarith
    have h := mul_le_mul_of_nonneg_right hmr (show 0 ≤ τ*sH/ℓ by linarith)
    linarith

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

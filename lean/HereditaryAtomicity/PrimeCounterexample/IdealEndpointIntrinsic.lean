import HereditaryAtomicity.PrimeCounterexample.MixedOrdinaryDivisorBoundary
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

/-! # The intrinsic norm size of a marked ratio

An arithmetic ordinary step already contains the element H^q/y. Using it
as an auxiliary endpoint of exponent one permits the intrinsic normalized
boundary calculation in the original ring. The marked ideal and its
generator never need an ℓth root in the ring or in its fraction field.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open AffinePerfection Polynomial IsDedekindDomain OrdinaryInfinity OrdinaryBasisSize
open MixedPrincipalSize MixedInfinityNorm MixedDivisorDegree
open CharTwoCounterexample.SmallDivisorDescent
open scoped Polynomial nonZeroDivisors WithZero
attribute [local instance] FractionRing.liftAlgebra

/-- Moving the lowest nonconstant exponent of the eliminant to exponent one
preserves its Newton side, including all zero coefficients. -/
theorem shifted_coefficient_side {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)
    {H W : K} {F : K[X]} {m n q : ℕ} (hm : 0<m)
    (hs : ∀ j ∈ (F-C W).support, v ((F-C W).coeff j)^(m+n) ≤ v (H^q)^(n-j)) :
    CoefficientSide v (H^q) 0 (X^(m-1)*(F-C W)) 1 (m-1+n) := by
  intro j hj
  simp only [map_zero,sub_zero,pow_one] at hj ⊢
  have hc : (X^(m-1)*(F-C W)).coeff j ≠ 0 := mem_support_iff.mp hj
  rw [coeff_X_pow_mul'] at hc ⊢
  split_ifs at hc ⊢ with h
  · have he : 1+(m-1+n)=m+n := by omega
    have he' : m-1+n-j = n-(j-(m-1)) := by omega
    rw [he,he']
    exact hs _ (mem_support_iff.mpr hc)
  · exact (hc rfl).elim

variable {ι k A B : Type} [Field k] [Finite ι] [Nonempty ι]
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] [Algebra (Seed ι k) B]
    [IsScalarTower (Seed ι k) A B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

local notation "K₀" => FractionRing (Seed ι k)
local notation "K₁" => FractionRing A
local notation "V₀" => BoundaryBase ι k (K := K₀)
local notation "P₀" => IsDiscreteValuationRing.maximalIdeal V₀
attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeNewFinite MixedBalanced.mixedSizeVOld
  MixedBalanced.mixedSizeOldFraction MixedBalanced.mixedSizeOldIntFinite
  MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion

omit [Finite ι] in
set_option maxHeartbeats 650000 in
/-- The actual intrinsic boundary, signed residue classes and exact ratio
size in the ordinary successor follow just from the marked equation. -/
theorem intrinsic_marked_boundary (Q : BoundaryFibre (ι := ι) (k := k) A)
    (hQ : ∀ q : BoundaryFibre (ι := ι) (k := k) A, q=Q)
    (y : B) (H W : A) (F : A[X]) {m n q : ℕ} (hm : 0<m) (hF : F.natDegree<n)
    (hprime : (m+n).Prime) (hpos : 0 < boundaryPole A Q (H^q))
    (hbound : (boundaryPole A Q (H^q)).natAbs < m+n)
    (hside : let v := (above P₀ Q).valuation K₁
      let G := (F-C W).map (algebraMap A K₁)
      ∀ j ∈ G.support, v (G.coeff j)^(m+n) ≤ v ((algebraMap A K₁ H)^q)^(n-j))
    (heq : aeval y (eliminant H W F m n q)=0)
    (hdegree : Module.finrank (FractionRing A) (FractionRing B)=m+n) :
    (∃ T : BoundaryFibre (ι := ι) (k := k) B, ∀ t, t=T) ∧
    ∃ (v : Valuation B ℤᵐ⁰) (γ : ℝ), 0<γ ∧
      (∀ b : B, b ≠ 0 → v b ≠ 0) ∧
      (∀ a : A, a ≠ 0 → ((v (algebraMap A B a)).log : ZMod (m+n))=0) ∧
      IsUnit ((v y).log : ZMod (m+n)) ∧
      (∀ z : B, z≠0 → size (ι := ι) (k := k) B z = γ*(v z).log) ∧
      ((m+n : ℕ) : ℝ)*size (ι := ι) (k := k) B y = (q : ℝ)*size (ι := ι) (k := k) A H := by
  let n' := m-1+n
  have hM : 1+n'=m+n := by dsimp [n']; omega
  have hm' : m-1+1=m := by omega
  let T := X^(m-1)*(F-C W)
  let x := -(y^n'+aeval y T)
  have h1 : x*y = algebraMap A B (H^q) := by
    change -(y^n'+aeval y T)*y = algebraMap A B (H^q)
    simp only [eliminant,map_add,map_mul,map_sub,map_pow,aeval_X,aeval_C] at heq
    simp only [T,map_mul,map_sub,map_pow,aeval_X,aeval_C]
    rw [show m+n=n'+1 by omega,pow_succ,←hm',pow_succ] at heq
    linear_combination -heq
  have h2 : x^1+y^n'+aeval y T=algebraMap A B 0 := by simp [x,add_assoc]
  have hT : T.natDegree<n' := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X_pow,natDegree_sub_C]
    dsimp [n']; omega
  have hs : CoefficientSide ((above P₀ Q).valuation K₁) (algebraMap A K₁ (H^q))
      (algebraMap A K₁ 0) (T.map (algebraMap A K₁)) 1 n' := by
    simpa only [T,n',map_pow,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sub,
      Polynomial.map_C,map_zero] using (shifted_coefficient_side ((above P₀ Q).valuation K₁) hm
      (H := algebraMap A K₁ H) (F := F.map (algebraMap A K₁)) (W := algebraMap A K₁ W) (by
        simpa only [Polynomial.map_sub,Polynomial.map_C] using hside))
  obtain ⟨ht,v,γ,hγ,hv,hsize,hy⟩ := MixedOrdinaryExcess.exists_normalized_boundary
    Q hQ x y (H^q) 0 T (m := 1) (n := n') (by decide) hT (hM ▸ hprime) hpos
    (by simpa only [one_mul,hM] using hbound) hs h1 h2 (hM ▸ hdegree)
  have hH : H ≠ 0 := by
    intro hz
    have hq : q ≠ 0 := by rintro rfl; simp [boundaryPole] at hpos
    simp [boundaryPole,hz,zero_pow hq] at hpos
  have hnorm (b : B) (hb : b ≠ 0) : v b ≠ 0 := by
    obtain ⟨a,ha⟩ := Algebra.dvd_algebraMap_intNorm_self A B b
    have hn := hv.old_ne _ (Algebra.intNorm_ne_zero.mpr hb)
    intro h
    rw [ha,map_mul,h,zero_mul] at hn
    exact hn rfl
  refine ⟨ht,v,γ,hγ,hnorm,hM ▸ hv.old_class,hM ▸ hv.primitive,hsize,?_⟩
  have hp : size (ι := ι) (k := k) A (H^q) = (q : ℝ) * size (ι := ι) (k := k) A H :=
    (length (ι := ι) (k := k) A).map_pow H hH q
  simpa only [hM,Nat.cast_one,one_mul,hp] using hy

/-- Transport the intrinsic affine boundary to any realization of Frac(B).
Scaling the affine size by a positive constant rescales the valuation once,
while the ordinary loss remains exactly m/(m+n). -/
theorem fraction_pole_data {A B E : Type*} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]
    [Field E] [Algebra B E] [IsFractionRing B E]
    [Algebra A E] [IsScalarTower A B E] (sizeA : A → ℝ) (sizeB : B → ℝ) (H : A) (y : B) {m n q ℓ : ℕ}
    (hm : 0<m) (hℓ : 0<ℓ) (hmq : m=ℓ*q) (v : Valuation B ℤᵐ⁰) (γ τ : ℝ)
    (hγ : 0<γ) (hτ : 0<τ) (hfaith : ∀ b : B, b ≠ 0 → v b ≠ 0)
    (hclass : ∀ a : A, a ≠ 0 → ((v (algebraMap A B a)).log : ZMod (m+n))=0)
    (hprim : IsUnit ((v y).log : ZMod (m+n)))
    (hsize : ∀ z : B, z≠0 → sizeB z = γ*(v z).log)
    (hy : y ≠ 0)
    (hratio : ((m+n : ℕ) : ℝ)*sizeB y = (q : ℝ)*sizeA H) :
    ∃ (u : Valuation E ℤᵐ⁰) (w : ℝ), 0 < w ∧
      (∀ a : A, a≠0 → ((u (algebraMap A E a)).log : ZMod (m+n))=0) ∧
      IsUnit ((u (algebraMap B E y)).log : ZMod (m+n)) ∧
      (∀ b : B, b≠0 → τ * sizeB b = w*(u (algebraMap B E b)).log) ∧
      w*(u (algebraMap B E y)).log = ((m : ℝ)/((m+n : ℕ) : ℝ)) * (τ*sizeA H / (ℓ : ℝ)) := by
  have hS : B⁰ ≤ v.supp.primeCompl := fun z hz => hfaith z (mem_nonZeroDivisors_iff_ne_zero.mp hz)
  let u := v.extendToLocalization hS E
  have hu (z : B) : u (algebraMap B E z) = v z := Valuation.extendToLocalization_apply_map_apply ..
  refine ⟨u,τ*γ,mul_pos hτ hγ,?_,(hu y) ▸ hprim,?_,?_⟩
  · intro a ha
    rw [IsScalarTower.algebraMap_apply A B E,hu]
    exact hclass a ha
  · intro b hb
    rw [hu,hsize b hb,mul_assoc]
  · rw [hu,mul_assoc,← hsize y hy]
    have hM : ((m+n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m+n≠0 by omega)
    have hl : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
    have hm' : (m : ℝ) = (ℓ : ℝ)*(q : ℝ) := by exact_mod_cast hmq
    have he : sizeB y = (q : ℝ)*sizeA H / ((m+n : ℕ) : ℝ) :=
      (eq_div_iff hM).mpr ((mul_comm ..).trans hratio)
    rw [he]
    field_simp [hM,hl]
    rw [hm']
    ring

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

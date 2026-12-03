import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBalancedMinimum
import HereditaryAtomicity.PrimeCounterexample.MixedBalancedSize

/-! # The intrinsic size of an extended ideal in a balanced component

A real lower bound in the old size converts to an integral pole cutoff. Its
ceiling in the old boundary units is also a bound for the normalized order
in the new field. The global norm formula converts it back to the same size.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open AffinePerfection CharTwoCounterexample CharTwoCounterexample.SmallDivisorDescent MixedBalanced MixedPrincipalSize MixedDivisorDegree MixedInfinityNorm IsDedekindDomain
open scoped nonZeroDivisors WithZero
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeNewFinite
  MixedBalanced.mixedSizeVOld MixedBalanced.mixedSizeOldFraction
  MixedBalanced.mixedSizeOldIntFinite MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion
  MixedBalanced.mixedSizeVNew MixedBalanced.mixedSizeNewFraction
  MixedBalanced.mixedSizeNewIntegralFinite MixedBalanced.mixedSizeOldTorsion MixedBalanced.mixedSizeNewTorsion MixedBalanced.mixedSizeFaithful

/-- A unique place over the original boundary forces uniqueness over
each old boundary prime. The two normalizations identify inside the
same upper field by transitivity of integral closure. -/
theorem relative_unique_of_absolute {V W L : Type*} [CommRing V] [CommRing W] [Field L]
    [Algebra V W] [Algebra W L] [Algebra V L] [IsScalarTower V W L]
    [Algebra.IsIntegral V W] (P : Ideal V) (q : P.primesOver W)
    (unique : (P.primesOver (integralClosure V L)).Subsingleton) :
    (q.val.primesOver (integralClosure W L)).Subsingleton := by
  let X := integralClosure W L
  let : Algebra V X := (X.restrictScalars V).algebra
  have := IsScalarTower.of_algebraMap_eq (R := V) (S := W) (A := X) fun c =>
    Subtype.ext (IsScalarTower.algebraMap_apply V W L c)
  let e := Subalgebra.equivOfEq (X.restrictScalars V) (integralClosure V L)
    (InfinityTower.integralClosure_restrictScalars V W L)
  have up := subsingleton_primesOver_of_equiv P e.symm unique
  have : q.val.LiesOver P := q.property.2
  have into (r : Ideal X) (hr : r ∈ q.val.primesOver X) : r ∈ P.primesOver X := by
    have : r.LiesOver q.val := hr.2
    exact ⟨hr.1,Ideal.LiesOver.trans r q.val P⟩
  intro a ha b hb
  exact up (into a ha) (into b hb)

attribute [local instance 50] MixedBalanced.mixedSizeRelAlg MixedBalanced.mixedSizeRelTower

variable {ι k : Type} [Field k] [Nonempty ι]
variable (A C : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing C] [IsDomain C] [IsIntegrallyClosed C]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra A C] [Module.Finite A C] [FaithfulSMul A C]
    [Algebra (Seed ι k) C] [Module.Finite (Seed ι k) C] [FaithfulSMul (Seed ι k) C]
    [IsScalarTower (Seed ι k) A C]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]
    [Algebra.IsSeparable (FractionRing A) (FractionRing C)]

local notation "R₀" => Seed ι k
local notation "V₀" => BoundaryBase ι k (K := FractionRing R₀)
local notation "V₁" => integralClosure V₀ (FractionRing A)
local notation "V₂" => integralClosure V₁ (FractionRing C)
local notation "P₀" => IsDiscreteValuationRing.maximalIdeal V₀

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- Convert the lower pole bounds supplied by the balanced expansion at
one auxiliary prime into a global norm-size bound for every extended ideal. -/
theorem size_floor_of_normalized_floor
    (Q : BoundaryFibre (ι := ι) (k := k) A) (hq : ∀ t, t=Q)
    (r : Q.val.primesOver V₂) (hr : ∀ t, t=r)
    (J : Ideal A) (μ : ℝ)
    (old : ∀ a ∈ J, a ≠ 0 → μ ≤ size (ι := ι) (k := k) A a)
    (pole : ∀ ν : ℚ, (∀ a ∈ J, a ≠ 0 → ν ≤ (boundaryPole A Q a : ℚ)) →
      ∀ z ∈ J.map (algebraMap A C), z ≠ 0 →
        FactorCover.normalizedBranchOrder V₁ (FractionRing C) (above (B := V₂) (above P₀ Q) r)
          (algebraMap C (FractionRing C) z) ≤ ↑(-ν)) :
    ∀ z ∈ J.map (algebraMap A C), z ≠ 0 → μ ≤ size (ι := ι) (k := k) C z := by
  let d := Q.val.ramificationIdx V₀
  have hd : (0 : ℝ) < d := by exact_mod_cast Q.val.ramificationIdx_pos V₀
  let N : ℤ := ⌈μ * d/8⌉
  have hN : ∀ a ∈ J, a ≠ 0 → (N:ℚ) ≤ boundaryPole A Q a := by
    intro a ha hne
    have h := old a ha hne
    rw [size_eq_boundary A Q hq a hne] at h
    change μ ≤ _ / (d : ℝ) at h
    have hn : N ≤ boundaryPole A Q a := Int.ceil_le.mpr (by linarith [(le_div_iff₀ hd).mp h])
    exact_mod_cast hn
  intro z hz hne
  let v := FactorCover.normalizedBranchOrder V₁ (FractionRing C) (above (B := V₂) (above P₀ Q) r)
  have hzK := (map_ne_zero_iff _ (IsFractionRing.injective C (FractionRing C))).mpr hne
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hzK)
  have hval := pole N hN z hz hne
  change v _ ≤ ↑(-((N : ℤ) : ℚ)) at hval
  rw [← ha,WithTop.coe_le_coe] at hval
  have hval' : (a : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hval
  rw [size_eq_relative_order A C Q hq r hr z hne]
  change μ ≤ -8 * (((v _).untopD 0 : ℚ) : ℝ)/d
  rw [← ha]
  change μ ≤ -8*(a : ℝ)/d
  apply (le_div_iff₀ hd).mpr
  have hn := Int.le_ceil (μ*d/8)
  change μ*d/8 ≤ (N:ℝ) at hn
  linarith

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- On each sufficiently late balanced component, every old ideal keeps
each of its real intrinsic lower bounds. The auxiliary prime and the
presentation are those of the actual balanced repair. -/
theorem eventually_preserves_size_floor [Finite ι] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] [PerfectRing k p]
    (Q : BoundaryFibre (ι := ι) (k := k) A) (hq : ∀ t, t=Q)
    (f : A) (hf : ∀ b : FractionRing A, b^p ≠ algebraMap _ _ f)
    (hsize : 0 < size (ι := ι) (k := k) A f) :
    ∃ N : ℕ, ∀ L ≥ N, L.Prime →
      ∀ (T : Type) [CommRing T] [IsDomain T] [IsIntegrallyClosed T]
        [Algebra A T] [Module.Finite A T] [FaithfulSMul A T]
        [Algebra R₀ T] [Module.Finite R₀ T] [FaithfulSMul R₀ T] [IsScalarTower R₀ A T]
        [Algebra.IsSeparable (FractionRing A) (FractionRing T)],
      (∃ q : BoundaryFibre (ι := ι) (k := k) T, ∀ t, t=q) →
      let n := smallExponent p L
      ∀ (_ : FactorCover.Ring f (p*L-n) n ≃ₐ[A] T) (J : Ideal A) (μ : ℝ),
      (∀ a ∈ J, a ≠ 0 → μ ≤ size (ι := ι) (k := k) A a) →
      ∀ z ∈ J.map (algebraMap A T), z ≠ 0 → μ ≤ size (ι := ι) (k := k) T z := by
  classical
  have hconst (c : k) : algebraMap k (FractionRing R₀) c ∈ V₀ := by
    rw [IsScalarTower.algebraMap_apply k R₀ (FractionRing R₀)]
    apply (mem_degreeInfinity_iff_isConstant ι k _).mpr
    simp [MvPolynomial.algebraMap_eq]
  let : Algebra k V₀ := ((algebraMap k (FractionRing R₀)).codRestrict (V₀).toSubring hconst).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := V₀) (A := FractionRing R₀) fun _ => rfl
  have : Algebra.EssFiniteType k V₀ := essFiniteType_degreeInfinity ι k (FractionRing R₀) (Classical.choice inferInstance)
  let : Algebra k V₁ := ((algebraMap V₀ V₁).comp (algebraMap k V₀)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := V₀) (A := V₁) fun _ => rfl
  let : Algebra.EssFiniteType k V₁ := .comp k V₀ V₁
  let : CharP (FractionRing R₀) p := charP_of_injective_algebraMap (algebraMap k (FractionRing R₀)).injective p
  let : CharP (FractionRing A) p := charP_of_injective_algebraMap (algebraMap (FractionRing R₀) (FractionRing A)).injective p
  have hne : f ≠ 0 := fun h => hf 0 (by rw [h,map_zero,zero_pow hp.out.ne_zero])
  have hm := (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hne
  rw [size_eq_boundary A Q hq f hne] at hsize
  have hd : 0 < (Q.val.ramificationIdx V₀ : ℝ) := by exact_mod_cast Q.val.ramificationIdx_pos V₀
  have hpos : 0 < boundaryPole A Q f := by
    have h : (0:ℝ) < boundaryPole A Q f := by linarith [(div_pos_iff_of_pos_right hd).mp hsize]
    exact_mod_cast h
  let v := above P₀ Q
  have hv : 1 < v.valuation (FractionRing A) (algebraMap _ _ f) :=
    (WithZero.log_lt_log one_ne_zero ((v.valuation _).ne_zero_iff.mpr hm)).mp (by rw [WithZero.log_one]; exact hpos)
  obtain ⟨N,bounds⟩ := eventually_preserves_ideal_floor (R := A) k p v f hf hv
  refine ⟨N,fun L hN hpL T _ _ _ _ _ _ _ _ _ _ _ hT => ?_⟩
  let V₂' := integralClosure V₁ (FractionRing T)
  let : IsScalarTower V₀ V₁ (FractionRing T) := IsScalarTower.of_algebraMap_eq
    (R := V₀) (S := V₁) (A := FractionRing T) fun c =>
      IsScalarTower.algebraMap_apply (FractionRing R₀) (FractionRing A) (FractionRing T) (algebraMap V₀ (FractionRing R₀) c)
  obtain ⟨q,hq'⟩ := hT
  have habs : ((P₀).asIdeal.primesOver (integralClosure V₀ (FractionRing T))).Subsingleton :=
    fun a ha b hb => congrArg Subtype.val ((hq' ⟨a,ha⟩).trans (hq' ⟨b,hb⟩).symm)
  have hrel := relative_unique_of_absolute (L := FractionRing T) (P₀).asIdeal Q habs
  have : Q.val.IsPrime := Q.property.1
  let R : Q.val.primesOver V₂' := Classical.choice (Q.val.nonempty_primesOver (S := integralClosure V₁ (FractionRing T)))
  have hr (t : Q.val.primesOver V₂') : t=R := Subtype.ext (hrel t.property R.property)
  dsimp only
  intro e J μ old
  apply size_floor_of_normalized_floor A T Q hq R hr J μ old
  intro ν hv z hz hne
  let φ := (IsScalarTower.toAlgHom A T (FractionRing T)).comp e.toAlgHom
  have he : e.symm.toRingHom.comp (algebraMap A T) = algebraMap A _ := RingHom.ext e.symm.commutes
  have hmem := Ideal.mem_map_of_mem e.symm.toRingHom hz
  rw [Ideal.map_map,he] at hmem
  have hzE : φ (e.symm z) = algebraMap T (FractionRing T) z := by
    change algebraMap T _ (e (e.symm z)) = _
    rw [e.apply_symm_apply]
  have hne' : φ (e.symm z) ≠ 0 := hzE ▸ (map_ne_zero_iff _ (IsFractionRing.injective T _)).mpr hne
  have bound := bounds L hN hpL (B := V₂') (E := FractionRing T) (above (B := V₂') v R) φ J ν
    (fun a ha hn => hv a ha ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mp hn)) _ hmem hne'
  exact (congrArg (FactorCover.normalizedBranchOrder V₁ (FractionRing T) (above (B := V₂') v R)) hzE).symm.le.trans bound

end HereditaryAtomicity.PrimeCounterexample.BalancedCover

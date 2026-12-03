import HereditaryAtomicity.PrimeCounterexample.CurveBalancedSize
import HereditaryAtomicity.PrimeCounterexample.MixedPrincipalSize
import HereditaryAtomicity.AffinePerfection.DetectingMarksGeometry

/-! # Wild balanced branches on a finite normal cover of affine space -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedBalanced

open CharTwoCounterexample AffinePerfection IsDedekindDomain MixedPrincipalSize MixedInfinityNorm
open BalancedCover MixedDivisorDegree CharTwoCounterexample.SmallDivisorDescent
open scoped nonZeroDivisors WithZero

/-- The sharp relative order on any realization, with a common cutoff
for all upper fields and all their boundary primes. -/
def SharpAt {A V K : Type} [CommRing A] [CommRing V] [IsDedekindDomain V] [Field K]
    [Algebra V K] [IsFractionRing V K] [Algebra A K]
    (v : HeightOneSpectrum V) (f : A) (p L H : ℕ) : Prop :=
  ∀ {W E : Type} [CommRing W] [IsDedekindDomain W] [Algebra V W] [Module.Finite V W]
    [Module.IsTorsionFree V W] [Field E] [Algebra K E] [Algebra V E] [IsScalarTower V K E]
    [Algebra W E] [IsFractionRing W E] [IsScalarTower V W E]
    [Algebra A E] [IsScalarTower A K E] (w : HeightOneSpectrum W) [w.asIdeal.LiesOver v.asIdeal],
    let n := smallExponent p L
    ∀ φ : FactorCover.Ring f (p*L-n) n →ₐ[A] E,
      IsGreatest (FactorCover.normalizedBranchOrder V E w '' (Set.range φ \ Set.range (algebraMap A E)))
        (↑(-((n:ℚ)*H/(p*L))) : WithTop ℚ)

/-- The actual full-degree field and the two possible boundary profiles.
The second case includes purity of the residue extension. -/
def BranchAt {A V K Ω : Type} [CommRing A] [CommRing V] [IsDedekindDomain V]
    [Field K] [Field Ω] [Algebra A K] [Algebra V K] [IsFractionRing V K] [Algebra K Ω]
    (v : HeightOneSpectrum V) (f : A) (p L : ℕ) : Prop :=
  let n := smallExponent p L
  ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = p*L ∧
    Nonempty (FactorCover.Ring (algebraMap A K f) (p*L-n) n ≃ₐ[K] E) ∧
    (letI := ((algebraMap K E).comp (algebraMap V K)).toAlgebra
     ∃ (w : HeightOneSpectrum (integralClosure V E)) (hw : w.asIdeal.LiesOver v.asIdeal),
       ((w.asIdeal.ramificationIdx V = p*L ∧ w.asIdeal.inertiaDeg V = 1) ∨
        (w.asIdeal.ramificationIdx V = L ∧ w.asIdeal.inertiaDeg V = p ∧
          (letI := (Ideal.ResidueField.map v.asIdeal w.asIdeal
            (algebraMap V (integralClosure V E)) hw.over).toAlgebra
           IsPurelyInseparable v.asIdeal.ResidueField w.asIdeal.ResidueField))) ∧
       ∀ q ∈ v.asIdeal.primesOver (integralClosure V E), q = w.asIdeal)

section Stage

variable {ι k : Type} [Field k] [Finite ι] [Nonempty ι]
variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]

attribute [local instance] FractionRing.liftAlgebra
local notation "R₀" => Seed ι k
local notation "K₀" => FractionRing R₀
local notation "K₁" => FractionRing A
local notation "V" => BoundaryBase ι k (K := K₀)
local notation "W" => integralClosure V K₁
local notation "P" => IsDiscreteValuationRing.maximalIdeal V

variable [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]

local instance mixedBalancedFinite : FiniteDimensional K₀ K₁ := .of_isLocalization R₀ A R₀⁰
local instance mixedBalancedDedekind : IsDedekindDomain W := integralClosure.isDedekindDomain V K₀ K₁
local instance mixedBalancedFraction : IsFractionRing W K₁ := IsIntegralClosure.isFractionRing_of_finite_extension V K₀ K₁ W
local instance mixedBalancedIntegralFinite : Module.Finite V W := IsIntegralClosure.finite V K₀ K₁ W
local instance mixedBalancedTorsion : Module.IsTorsionFree V K₁ := Module.IsTorsionFree.trans_faithfulSMul V K₀ K₁
local instance mixedBalancedClosureTorsion : Module.IsTorsionFree V W := IsIntegralClosure.isTorsionFree V K₁

omit [IsIntegrallyClosed A] in
private theorem geometric_normalized_hyperplane :
    ∃ (_ : Algebra k W), Algebra.EssFiniteType k W := by
  classical
  have hconst (c : k) : algebraMap k K₀ c ∈ V := by
    rw [IsScalarTower.algebraMap_apply k R₀ K₀]
    apply (mem_degreeInfinity_iff_isConstant ι k _).mpr
    simp [MvPolynomial.algebraMap_eq]
  let : Algebra k V := ((algebraMap k K₀).codRestrict (V).toSubring hconst).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := V) (A := K₀) fun _ => rfl
  have : Algebra.EssFiniteType k V := essFiniteType_degreeInfinity ι k K₀ (Classical.choice inferInstance)
  let : Algebra k W := ((algebraMap V W).comp (algebraMap k V)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := V) (A := W) fun _ => rfl
  exact ⟨inferInstance, .comp k V W⟩

omit [IsIntegrallyClosed A] in
/-- The old finite stage itself supplies a best Frobenius correction at
its boundary prime, together with the obstruction which terminates
cancellation. The second alternative detects an actual nonpower in the
old residue field. -/
theorem exists_boundary_correction (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (Q : BoundaryFibre (ι := ι) (k := k) A) (f : K₁) (hf : ∀ b : K₁, b^p ≠ f) :
    let v := above P Q
    ∃ a : K₁, (∀ b : K₁, v.valuation K₁ (f-a^p) ≤ v.valuation K₁ (f-b^p)) ∧
      (p.Coprime (WithZero.log (v.valuation K₁ (f-a^p))).natAbs ∨
        ∃ (s : K₁) (hs : v.valuation K₁ (s^p*(f-a^p)) = 1),
          ∀ z : v.asIdeal.ResidueField, z^p ≠ boundaryResidue v hs.le) := by
  obtain ⟨_,_⟩ := geometric_normalized_hyperplane (ι := ι) (k := k) A
  let : CharP K₀ p := charP_of_injective_algebraMap (algebraMap k K₀).injective p
  let : CharP K₁ p := charP_of_injective_algebraMap (algebraMap K₀ K₁).injective p
  let v := above P Q
  obtain ⟨a,ha⟩ := exists_best_frobenius_at_heightOne k v p f hf
  exact ⟨a,ha,obstruction_of_best_frobenius v p hf ha⟩

/-- For a primitive pole on the actual finite affine model, the same
auxiliary prime supplies both the full wild/tame branch and the sharp
minimum on new affine functions. The normalized old hyperplane supplies
the geometric Frobenius cutoff even when its residue field is imperfect. -/
theorem eventually_branch_and_sharp (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]
    (Q : BoundaryFibre (ι := ι) (k := k) A)
    (hu : ∀ q : BoundaryFibre (ι := ι) (k := k) A, q = Q)
    (f : A) (hf : ∀ b : K₁, b^p ≠ algebraMap A K₁ f)
    (hfsize : 0 < size (ι := ι) (k := k) A f) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      BranchAt (Ω := AlgebraicClosure K₁) (K := K₁) (above P Q) f p L ∧
      SharpAt (K := K₁) (above P Q) f p L (boundaryPole A Q f).toNat := by
  obtain ⟨_,_⟩ := geometric_normalized_hyperplane (ι := ι) (k := k) A
  let : CharP K₀ p := charP_of_injective_algebraMap (algebraMap k K₀).injective p
  let : CharP K₁ p := charP_of_injective_algebraMap (algebraMap K₀ K₁).injective p
  let v := above P Q
  have hfn : f ≠ 0 := by
    rintro rfl
    exact hf 0 (by simp [hp.out.ne_zero])
  have hn (x : A) (hx : x ≠ 0) : 0 ≤ boundaryPole A Q x := by
    have h := norm_degree_eq_boundary A Q hu x hx
    have hpos := Q.val.inertiaDeg_pos V
    by_contra! hc
    have hlt := mul_neg_of_pos_of_neg (show (0:ℤ) < Q.val.inertiaDeg V by exact_mod_cast hpos) hc
    omega
  have hpole : 0 < boundaryPole A Q f := by
    rw [size_eq_boundary A Q hu f hfn] at hfsize
    have hzero : boundaryPole A Q f ≠ 0 := fun hz => by simp [hz] at hfsize
    exact lt_of_le_of_ne (hn f hfn) hzero.symm
  have hv0 : v.valuation K₁ (algebraMap A K₁ f) ≠ 0 := (v.valuation K₁).ne_zero_iff.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective A K₁)).mpr hfn)
  have hval : 1 < v.valuation K₁ (algebraMap A K₁ f) := (WithZero.log_lt_log one_ne_zero hv0).mp
    (by rw [WithZero.log_one]; exact hpole)
  obtain ⟨N,hN⟩ := eventually_full_degree_divisorial_branch (Ω := AlgebraicClosure K₁) k p v hf hval
  obtain ⟨T,hT⟩ := CurveSchedule.eventually_sharp_balanced_order k p v f
    (fun a ha => hn a (fun e => ha (by rw [e, map_zero]))) hf hval
    (Int.toNat_of_nonneg hpole.le).symm
  exact ⟨max N T, fun L hL hprime =>
    ⟨hN L (by omega) hprime,hT L (by omega) hprime⟩⟩

end Stage
end HereditaryAtomicity.PrimeCounterexample.MixedBalanced

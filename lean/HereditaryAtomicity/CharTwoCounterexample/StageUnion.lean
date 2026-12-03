import HereditaryAtomicity.CharP.FunctionField
import HereditaryAtomicity.SeminormalBranches
import Mathlib.Algebra.Algebra.Subalgebra.Directed
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID

/-!
# Directed unions of the affine stages

Use a fixed base ring and a common ambient field for the tower. Each finite set of
elements of its union lies in a common stage. This applies at once to the coefficients
of an integral equation and to the numerator and denominator of one of its roots.
-/

namespace HereditaryAtomicity.CharTwoCounterexample.StageUnion

open Polynomial

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
variable (A : ℕ →o Subalgebra R K)

/-- The union as a subalgebra of the common ambient field. -/
noncomputable abbrev ring : Subalgebra R K := ⨆ n, A n

theorem mem_ring {x : K} : x ∈ ring A ↔ ∃ n, x ∈ A n := by
  change x ∈ ((⨆ n, A n : Subalgebra R K) : Set K) ↔ _
  rw [Subalgebra.coe_iSup_of_directed A.monotone.directed_le, Set.mem_iUnion]
  rfl

/-- Finite sets of elements of the union lift simultaneously. -/
theorem exists_stage (s : Finset (ring A)) :
    ∃ n, ∀ x ∈ s, (x : K) ∈ A n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x s _ ih =>
    obtain ⟨n, hn⟩ := (mem_ring A).mp x.property
    obtain ⟨m, hm⟩ := ih
    refine ⟨max n m, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hys
    · exact A.monotone (Nat.le_max_left ..) hn
    · exact A.monotone (Nat.le_max_right ..) (hm _ hys)

/-- The inclusion of a stage into the union, with the same ambient values. -/
noncomputable def inclusion (n : ℕ) : A n →ₐ[R] ring A :=
  Subalgebra.inclusion (le_iSup (fun i => A i) n)

/-- A divisibility relation in the union occurs at a stage containing both
the divisor and a cofactor. -/
theorem exists_stage_of_dvd {f g : ring A} (h : g ∣ f) :
    ∃ n, ∃ a b : A n, inclusion A n a = g ∧ inclusion A n (a * b) = f := by
  classical
  obtain ⟨c, rfl⟩ := h
  obtain ⟨n, hn⟩ := exists_stage A {g, c}
  exact ⟨n, ⟨g, hn _ (by simp)⟩, ⟨c, hn _ (by simp)⟩, rfl, rfl⟩

/-- Lift a polynomial and any additional finite list of elements to a single stage. -/
theorem exists_polynomial_stage (p : (ring A)[X]) (s : Finset (ring A)) :
    ∃ n, (∀ x ∈ s, (x : K) ∈ A n) ∧
      ∃ q : (A n)[X], q.map (inclusion A n).toRingHom = p := by
  classical
  obtain ⟨n, hn⟩ := exists_stage A (s ∪ p.coeffs)
  refine ⟨n, fun x hx => hn x (Finset.mem_union_left _ hx), ?_⟩
  apply p.mem_lifts.mp
  apply p.lifts_iff_coeffs_subset_range.mpr
  intro x hx
  exact ⟨⟨x, hn x (Finset.mem_union_right _ hx)⟩, rfl⟩

/-- Relative integrality survives the union of the tower. -/
theorem integral (h : ∀ n, Algebra.IsIntegral R (A n)) :
    Algebra.IsIntegral R (ring A) :=
  (Algebra.isIntegral_iSup (fun n => A n)).mpr h

/-- Normality descends to a common finite stage for a monic equation and both
terms of a fraction. The ambient field may be larger than the fraction field
of every stage and of the union. -/
theorem integrallyClosed (h : ∀ n, IsIntegrallyClosed (A n)) :
    IsIntegrallyClosed (ring A) := by
  classical
  let D := ring A
  apply (isIntegrallyClosed_iff (FractionRing D)).mpr
  rintro x ⟨p, hp, hpx⟩
  obtain ⟨u, v, _, huv⟩ := IsFractionRing.div_surjective D x
  obtain ⟨n, hn, q, hq⟩ := exists_polynomial_stage A p {u, v}
  let u' : A n := ⟨u, hn u (by simp)⟩
  let v' : A n := ⟨v, hn v (by simp)⟩
  let ι := (inclusion A n).toRingHom
  have hι : Function.Injective ι := Subalgebra.inclusion_injective _
  let j := (algebraMap D (FractionRing D)).comp ι
  have hj : Function.Injective j := (IsFractionRing.injective D _).comp hι
  let σ : FractionRing (A n) →+* FractionRing D := IsFractionRing.lift hj
  have hσ (a : A n) : σ (algebraMap (A n) _ a) = j a :=
    IsFractionRing.lift_algebraMap hj a
  let z := algebraMap (A n) (FractionRing (A n)) u' / algebraMap (A n) _ v'
  have hz : σ z = x := by
    change σ (_ / _) = x
    rw [map_div₀, hσ, hσ]
    exact huv
  have hzint : IsIntegral (A n) z := by
    refine ⟨q, Polynomial.monic_of_injective hι (hq.symm ▸ hp), ?_⟩
    apply σ.injective
    have hcomp : (algebraMap D (FractionRing D)).comp ι =
        σ.comp (algebraMap (A n) (FractionRing (A n))) :=
      RingHom.ext fun a => (hσ a).symm
    change σ (aeval z q) = σ 0
    rw [Polynomial.map_aeval_eq_aeval_map hcomp, hz, hq, map_zero]
    exact hpx
  obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff (FractionRing (A n))).mp (h n) hzint
  exact ⟨ι a, (hσ a).symm.trans ((congrArg σ ha).trans hz)⟩

/-- An integral domain integral over an embedded polynomial line has dimension one. -/
theorem polynomialIntegral_ringKrullDim_eq_one (k D : Type*) [Field k]
    [CommRing D] [IsDomain D] [Algebra k[X] D] [Algebra.IsIntegral k[X] D]
    (hinj : Function.Injective (algebraMap k[X] D)) : ringKrullDim D = 1 := by
  have : Ring.KrullDimLE 1 D := krullDimLE_one_of_integral k[X] D
  apply eq_of_le_of_not_lt (by simpa using (Ring.krullDimLE_iff.mp this))
  intro h
  have hzero : ringKrullDim D ≤ 0 := Order.le_of_lt_succ h
  have : Ring.KrullDimLE 0 D := (Ring.krullDimLE_iff).mpr (by simpa using hzero)
  have hfield := isField_of_isIntegral_of_isField hinj Ring.KrullDimLE.isField_of_isDomain
  obtain ⟨g, hg⟩ := hfield.mul_inv_cancel (Polynomial.X_ne_zero (R := k))
  exact Polynomial.not_isUnit_X (isUnit_iff_dvd_one.mpr ⟨g, hg.symm⟩)

/-- The fraction field of the same domain has transcendence degree one over the constants. -/
theorem polynomialIntegral_fractionRing_trdeg (k D : Type*) [Field k]
    [CommRing D] [IsDomain D] [Algebra k D] [Algebra k[X] D] [IsScalarTower k k[X] D]
    [Algebra.IsIntegral k[X] D] (hinj : Function.Injective (algebraMap k[X] D)) :
    Algebra.trdeg k (FractionRing D) = 1 := by
  let F := FractionRing D
  have : Algebra.IsAlgebraic D F := IsLocalization.isAlgebraic _ (nonZeroDivisors D)
  have : FaithfulSMul k[X] D := (faithfulSMul_iff_algebraMap_injective ..).mpr hinj
  have : Algebra.IsAlgebraic k[X] F := Algebra.IsAlgebraic.trans k[X] D F
  have : FaithfulSMul k[X] F := (faithfulSMul_iff_algebraMap_injective ..).mpr
    ((IsScalarTower.algebraMap_eq k[X] D F) ▸ (IsFractionRing.injective D F).comp hinj)
  have hb := (IsTranscendenceBasis.polynomial Unit k).algebraMap_comp (A := F)
  simpa using hb.lift_cardinalMk_eq_trdeg.symm

example (k K : Type*) [Field k] [Field K] [Algebra k[X] K]
    (hinj : Function.Injective (algebraMap k[X] K))
    (A : ℕ →o Subalgebra k[X] K) (hA : ∀ n, Algebra.IsIntegral k[X] (A n)) :
    ringKrullDim (↥(⨆ n, A n)) = 1 := by
  let D := ⨆ n, A n
  have : Algebra.IsIntegral k[X] D := (Algebra.isIntegral_iSup (fun n => A n)).2 hA
  exact polynomialIntegral_ringKrullDim_eq_one k D (fun _ _ e => hinj (congrArg Subtype.val e))

example (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra k[X] K]
    [IsScalarTower k k[X] K] (hinj : Function.Injective (algebraMap k[X] K))
    (A : ℕ →o Subalgebra k[X] K) (hA : ∀ n, Algebra.IsIntegral k[X] (A n)) :
    let D := ⨆ n, A n
    Algebra.trdeg k (FractionRing D) = 1 := by
  let D := ⨆ n, A n
  have : Algebra.IsIntegral k[X] D := (Algebra.isIntegral_iSup (fun n => A n)).2 hA
  exact polynomialIntegral_fractionRing_trdeg k D (fun _ _ e => hinj (congrArg Subtype.val e))

/-- The tower's structural conclusions for its actual union over the polynomial seed. -/
theorem normal_dimension_and_trdeg (k Ω : Type*) [Field k] [Field Ω]
    [Algebra k Ω] [Algebra k[X] Ω] [IsScalarTower k k[X] Ω]
    (B : ℕ →o Subalgebra k[X] Ω) (hinj : Function.Injective (algebraMap k[X] Ω))
    (hInt : ∀ n, Algebra.IsIntegral k[X] (B n)) (hNorm : ∀ n, IsIntegrallyClosed (B n)) :
    IsIntegrallyClosed (ring B) ∧ ringKrullDim (ring B) = 1 ∧
      Algebra.trdeg k (FractionRing (ring B)) = 1 := by
  have : Algebra.IsIntegral k[X] (ring B) := integral B hInt
  have hbase : Function.Injective (algebraMap k[X] (ring B)) :=
    fun _ _ heq => hinj (congrArg Subtype.val heq)
  exact ⟨integrallyClosed B hNorm, polynomialIntegral_ringKrullDim_eq_one k (ring B) hbase,
    polynomialIntegral_fractionRing_trdeg k (ring B) hbase⟩

end HereditaryAtomicity.CharTwoCounterexample.StageUnion

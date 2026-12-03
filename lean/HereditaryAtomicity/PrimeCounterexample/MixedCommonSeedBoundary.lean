import HereditaryAtomicity.PrimeCounterexample.MixedDivisorRealization
import HereditaryAtomicity.PrimeCounterexample.MixedBoundaryPole
import HereditaryAtomicity.PrimeCounterexample.MixedBalancedBoundary
import HereditaryAtomicity.PrimeCounterexample.MixedSeedHyperplane

/-! # The unique geometric seed hyperplane and its normalized endpoint size -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonBoundary

open IsDedekindDomain MixedPrincipalSize MixedDivisorDegree MixedInfinityNorm
open scoped nonZeroDivisors WithZero
attribute [local instance] FractionRing.liftAlgebra

section Seed

variable {ι k : Type} [Field k] [Nonempty ι]
local notation "R₀" => Seed ι k
local notation "K₀" => FractionRing R₀
local notation "V₀" => BoundaryBase ι k (K := K₀)
local notation "P₀" => IsDiscreteValuationRing.maximalIdeal V₀

/-- Normalizing the seed hyperplane chart in its own function field
gives the same valuation ring, with just its original prime. -/
theorem seed_unique_hyperplane :
    ∃ Q : BoundaryFibre (ι := ι) (k := k) R₀, ∀ q, q = Q := by
  let V : Type := V₀
  let K : Type := K₀
  let f : K →+* K := IsFractionRing.lift (IsFractionRing.injective R₀ K)
  have hf : f = RingHom.id K := IsFractionRing.ringHom_ext (A := R₀) fun z =>
    IsFractionRing.lift_algebraMap (IsFractionRing.injective R₀ K) z
  let unique (c : Algebra V K) : Prop :=
    letI := c
    ∃ q : (P₀).asIdeal.primesOver (integralClosure V K), ∀ t, t = q
  change unique (f.comp (algebraMap V K)).toAlgebra
  rw [hf, RingHom.id_comp, toAlgebra_algebraMap]
  let W := ↥(integralClosure V K)
  have hb : integralClosure V K = ⊥ := IsIntegrallyClosed.integralClosure_eq_bot (R := V) (K := K)
  let e : V ≃ₐ[V] W := (Algebra.botEquivOfInjective (IsFractionRing.injective V K)).symm.trans
    (Subalgebra.equivOfEq _ _ hb.symm)
  have hu : ((P₀).asIdeal.primesOver V).Subsingleton := by
    intro r hr t ht
    have h1 := hr.2.over
    have h2 := ht.2.over
    change (P₀).asIdeal = Ideal.comap (RingHom.id V) r at h1
    change (P₀).asIdeal = Ideal.comap (RingHom.id V) t at h2
    simpa only [Ideal.comap_id] using h1.symm.trans h2
  have hh := MixedBalanced.subsingleton_primesOver_of_equiv (P₀).asIdeal e hu
  have : FaithfulSMul V W := (faithfulSMul_iff_algebraMap_injective ..).mpr
    fun a b h => IsFractionRing.injective V K (show algebraMap V K a = algebraMap V K b from
      congrArg (fun z : W => (z : K)) h)
  obtain ⟨r,hr,hr'⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := W) (P₀).asIdeal
  exact ⟨⟨r,hr.isPrime,hr'⟩,fun t => Subtype.ext (hh t.property ⟨hr.isPrime,hr'⟩)⟩

/-- An embedded seed model has a unique boundary prime. Every prescribed
coordinate shift has initial size eight and a positive intrinsic pole there. -/
theorem seed_image_boundary {B : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra R₀ B] [Module.Finite R₀ B] [FaithfulSMul R₀ B] (e : R₀ ≃ₐ[R₀] B) :
    let F := IsFractionRing.fieldEquivOfAlgEquiv K₀ K₀ (FractionRing B) e
    letI : Algebra.IsSeparable K₀ (FractionRing B) := AlgEquiv.Algebra.isSeparable F
    ∃ T : BoundaryFibre (ι := ι) (k := k) B, (∀ t, t = T) ∧ ∀ (j : ι) (a : k),
      size (ι := ι) (k := k) B (e (MvPolynomial.X j-MvPolynomial.C a)) = 8 ∧
      0 < boundaryPole B T (e (MvPolynomial.X j-MvPolynomial.C a)) := by
  let F := IsFractionRing.fieldEquivOfAlgEquiv K₀ K₀ (FractionRing B) e
  let : Algebra.IsSeparable K₀ (FractionRing B) := AlgEquiv.Algebra.isSeparable F
  obtain ⟨Q,hQ⟩ := seed_unique_hyperplane (ι := ι) (k := k)
  obtain ⟨T,hT⟩ := unique_hyperplane_of_equiv e Q hQ
  refine ⟨T,hT,fun j a => ?_⟩
  let z := (MvPolynomial.X j-MvPolynomial.C a : R₀)
  have hz : z.totalDegree = 1 := by
    rw [show z = MvPolynomial.X j + MvPolynomial.C (-a) by simp [z,sub_eq_add_neg],
      MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
    · exact MvPolynomial.totalDegree_X _
    · simp
  have hne : z ≠ 0 := fun h => by simp [h] at hz
  have hez : e z = algebraMap R₀ B z := by simpa using e.commutes z
  have hs : size (ι := ι) (k := k) B (e z) = 8 := by
    rw [hez,size_seed_polynomial (ι := ι) (k := k) B z hne,hz]; norm_num
  exact ⟨hs,(positive_pole_iff T hT _ ((map_ne_zero_iff _ e.injective).mpr hne)).mpr (hs ▸ (by norm_num))⟩

end Seed

end HereditaryAtomicity.PrimeCounterexample.MixedCommonBoundary

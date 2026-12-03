import HereditaryAtomicity.CharP.LevelConductor
import HereditaryAtomicity.AffinePerfection.GeometricProlongation
import HereditaryAtomicity.PrueferBranches
import HereditaryAtomicity.DVRBase.SourceIntersection
import Mathlib.RingTheory.LocalRing.LocalSubring
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Partial normalization of a finite affine order along the marked fibre

Inside the affine normalization, take the elements which return to the raw
order after multiplication by a power of the seed coordinate. Factoring a
polynomial conductor at zero identifies the actual stalks of this finite ring.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k[X] K]

/-- The partial normalization equals the raw order away from the seed fibre
and the normalization above the seed fibre. -/
def partialOrder (A B : Subalgebra k[X] K) : Subalgebra k[X] K where
  carrier := {x | x ∈ B ∧ ∃ n : ℕ, (algebraMap k[X] K X)^n * x ∈ A}
  algebraMap_mem' a := ⟨B.algebraMap_mem a, 0, by simp⟩
  zero_mem' := ⟨B.zero_mem, 0, by simp⟩
  one_mem' := ⟨B.one_mem, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨hx,n,ha⟩ ⟨hy,m,hb⟩
    refine ⟨B.add_mem hx hy, n+m, ?_⟩
    let z := algebraMap k[X] K X
    have hz : z ∈ A := A.algebraMap_mem _
    have h₁ := A.mul_mem (A.pow_mem hz m) ha
    have h₂ := A.mul_mem (A.pow_mem hz n) hb
    convert A.add_mem h₁ h₂ using 1
    change z^(n+m)*(x+y) = z^m*(z^n*x)+z^n*(z^m*y)
    ring
  mul_mem' := by
    rintro x y ⟨hx,n,ha⟩ ⟨hy,m,hb⟩
    refine ⟨B.mul_mem hx hy, n+m, ?_⟩
    convert A.mul_mem ha hb using 1
    ring

theorem raw_le_partialOrder {A B : Subalgebra k[X] K} (h : A ≤ B) : A ≤ partialOrder A B :=
  fun _ hx => ⟨h hx,0,by simpa using hx⟩

theorem partialOrder_le_normalization (A B : Subalgebra k[X] K) : partialOrder A B ≤ B :=
  fun _ hx => hx.1

/-- A finite normalization makes the literal partially normalized order
finite over the polynomial line as well. -/
theorem finite_partialOrder (A B : Subalgebra k[X] K) [Module.Finite k[X] B] :
    Module.Finite k[X] (partialOrder A B) :=
  Module.Finite.of_injective (Subalgebra.inclusion (partialOrder_le_normalization A B)).toLinearMap
    (Subalgebra.inclusion_injective (partialOrder_le_normalization A B))

/-- One polynomial coprime to the seed coordinate clears the whole
normalization into the partial order. The exponent used here is specific to
this finite order. -/
theorem exists_local_conductor (A B : Subalgebra k[X] K)
    [FaithfulSMul k[X] A] [IsFractionRing A K] [Algebra.IsAlgebraic k[X] A]
    [Module.Finite k[X] B] :
    ∃ u : k[X], IsCoprime X u ∧ ∀ x ∈ B, algebraMap k[X] K u * x ∈ partialOrder A B := by
  obtain ⟨c,hc,hclear⟩ := CharP.exists_nonzero_base_conductor k[X] A K B B.val
  obtain ⟨u,he,hu⟩ := c.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hc 0
  simp only [C_0,sub_zero] at he hu
  refine ⟨u,(prime_X.coprime_iff_not_dvd).mpr hu, fun x hx => ?_⟩
  obtain ⟨r,hr⟩ := hclear ⟨x,hx⟩
  refine ⟨B.mul_mem (B.algebraMap_mem _) hx,c.rootMultiplicity 0,?_⟩
  change (r : K) = algebraMap k[X] K c * x at hr
  rw [he,map_mul,map_pow,mul_assoc] at hr
  exact hr ▸ r.property

section Stalks

variable {E : Type*} [Field E]

/-- Membership in the embedded stalk is equivalent to clearing by one
element of the source outside the indicated prime. -/
theorem mem_stalk_iff (A : Subring E) (P : Ideal A) [P.IsPrime] {x : E} :
    x ∈ (LocalSubring.ofPrime A P).toSubring ↔ ∃ s : A, s ∉ P ∧ (s : E) * x ∈ A := by
  let T := (LocalSubring.ofPrime A P).toSubring
  constructor
  · intro hx
    obtain ⟨⟨a,s⟩,he⟩ := IsLocalization.surj P.primeCompl (⟨x,hx⟩ : T)
    have h : x * ((s : A) : E) = a := congrArg Subtype.val he
    exact ⟨s,s.property,by rw [mul_comm,h]; exact a.property⟩
  · rintro ⟨s,hs,hm⟩
    have hs0 : (s : E) ≠ 0 := fun h => hs ((Subtype.ext h : s = 0) ▸ P.zero_mem)
    have hi : (s : E)⁻¹ ∈ T := Submonoid.inv_mem_of_isUnit
      (IsLocalization.map_units T (⟨s,hs⟩ : P.primeCompl))
    have h := T.mul_mem hi (LocalSubring.le_ofPrime A P hm)
    simpa only [← mul_assoc,inv_mul_cancel₀ hs0,one_mul] using h

/-- Denominators regular at the contracted prime identify the localizations
of two embedded orders in the common ambient field. -/
theorem stalk_eq_of_clearing {A B : Subring E} (hAB : A ≤ B)
    (Q : Ideal B) [Q.IsPrime] (P : Ideal A) [P.IsPrime]
    (hover : P = Q.comap (Subring.inclusion hAB))
    (hclear : ∀ b ∈ B, ∃ s : A, s ∉ P ∧ (s : E)*b ∈ A) :
    (LocalSubring.ofPrime A P).toSubring = (LocalSubring.ofPrime B Q).toSubring := by
  ext x
  rw [mem_stalk_iff,mem_stalk_iff]
  constructor
  · rintro ⟨d,hd,hx⟩
    refine ⟨Subring.inclusion hAB d, ?_, hAB hx⟩
    rwa [hover] at hd
  · rintro ⟨b,hb,hbx⟩
    obtain ⟨s,hs,hsb⟩ := hclear b b.property
    obtain ⟨t,ht,htx⟩ := hclear _ hbx
    let d : A := ⟨(s : E)*b,hsb⟩
    have hd : d ∉ P := by
      rw [hover] at hs ⊢
      change Subring.inclusion hAB s * b ∉ Q
      exact Q.primeCompl.mul_mem hs hb
    refine ⟨t*d,P.primeCompl.mul_mem ht hd,?_⟩
    convert A.mul_mem s.property htx using 1
    change ((t : E)*((s : E)*b))*x = (s : E)*((t : E)*((b : E)*x))
    ring

end Stalks

/-- Off the marked fibre the local rings of the raw and partial orders are
equal at every prime. -/
theorem partialOrder_stalk_off_seed {A B : Subalgebra k[X] K} (hAB : A ≤ B)
    (Q : Ideal (partialOrder A B)) [Q.IsPrime] (P : Ideal A) [P.IsPrime]
    (hover : P = Q.comap ((Subalgebra.inclusion (raw_le_partialOrder hAB)).toRingHom))
    (hz : algebraMap k[X] A X ∉ P) :
    (LocalSubring.ofPrime A.toSubring P).toSubring =
      (LocalSubring.ofPrime (partialOrder A B).toSubring Q).toSubring := by
  apply stalk_eq_of_clearing (A := A.toSubring) (B := (partialOrder A B).toSubring) (raw_le_partialOrder hAB) Q P hover
  rintro b ⟨_,n,hn⟩
  exact ⟨(algebraMap k[X] A X)^n,P.primeCompl.pow_mem hz n,hn⟩

/-- At primes over the seed zero the local rings of the partial order and
the full normalization coincide. -/
theorem partialOrder_stalk_over_seed (A B : Subalgebra k[X] K)
    [FaithfulSMul k[X] A] [IsFractionRing A K] [Algebra.IsAlgebraic k[X] A]
    [Module.Finite k[X] B] (Q : Ideal B) [Q.IsPrime]
    (P : Ideal (partialOrder A B)) [P.IsPrime]
    (hover : P = Q.comap ((Subalgebra.inclusion (partialOrder_le_normalization A B)).toRingHom))
    (hz : algebraMap k[X] (partialOrder A B) X ∈ P) :
    (LocalSubring.ofPrime (partialOrder A B).toSubring P).toSubring =
      (LocalSubring.ofPrime B.toSubring Q).toSubring := by
  obtain ⟨u,hu,hclear⟩ := exists_local_conductor A B
  let C := partialOrder A B
  have hcop := hu.map (algebraMap k[X] C)
  have hunit : algebraMap k[X] C u ∉ P := Ideal.IsPrime.notMem_of_isCoprime_of_mem hcop hz
  exact stalk_eq_of_clearing (A := (partialOrder A B).toSubring) (B := B.toSubring) (partialOrder_le_normalization A B) Q P hover
    (fun b hb => ⟨algebraMap k[X] C u,hunit,hclear b hb⟩)

/-- The partially normalized order has normal local rings at all maximal
ideals over the marked fibre. -/
theorem partialOrder_normal_over_seed (A B : Subalgebra k[X] K)
    [FaithfulSMul k[X] A] [IsFractionRing A K] [Algebra.IsAlgebraic k[X] A]
    [Module.Finite k[X] B] [IsIntegrallyClosed B]
    (M : MaximalSpectrum (partialOrder A B))
    (hz : algebraMap k[X] (partialOrder A B) X ∈ M.asIdeal) :
    IsIntegrallyClosed (LocalSubring.ofPrime (partialOrder A B).toSubring M.asIdeal).toSubring := by
  let C := partialOrder A B
  let inc := Subalgebra.inclusion (partialOrder_le_normalization A B)
  let : Algebra C B := inc.toRingHom.toAlgebra
  let : IsScalarTower k[X] C B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra.IsIntegral C B := Algebra.IsIntegral.tower_top (R := k[X])
  let : FaithfulSMul C B := (faithfulSMul_iff_algebraMap_injective C B).mpr
    (Subalgebra.inclusion_injective (partialOrder_le_normalization A B))
  obtain ⟨Q,hQ,hQM⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) M.asIdeal
  rw [partialOrder_stalk_over_seed A B Q M.asIdeal (Q.over_def M.asIdeal) hz]
  let : IsIntegrallyClosed B.toSubring := (inferInstance : IsIntegrallyClosed B)
  let Q' : Ideal B.toSubring := Q
  let : Q'.IsPrime := (inferInstance : Q.IsPrime)
  let : IsLocalization.AtPrime (LocalSubring.ofPrime B.toSubring Q').toSubring Q' :=
    IsLocalization.isLocalization_of_algEquiv Q'.primeCompl (LocalSubring.ofPrimeEquiv B.toSubring Q')
  exact isIntegrallyClosed_of_isLocalization (R := B.toSubring) (LocalSubring.ofPrime B.toSubring Q').toSubring Q'.primeCompl
    Q'.primeCompl_le_nonZeroDivisors

/-- Above the marked fibre the local ring is the actual valuation ring of
the smooth normalized curve at that branch. -/
theorem partialOrder_dvr_over_seed (A B : Subalgebra k[X] K)
    [FaithfulSMul k[X] A] [IsFractionRing A K] [Algebra.IsAlgebraic k[X] A]
    [Module.Finite k[X] B] [IsDedekindDomain B] (Q : Ideal B) [Q.IsPrime] (hQ : Q ≠ ⊥)
    (P : Ideal (partialOrder A B)) [P.IsPrime]
    (hover : P = Q.comap ((Subalgebra.inclusion (partialOrder_le_normalization A B)).toRingHom))
    (hz : algebraMap k[X] (partialOrder A B) X ∈ P) :
    IsDiscreteValuationRing (LocalSubring.ofPrime (partialOrder A B).toSubring P).toSubring := by
  rw [partialOrder_stalk_over_seed A B Q P hover hz]
  let : IsDedekindDomain B.toSubring := (inferInstance : IsDedekindDomain B)
  let Q' : Ideal B.toSubring := Q
  let : Q'.IsPrime := (inferInstance : Q.IsPrime)
  let : IsLocalization.AtPrime (LocalSubring.ofPrime B.toSubring Q').toSubring Q' :=
    IsLocalization.isLocalization_of_algEquiv Q'.primeCompl (LocalSubring.ofPrimeEquiv B.toSubring Q')
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B.toSubring hQ _

/-- Finiteness for the actual normalization of a curve over a perfect field,
including the purely inseparable fraction-field extensions used for the nonnormal curve. -/
theorem finite_partial_integralClosure (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [Algebra (RatFunc k) K] [IsScalarTower k[X] (RatFunc k) K]
    [FiniteDimensional (RatFunc k) K] (A : Subalgebra k[X] K) :
    Module.Finite k[X] (partialOrder A (integralClosure k[X] K)) := by
  let : Module.Finite k[X] (integralClosure k[X] K) :=
    AffinePerfection.finite_integralClosure_of_finite_frobenius (K := RatFunc k) p
      (AffinePerfection.finite_over_frobenius_range k k[X] p)
  exact finite_partialOrder _ _

/-- An order already normal on the marked fibre is unchanged by this
partial normalization. -/
theorem partialOrder_le_of_normal_stalks (A : Subalgebra k[X] K) [IsFractionRing A K]
    (hnormal : ∀ M : MaximalSpectrum A, algebraMap k[X] A X ∈ M.asIdeal →
      IsIntegrallyClosed (LocalSubring.ofPrime A.toSubring M.asIdeal).toSubring) :
    partialOrder A (integralClosure k[X] K) ≤ A := by
  let : IsFractionRing A.toSubring K := (inferInstance : IsFractionRing A K)
  rintro x ⟨hint,n,hn⟩
  apply (DVRBase.mem_iff_mem_maximal_localizations A.toSubring x).mpr
  intro M
  rw [← ofPrime_eq_localization_ofField]
  by_cases hz : algebraMap k[X] A X ∈ M.asIdeal
  · let T := (LocalSubring.ofPrime A.toSubring M.asIdeal).toSubring
    let : IsFractionRing T K := isFractionRing_of_subring_le A.toSubring T (LocalSubring.le_ofPrime ..)
    let : Algebra k[X] T := ((algebraMap A.toSubring T).comp (algebraMap k[X] A)).toAlgebra
    let : IsScalarTower k[X] T K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have ht : IsIntegral T x := IsIntegral.tower_top (R := k[X]) hint
    obtain ⟨y,he⟩ := (isIntegrallyClosed_iff K).mp (hnormal M hz) ht
    exact he ▸ y.property
  · exact (mem_stalk_iff A.toSubring M.asIdeal).mpr
      ⟨(algebraMap k[X] A X)^n,M.asIdeal.primeCompl.pow_mem hz n,hn⟩

/-- Contraction of the raw cover and saturation of the old marked order
imply contraction of the partially normalized cover in the old field. -/
theorem partialOrder_contracts {E : Type*} [Field E] [Algebra k[X] E] (ι : K →ₐ[k[X]] E)
    (A : Subalgebra k[X] K) (R : Subalgebra k[X] E)
    (hraw : ∀ x : K, ι x ∈ R → x ∈ A)
    (hold : partialOrder A (integralClosure k[X] K) ≤ A)
    {x : K} (hx : ι x ∈ partialOrder R (integralClosure k[X] E)) : x ∈ A := by
  obtain ⟨hint,n,hn⟩ := hx
  apply hold
  refine ⟨(isIntegral_algHom_iff ι ι.injective).mp hint, n, hraw _ ?_⟩
  simpa only [map_mul,map_pow,AlgHom.commutes] using hn

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

import HereditaryAtomicity.PrimeCounterexample.NonnormalRawCoverSheets
import HereditaryAtomicity.PrimeCounterexample.NonnormalTangentRecovery

/-! # Geometric points of a finite normalization inside a marked union stalk -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain

/-- Pointwise Frobenius return lifts a marked maximal ideal of any subring
to the integral union. The lift contracts to exactly the original ideal. -/
theorem exists_prime_over_returned_subring {Ω : Type*} [Field Ω] (p : ℕ) [Fact p.Prime]
    (S D : Subring Ω) (h : S ≤ D) (returns : ∀ x : D, ∃ n : ℕ, (x : Ω)^(p^n) ∈ S)
    (P : MaximalSpectrum S) :
    ∃ Q : MaximalSpectrum D, P.asIdeal = Q.asIdeal.comap (Subring.inclusion h) := by
  let : Algebra S D := (Subring.inclusion h).toAlgebra
  let : FaithfulSMul S D := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subring.inclusion_injective _)
  have : Algebra.IsIntegral S D := ⟨fun x => by
    obtain ⟨n,hn⟩ := returns x
    have eq : x^(p^n) = algebraMap S D ⟨(x : Ω)^(p^n),hn⟩ := Subtype.ext rfl
    apply IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos n)
    rw [eq]
    exact isIntegral_algebraMap⟩
  obtain ⟨q,hq,hqp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := D) P.asIdeal
  exact ⟨⟨q,hq⟩,q.over_def P.asIdeal⟩

/-- A marked finite-stage stalk maps to the union stalk at any prime
contracting to its center, by the same affine denominators. -/
theorem stalk_le_stalk_comap {Ω : Type*} [Field Ω] (A D : Subring Ω) (h : A ≤ D)
    (Q : Ideal D) [Q.IsPrime] :
    (LocalSubring.ofPrime A (Q.comap (Subring.inclusion h))).toSubring ≤
      (LocalSubring.ofPrime D Q).toSubring := by
  intro x hx
  obtain ⟨s,hs,hsx⟩ := (mem_stalk_iff A _).mp hx
  exact (mem_stalk_iff D Q).mpr ⟨Subring.inclusion h s,hs,h hsx⟩

/-- The geometric point is constructed by taking the true center of the
union prime on the normalized old stage. The marked nonzero function forces
this center to be closed. The finite residue extension embeds in the chosen
algebraic closure. -/
theorem geometric_point_at_chain_prime {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (D : Subring Ω) (Q : Ideal D) [Q.IsPrime]
    (A : Subalgebra k Ω) [IsDedekindDomain A] [Algebra.FiniteType k A]
    (hreg : A.toSubring ≤ (LocalSubring.ofPrime D Q).toSubring)
    (z : D) (hz : z ∈ Q) (hnz : z ≠ 0) (hA : (z : Ω) ∈ A) :
    ∃ β : A →ₐ[k] AlgebraicClosure k, ∀ b : A,
      β b = 0 ↔ (⟨(b : Ω),hreg b.property⟩ : (LocalSubring.ofPrime D Q).toSubring) ∈
        IsLocalRing.maximalIdeal _ := by
  let T := (LocalSubring.ofPrime D Q).toSubring
  let f : A →+* T := (Subring.inclusion hreg : A.toSubring →+* T)
  let q : Ideal A := (IsLocalRing.maximalIdeal T).comap f
  let a : A := ⟨z,hA⟩
  have ha : a ∈ q := (IsLocalization.AtPrime.to_map_mem_maximal_iff T Q z).mpr hz
  have hne : q ≠ ⊥ := by
    intro heq
    rw [heq,Ideal.mem_bot] at ha
    exact hnz (Subtype.ext (congrArg A.val ha))
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have : q.IsMaximal := Ideal.IsPrime.isMaximal (inferInstance : q.IsPrime) hne
  let : Field (A ⧸ q) := Ideal.Quotient.field q
  let : Module.IsTorsionFree k (A ⧸ q) := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (algebraMap k (A ⧸ q)).injective
  let : Module.Finite k (A ⧸ q) := finite_of_finite_type_of_isJacobsonRing k _
  let : Algebra.IsAlgebraic k (A ⧸ q) := Algebra.IsAlgebraic.of_finite k (A ⧸ q)
  let j := IsAlgClosed.lift (R := k) (S := A ⧸ q) (M := AlgebraicClosure k)
  let β := j.comp (Ideal.Quotient.mkₐ k q)
  exact ⟨β,fun b => (map_eq_zero_iff j j.injective).trans Ideal.Quotient.eq_zero_iff_mem⟩

/-- On functions already belonging to the raw union, the normalized
geometric point vanishes exactly on the original union prime. -/
theorem center_iff_mem {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (D : Subring Ω) (Q : Ideal D) [Q.IsPrime] (A : Subalgebra k Ω)
    (hreg : A.toSubring ≤ (LocalSubring.ofPrime D Q).toSubring)
    (β : A →ₐ[k] AlgebraicClosure k) (center : ∀ b : A, β b=0 ↔
      (⟨(b : Ω),hreg b.property⟩ : (LocalSubring.ofPrime D Q).toSubring) ∈ IsLocalRing.maximalIdeal _)
    (a : A) (d : D) (h : (a : Ω) = (d : Ω)) : β a=0 ↔ d ∈ Q := by
  rw [center]
  have e : (⟨(a : Ω),hreg a.property⟩ : (LocalSubring.ofPrime D Q).toSubring) =
      algebraMap D (LocalSubring.ofPrime D Q).toSubring d := Subtype.ext h
  rw [e]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

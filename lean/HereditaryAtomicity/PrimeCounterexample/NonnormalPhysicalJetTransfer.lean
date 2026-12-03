import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalJetSource
import HereditaryAtomicity.PrimeCounterexample.CurveStagePoints

/-! # The weighted pure coordinate on the actual postpure arithmetic normalization -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation
open scoped Polynomial

theorem exists_geometric_point_at_seed {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra k[X] A] [Algebra.IsIntegral k[X] A] [FaithfulSMul k[X] A] [Algebra.FiniteType k A] :
    ∃ β : A →ₐ[k] AlgebraicClosure k, β (algebraMap k[X] A X)=0 := by
  let P := RingHom.ker (evalRingHom (0:k))
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective (evalRingHom (0:k)) (fun c => ⟨C c,eval_C⟩)
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := A) P
  have hz : algebraMap k[X] A X∈Q := by
    change X ∈ Q.under k[X]
    rw [← Q.over_def P]
    exact Polynomial.eval_X
  let : Field (A ⧸ Q) := Ideal.Quotient.field Q
  let : Module.Finite k (A ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k _
  let : Module.IsTorsionFree k (A ⧸ Q) := Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap k _).injective
  let : Algebra.IsAlgebraic k (A ⧸ Q) := Algebra.IsAlgebraic.of_finite k (A ⧸ Q)
  let f := IsAlgClosed.lift (R := k) (S := A ⧸ Q) (M := AlgebraicClosure k)
  exact ⟨f.comp (Ideal.Quotient.mkₐ k Q),(map_eq_zero_iff f f.injective).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hz)⟩

/-- Every marked point of the new intrinsic arithmetic normalization
sees the weighted pure coordinate as a noncritical function. The old raw
certificate is exactly simultaneous primality and unithood; the two
field models share the literal seed and the specified weighted power. -/
theorem noncritical_on_physical_pure_normalization {k K K' Ω : Type*} [Field k] [PerfectField k]
    [Field K] [Field K'] [Field Ω] [Algebra k Ω] [Algebra k[X] Ω] [IsScalarTower k k[X] Ω]
    [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K]
    [Algebra k K'] [Algebra k[X] K'] [IsScalarTower k k[X] K']
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p] [PerfectRing Ω p]
    (F : IntermediateField k Ω) [Algebra.Smooth k (normalizedInField F)] (d : ℕ) (hc : ∀ c : k,c^(p^d)=c)
    (j : K →ₐ[k[X]] Ω) (j' : K' →ₐ[k[X]] Ω)
    (maps : ∀ a, j a∈F) (onto : ∀ x∈F, ∃ a,j a=x)
    (maps' : ∀ a, j' a∈F.comap (constantFixingFrobenius p d hc))
    (onto' : ∀ x∈F.comap (constantFixingFrobenius p d hc), ∃ a,j' a=x)
    (O : Subalgebra k[X] K) [Module.Finite k[X] O] [IsFractionRing O K]
    [IsDedekindDomain (integralClosure k[X] K)] (seedNZ : algebraMap k[X] K X≠0)
    (good : ∀ M : MaximalSpectrum O, algebraMap k[X] O X∈M.asIdeal →
      IsIntegrallyClosed (LocalSubring.ofPrime O.toSubring M.asIdeal).toSubring)
    (w b : O) (jets : ∀ (P : Ideal O) [P.IsMaximal], algebraMap k[X] O X∈P →
      Prime (algebraMap O (Localization.AtPrime P) w) ∧ IsUnit (algebraMap O (Localization.AtPrime P) b))
    (U : integralClosure k[X] K') (weighted : (j' (U:K'))^(p^d)=(j (b:K))^(p^d)*j (w:K))
    (β : integralClosure k[X] K' →ₐ[k] AlgebraicClosure k) (hβ : β (algebraMap k[X] _ X)=0) :
    ¬ CriticalAt β U := by
  let F' := F.comap (constantFixingFrobenius p d hc)
  let e := normalizedFieldModel j F maps onto
  let e' := normalizedFieldModel j' F' maps' onto'
  let A := integralClosure k[X] K
  let A' := integralClosure k[X] K'
  let i : O≤A := fun a ha => (Algebra.IsIntegral.isIntegral (⟨a,ha⟩ : O)).map O.val
  let z := e (algebraMap k[X] A X)
  let Z := e' (algebraMap k[X] A' X)
  let α := β.comp e'.symm.toAlgHom
  have hZ : (Z:Ω)=(z:Ω) := (j'.commutes X).trans (j.commutes X).symm
  have hz : α Z=0 := by simpa only [α,Z,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply] using hβ
  have h := pure_slot_noncritical_over_literal_seed p F d hc (e (Subalgebra.inclusion i w))
    (e (Subalgebra.inclusion i b)) z (e' U) Z hZ weighted
    (physical_marked_jet_on_model j F maps onto O seedNZ good w b jets) α hz
  let : Algebra.Smooth k (normalizedInField F') := smooth_pure_normalization p F d hc
  have h' := CurveSchedule.noncritical_transfer e'.symm α (e' U) h
  have eq : α.comp e'.toAlgHom=β := by ext a; exact congrArg β (e'.symm_apply_apply a)
  simpa only [AlgEquiv.symm_symm,eq,AlgEquiv.symm_apply_apply] using h'

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

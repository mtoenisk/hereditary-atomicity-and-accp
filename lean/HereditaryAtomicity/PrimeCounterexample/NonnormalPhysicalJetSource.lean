import HereditaryAtomicity.PrimeCounterexample.NonnormalChainStalkNormalization
import HereditaryAtomicity.PrimeCounterexample.NonnormalMarkedJetTransfer

/-! # Geometric jet data from the uniformizers of a physical raw order -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial

local instance kerPrime {A κ : Type*} [CommRing A] [Field κ] (f : A →+* κ) :
    (RingHom.ker f).IsPrime := RingHom.ker_isPrime f

/-- A pointed affine isomorphism preserves the nonzero class in the
cotangent space of the point. -/
theorem notMem_ker_sq_of_equiv {A B κ : Type*} [CommRing A] [CommRing B] [Field κ]
    (e : A ≃+* B) (φ : B →+* κ) (w : A) (h : w ∉ (RingHom.ker (φ.comp e.toRingHom))^2) :
    e w ∉ (RingHom.ker φ)^2 := by
  intro hm
  have h' := Ideal.mem_map_of_mem e.symm.toRingHom hm
  rw [Ideal.map_pow,show (RingHom.ker φ).map e.symm.toRingHom=(RingHom.ker φ).comap e.toRingHom from
    Ideal.map_symm e,RingHom.comap_ker] at h'
  change e.symm (e w) ∈ _ at h'
  exact h (e.symm_apply_apply w ▸ h')

/-- Simultaneous local primes and units on the old raw order determine
the first-order data on every marked geometric point of its normalization. -/
theorem physical_marked_jet_on_model {k K Ω : Type*} [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K]
    [Algebra k Ω] [Algebra k[X] Ω] [IsScalarTower k k[X] Ω]
    (j : K →ₐ[k[X]] Ω) (F : IntermediateField k Ω) (maps : ∀ a, j a∈F) (onto : ∀ x∈F, ∃ a,j a=x)
    (O : Subalgebra k[X] K) [Module.Finite k[X] O] [IsFractionRing O K]
    [IsDedekindDomain (integralClosure k[X] K)] (seedNZ : algebraMap k[X] K X≠0)
    (good : ∀ M : MaximalSpectrum O, algebraMap k[X] O X ∈ M.asIdeal →
      IsIntegrallyClosed (LocalSubring.ofPrime O.toSubring M.asIdeal).toSubring)
    (w b : O) (jets : ∀ (P : Ideal O) [P.IsMaximal], algebraMap k[X] O X∈P →
      Prime (algebraMap O (Localization.AtPrime P) w) ∧ IsUnit (algebraMap O (Localization.AtPrime P) b)) :
    let A := integralClosure k[X] K
    let i : O ≤ A := fun a ha => (Algebra.IsIntegral.isIntegral (⟨a,ha⟩ : O)).map O.val
    let e := normalizedFieldModel j F maps onto
    ∀ α : normalizedInField F →ₐ[k] AlgebraicClosure k, α (e (algebraMap k[X] A X))=0 →
      α (e (Subalgebra.inclusion i w))=0 ∧ α (e (Subalgebra.inclusion i b))≠0 ∧
      e (Subalgebra.inclusion i w) ∉ (RingHom.ker α.toRingHom)^2 := by
  intro A i e α hzero
  let φ := α.comp e.toAlgHom
  let Q := RingHom.ker φ.toRingHom
  let P := Q.comap (Subalgebra.inclusion i).toRingHom
  have zP : algebraMap k[X] O X ∈ P := hzero
  have zQ : algebraMap k[X] A X ∈ Q := hzero
  have nz (J : Ideal O) (hJ : algebraMap k[X] O X∈J) : J≠⊥ := by
    intro he
    rw [he,Ideal.mem_bot] at hJ
    exact seedNZ (congrArg Subtype.val hJ)
  have nzQ : Q≠⊥ := by
    intro he
    rw [he,Ideal.mem_bot] at zQ
    exact seedNZ (congrArg Subtype.val zQ)
  let : Ring.DimensionLEOne O := Ring.DimensionLEOne.of_isIntegral k[X] O
  let : P.IsMaximal := Ideal.IsPrime.isMaximal (inferInstance : P.IsPrime) (nz P zP)
  let : IsDiscreteValuationRing (Localization.AtPrime Q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A nzQ _
  have reg : A.toSubring ≤ (LocalSubring.ofPrime O.toSubring P).toSubring := by
    intro a ha
    let T := (LocalSubring.ofPrime O.toSubring P).toSubring
    let : IsFractionRing O.toSubring K := (inferInstance : IsFractionRing O K)
    let : IsFractionRing T K := isFractionRing_of_subring_le O.toSubring T (LocalSubring.le_ofPrime ..)
    let : Algebra k[X] T := ((algebraMap O.toSubring T).comp (algebraMap k[X] O)).toAlgebra
    let : IsScalarTower k[X] T K := .of_algebraMap_eq fun _ => rfl
    obtain ⟨v,hv⟩ := (isIntegrallyClosed_iff K).mp (good ⟨P,inferInstance⟩ zP)
      (show IsIntegral T a from (show IsIntegral k[X] a from ha).tower_top)
    exact hv ▸ v.property
  obtain ⟨hw,hb,hs⟩ := geometric_jet_of_marked_stalk O.toSubring A.toSubring i φ.toRingHom P rfl reg w b
    (jets P zP).1 (jets P zP).2
  exact ⟨hw,hb,notMem_ker_sq_of_equiv e.toRingEquiv α.toRingHom _ hs⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

import HereditaryAtomicity.PrimeCounterexample.InterleavedOrdinaryEvaluation
import HereditaryAtomicity.PrimeCounterexample.InterleavedAffineCoordinate
import HereditaryAtomicity.PrimeCounterexample.NonnormalChainStalkNormalization

/-! # The two signed presentations in one affine normalization and fraction field -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation
open scoped Polynomial TensorProduct

variable {A B E : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Field E] [Algebra A E] [Algebra B E] [IsScalarTower A B E]

local notation "π" => algebraMap A B

/-- The scalar extension of the raw ordinary presentation evaluates at exactly
the coordinates of the normalized signed presentation. -/
structure SignedFieldModel (e w : A) (F : A[X]) (m n : ℕ) (x y : E) where
  signed : Ring (π e) (π w) (F.map π) m n →ₐ[B] E
  raw : Ring e w F m n →ₐ[A] E
  dedekind : IsDedekindDomain (Ring (π e) (π w) (F.map π) m n)
  fraction : letI := signed.toRingHom.toAlgebra
             IsFractionRing (Ring (π e) (π w) (F.map π) m n) E
  baseTower : letI := signed.toRingHom.toAlgebra
              IsScalarTower B (Ring (π e) (π w) (F.map π) m n) E
  signedX : signed (endpoint (π e) (π w) (F.map π) m n)=x
  signedY : signed (ratio (π e) (π w) (F.map π) m n)=y
  rawX : raw (endpoint e w F m n)=x
  rawY : raw (ratio e w F m n)=y

/-- Affine normalization, both embeddings and the fraction field are
preserved when the parameters are identified through their actual coefficients. -/
def signedFieldModelOfNormalization {R : Type*} [CommRing R] [Algebra R E] [Algebra R B]
    [IsScalarTower R B E] [IsDedekindDomain (integralClosure R E)] [IsFractionRing (integralClosure R E) E]
    (V : Subalgebra B E) (hV : V.restrictScalars R=integralClosure R E)
    (e w : A) (F : A[X]) (m n : ℕ) (e' w' : B) (F' : B[X])
    (he : e'=π e) (hw : w'=π w) (hF : F'=F.map π)
    (φ : Ring e' w' F' m n ≃ₐ[B] V) :
    SignedFieldModel (B := B) e w F m n (φ (endpoint e' w' F' m n):E) (φ (ratio e' w' F' m n):E) := by
  subst e' w' F'
  let D := Ring (π e) (π w) (F.map π) m n
  let j : D →ₐ[B] E := V.val.comp φ.toAlgHom
  let eq : V.toSubring=(integralClosure R E).toSubring := congrArg Subalgebra.toSubring hV
  let η : D ≃+* integralClosure R E := φ.toRingEquiv.trans (RingEquiv.subringCongr eq)
  let : Algebra D E := j.toRingHom.toAlgebra
  let : IsDomain D := MulEquiv.isDomain _ η.toMulEquiv
  let : IsFractionRing D E := IsFractionRing.of_ringEquiv_left η (fun _ => rfl)
  let : IsNoetherianRing D := isNoetherianRing_of_ringEquiv _ η.symm
  let : Ring.DimensionLEOne D := Ring.DimensionLEOne.of_ringEquiv η
  let : IsIntegrallyClosed D := IsIntegrallyClosed.of_equiv η.symm
  have ded : IsDedekindDomain D := (isDedekindDomain_iff D E).mpr
    ⟨inferInstance,inferInstance,inferInstance,(isIntegrallyClosed_iff E).mp inferInstance⟩
  let β := baseChangeEquiv B e w F m n
  let raw := ((j.comp β.toAlgHom).restrictScalars A).comp Algebra.TensorProduct.includeRight
  refine ⟨j,raw,ded,inferInstance,IsScalarTower.of_algebraMap_eq (fun a => (j.commutes a).symm),rfl,rfl,?_,?_⟩
  · change j (β (1 ⊗ₜ[A] endpoint e w F m n))=_
    rw [baseChangeEquiv_endpoint]
    rfl
  · change j (β (1 ⊗ₜ[A] ratio e w F m n))=_
    rw [baseChangeEquiv_ratio]
    rfl

omit [IsScalarTower A B E] in
/-- The moving polynomial action inherited by the ordinary quotient is the
one selected by its normalized chart embedding. -/
theorem SignedFieldModel.movingTower {k : Type*} [Field k] [Algebra k[X] B] [Algebra k[X] E]
    [IsScalarTower k[X] B E] {e w : A} {F : A[X]} {m n : ℕ} {x y : E}
    (M : SignedFieldModel (B := B) e w F m n x y) :
    letI := M.signed.toRingHom.toAlgebra
    IsScalarTower k[X] (Ring (π e) (π w) (F.map π) m n) E := by
  let := M.signed.toRingHom.toAlgebra
  constructor
  intro f d z
  rw [← algebraMap_smul B f d, ← algebraMap_smul B f (d • z)]
  exact M.baseTower.smul_assoc _ _ _

/-- The finite normalization over the fixed polynomial seed is Dedekind
also when the finite field extension has a purely inseparable part. -/
theorem finiteSeedNormalization (p : ℕ) [Fact p.Prime] (L : Type*) [Field L]
    [Algebra (ZMod p)[X] L] [Algebra (RatFunc (ZMod p)) L]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) L] [FiniteDimensional (RatFunc (ZMod p)) L] :
    IsDedekindDomain (integralClosure (ZMod p)[X] L) ∧ IsFractionRing (integralClosure (ZMod p)[X] L) L := by
  let R := (ZMod p)[X]
  let N := integralClosure R L
  let : Module.Finite R N := AffinePerfection.finite_integralClosure_of_finite_frobenius
    (K := RatFunc (ZMod p)) p (AffinePerfection.finite_over_frobenius_range (ZMod p) R p)
  let : IsFractionRing N L := integralClosure.isFractionRing_of_finite_extension (RatFunc (ZMod p)) L
  let : IsNoetherianRing N := Algebra.FiniteType.isNoetherianRing R N
  let : Ring.DimensionLEOne N := Ring.DimensionLEOne.of_isIntegral R N
  let : IsIntegrallyClosed N := (isIntegrallyClosed_iff L).mpr fun {_} hi =>
    ⟨⟨_,isIntegral_trans (R := R) _ hi⟩,rfl⟩
  exact ⟨(isDedekindDomain_iff N L).mpr
    ⟨inferInstance,inferInstance,inferInstance,(isIntegrallyClosed_iff L).mp inferInstance⟩,inferInstance⟩

/-- The moving root in the old normalization determines the same action on
the extended fraction field. The new action on the old normalization is
finite and faithful. -/
theorem movingNormalizationActions {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Algebra k[X] K] [IsScalarTower k k[X] K] [Module.Finite k[X] (integralClosure k[X] K)]
    (t : K) (trans : Transcendental k t) {N : ℕ} (hN : 0<N) (pow : t^N=algebraMap k[X] K X) :
    ∃ b : integralClosure k[X] K, (b:K)=t ∧
      letI := (aeval b : k[X] →ₐ[k] (integralClosure k[X] K)).toRingHom.toAlgebra
      letI := (aeval (algebraMap K L t) : k[X] →ₐ[k] L).toRingHom.toAlgebra
      Module.Finite k[X] (integralClosure k[X] K) ∧ FaithfulSMul k[X] (integralClosure k[X] K) ∧
        IsScalarTower k[X] (integralClosure k[X] K) L := by
  obtain ⟨b,hb,fin,inj⟩ := normalization_root_coordinate t trans hN pow
  refine ⟨b,hb,?_⟩
  let B := integralClosure k[X] K
  let g : B →ₐ[k] L := (IsScalarTower.toAlgHom k K L).comp ((integralClosure k[X] K).val.restrictScalars k)
  have val : g b=algebraMap K L t := congrArg (algebraMap K L) hb
  let := (aeval b : k[X] →ₐ[k] B).toRingHom.toAlgebra
  let := (aeval (algebraMap K L t) : k[X] →ₐ[k] L).toRingHom.toAlgebra
  refine ⟨fin,(faithfulSMul_iff_algebraMap_injective k[X] B).mpr inj,IsScalarTower.of_algebraMap_eq (fun f => ?_)⟩
  change aeval (algebraMap K L t) f=g (aeval b f)
  rw [← val,aeval_algHom_apply]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

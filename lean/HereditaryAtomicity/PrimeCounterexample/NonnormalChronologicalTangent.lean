import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalOrdinaryImage
import HereditaryAtomicity.PrimeCounterexample.NonnormalActualOrdinaryJets
import HereditaryAtomicity.PrimeCounterexample.InterleavedPhysicalGeometry

/-! # The terminal ratio is a separating coordinate on the actual marked normalization -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

attribute [local instance] ChronologicalRound.finite
attribute [local irreducible] OrdinaryPresentation.CriticalAt

open Polynomial IntermediateField OrdinaryPresentation
open scoped Polynomial IntermediateField
variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω] [CharP Ω p]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    {S T : PhysicalStage p C Ω} {i : ℕ} {P : PhysicalHistory S i} {H : PhysicalHistory T (i+1)}

/-- Transport a noncritical element directly to a prescribed point and
coordinate on an isomorphic affine model. -/
theorem noncritical_of_equiv_coordinate {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FormallySmooth k A] (φ : A ≃ₐ[k] B)
    (β : B →ₐ[k] AlgebraicClosure k) (u : A) (y : B) (hy : φ u=y)
    (hu : ¬CriticalAt (β.comp φ.toAlgHom) u) : ¬CriticalAt β y := by
  have h := CurveSchedule.noncritical_transfer φ (β.comp φ.toAlgHom) u hu
  have e : (β.comp φ.toAlgHom).comp φ.symm.toAlgHom=β := by
    ext t
    exact congrArg β (φ.apply_symm_apply t)
  rwa [e,hy] at h

private theorem signed_ratio_of_linear_slot {k A V : Type*} [Field k] [CommRing A] [CommRing V]
    [Algebra k A] [Algebra k V] [Algebra A V] [IsScalarTower k A V] [Algebra.FormallySmooth k A]
    (p : ℕ) [CharP A p] (z e U : A) (G F : A[X]) (m n : ℕ) (hf : F=G+Polynomial.C U*X^1)
    (hc : ∀ j,∃ a:A,G.coeff j=a^p) (he : ∃ t:A,e=t^p)
    (mark : ∀ α : A →ₐ[k] AlgebraicClosure k,α z=0 → ¬CriticalAt α U)
    [Algebra.FormallySmooth k (Ring e 0 F m n)] (J : Ring e 0 F m n ≃ₐ[A] V)
    (β : V →ₐ[k] AlgebraicClosure k) (y : V) (hy : J (ratio e 0 F m n)=y)
    (hz : β (algebraMap A V z)=0) (hβ : β y≠0) : ¬CriticalAt β y := by
  subst y
  subst F
  exact ordinary_noncritical_in_chosen_model p z e U G m n 1 hc he mark J _ rfl β hz hβ

omit [Algebra (ZMod p) C] in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem ChronologicalRound.noncritical_at_marked_ratio (s : ChronologicalRound i S T P H)
    (y : integralClosure (ZMod p)[X] s.ordinary.fields.arithmetic) (hy : ((y:s.ordinary.fields.arithmetic):Ω)=((s.y:s.ordinary.fields.arithmetic):Ω))
    (β : integralClosure (ZMod p)[X] s.ordinary.fields.arithmetic →ₐ[(ZMod p)] AlgebraicClosure (ZMod p))
    (marked : β (algebraMap (ZMod p)[X] _ X)=0) (unit : β y≠0) : ¬CriticalAt β y := by
  let K := s.before.fields.arithmetic
  let L := s.ordinary.fields.arithmetic
  let A := integralClosure (ZMod p)[X] K
  let B := integralClosure (ZMod p)[X] L
  let V := s.chart.ring
  let m := s.protectedChoice.choice.m
  let n := s.protectedChoice.choice.n
  let F := s.chart.polynomial
  let : IsScalarTower (ZMod p) (ZMod p)[X] K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let canonical : Algebra (ZMod p) A := inferInstance
  have oldSmooth : @Algebra.Smooth (ZMod p) _ A _ canonical := (physical_normalization_geometry s.before).2.2.1
  let scalars : Algebra (ZMod p) A := ((algebraMap (ZMod p)[X] A).comp (algebraMap (ZMod p) (ZMod p)[X])).toAlgebra
  have : Algebra.Smooth (ZMod p) A := (Subsingleton.elim canonical scalars) ▸ oldSmooth
  let : Algebra A V := s.chart.ring.algebra
  let : Algebra (ZMod p) V := ((algebraMap A V).comp (algebraMap (ZMod p) A)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := ZMod p) (S := A) (A := V) fun _ => rfl
  let target := s.chartEquivNormal.trans (physicalNormalEquiv L).symm.toRingEquiv
  let φ : V ≃ₐ[(ZMod p)] B := AlgEquiv.ofRingEquiv (f := target) fun c =>
    DFunLike.congr_fun (Subsingleton.elim (target.toRingHom.comp (algebraMap (ZMod p) V)) (algebraMap (ZMod p) B)) c
  let J := s.chart.signed
  let u := J (ratio s.chart.old 0 F m n)
  let z : A := algebraMap (ZMod p)[X] A X
  have hval (a : V) : ((φ a:L):Ω)=((a:K⟮((s.y:L):Ω)⟯):Ω) :=
    (congrArg Subtype.val ((physicalNormalEquiv L).apply_symm_apply _)).trans (s.chartEquivNormal_val a)
  have hratio : φ u=y := Subtype.ext (Subtype.ext ((hval u).trans (s.chart.ratio.trans hy.symm)))
  have hseed : φ (algebraMap A V z)=algebraMap (ZMod p)[X] B X := by
    apply Subtype.ext
    apply Subtype.ext
    refine (hval _).trans ?_
    exact (IsScalarTower.algebraMap_apply (ZMod p)[X] K Ω X).symm.trans (IsScalarTower.algebraMap_apply (ZMod p)[X] L Ω X)
  let a : V →ₐ[(ZMod p)] AlgebraicClosure (ZMod p) := β.comp φ.toAlgHom
  have : CharP A p := charP_of_injective_algebraMap (algebraMap (ZMod p) A).injective p
  have hn : ¬CriticalAt a u := by
    obtain ⟨G,hG,hcoeff⟩ := s.chart.correction
    have hF : F=G+Polynomial.C s.chart.separating*X^1 := by simpa only [pow_one] using hG
    let : Algebra.Smooth (ZMod p) (Ring s.chart.old 0 F m n) := s.chart.smooth
    have hmarked : a (algebraMap A V z)=0 := (congrArg β hseed).trans marked
    have hunit : a u ≠ 0 := fun h => unit ((congrArg β hratio).symm.trans h)
    have pure : ∀ α : A →ₐ[(ZMod p)] AlgebraicClosure (ZMod p), α z=0 → ¬CriticalAt α s.chart.separating :=
      s.chart.pure_slot
    let baseSmooth : Algebra.FormallySmooth (ZMod p) A := inferInstance
    let signedSmooth : Algebra.FormallySmooth (ZMod p) (Ring s.chart.old 0 F m n) := inferInstance
    have result := @signed_ratio_of_linear_slot (ZMod p) A V _ _ _ scalars
      (inferInstance : Algebra (ZMod p) V) (inferInstance : Algebra A V)
      (IsScalarTower.of_algebraMap_eq (R := ZMod p) (S := A) (A := V) (fun _ => rfl))
      baseSmooth p (inferInstance : CharP A p) z s.chart.old s.chart.separating G F m n hF hcoeff
      s.chart.old_power pure signedSmooth J a u rfl hmarked hunit
    exact result
  let : Algebra.Smooth (ZMod p) (Ring s.chart.old 0 F m n) := s.chart.smooth
  let : Algebra.Smooth (ZMod p) V := Algebra.Smooth.of_equiv (J.restrictScalars (ZMod p))
  exact noncritical_of_equiv_coordinate φ β u y hratio hn

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

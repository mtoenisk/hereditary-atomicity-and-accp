import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryPhysical

/-! # The rational pole on an affine order in the scheduled union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial
open scoped Polynomial RatFunc WithZero

/-- Transport the valuation and its cancellation law along the actual
coordinate equivalence of the affine orders. -/
def InterleavedBlockReturn.PoleData.ofEquiv {k A B : Type*} [Field k]
    [CommRing A] [IsDomain A] [Algebra k A] [CommRing B] [IsDomain B] [Algebra k B]
    (e : B ≃ₐ[k] A) (P : InterleavedBlockReturn.PoleData k A) : InterleavedBlockReturn.PoleData k B := by
  let F : FractionRing B ≃+* FractionRing A := IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv
  let w := P.v.comap F.toRingHom
  have eval (b : B) : w (algebraMap B (FractionRing B) b)=P.v (algebraMap A (FractionRing A) (e b)) :=
    congrArg P.v (IsFractionRing.ringEquivOfRingEquiv_algebraMap e.toRingEquiv b)
  refine ⟨w,fun b hb => (eval b).symm ▸ P.nonnegative (e b) ((map_ne_zero_iff _ e.injective).mpr hb),?_,?_⟩
  · intro x y hy h
    rw [eval,eval] at h
    have hy' : algebraMap A (FractionRing A) (e y)≠0 := by
      have yn : y≠0 := fun h => hy (h ▸ map_zero _)
      exact (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr ((map_ne_zero_iff _ e.injective).mpr yn)
    obtain ⟨c,hc⟩ := P.cancel (e x) (e y) hy' h
    refine ⟨c,?_⟩
    rwa [eval,eval,map_sub,map_mul,e.commutes]
  · intro x hn
    rw [eval]
    apply P.positive (e x)
    rintro ⟨c,hc⟩
    exact hn ⟨c,e.injective ((e.commutes c).trans hc)⟩

namespace CommonDivisorCover
variable {p : ℕ} [Fact p.Prime] {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [Algebra (ZMod p) Ω]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [CharP Ω p]

/-- The literal affine image used for the first-block projection has
the chosen valuation, nonnegative poles and prime-field residue. -/
def PhysicalStage.ArithmeticBoundary.orderPoleData {S : PhysicalStage p C Ω} (h : S.ArithmeticBoundary) :
    InterleavedBlockReturn.PoleData (ZMod p) S.order := by
  let e := Subalgebra.equivMapOfInjective S.raw (IsScalarTower.toAlgHom (ZMod p)[X] S.fields.arithmetic Ω)
    Subtype.val_injective
  let j : S.order ≃ₐ[ZMod p] S.raw := AlgEquiv.ofRingEquiv (f := e.symm.toRingEquiv) fun c =>
    DFunLike.congr_fun (Subsingleton.elim (e.symm.toRingHom.comp (algebraMap (ZMod p) S.order))
      (algebraMap (ZMod p) S.raw)) c
  exact InterleavedBlockReturn.PoleData.ofEquiv j h.rawPoleData

end CommonDivisorCover
end HereditaryAtomicity.PrimeCounterexample

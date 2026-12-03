import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalSheets
import HereditaryAtomicity.PrimeCounterexample.NonnormalChainStalkGeometry

/-! # Integral inclusions of affine normalization images under a constant extension -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial

/-- Identify a full normalized chart with its literal image in a specified
field. The equivalence preserves every ambient value. -/
def physicalNormalizedChartEquiv {k Ω L : Type*} [Field k] [Field Ω] [Field L]
    [Algebra k[X] Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω] [Algebra k[X] L]
    (F : IntermediateField (RatFunc k) Ω) (j : L →ₐ[k[X]] Ω) (V : Subring L)
    (fieldImage : ∀ w : Ω, (∃ b : L, j b=w) ↔ w ∈ F)
    (normalized : ∀ b : L, b ∈ V ↔ IsIntegral k[X] b) : V ≃+* PhysicalNormalImage F := by
  have image_eq : V.map j.toRingHom=(PhysicalNormalImage F).toSubring := by
    ext w
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact (mem_physicalNormal F).mpr ⟨(fieldImage _).mp ⟨b,rfl⟩,((normalized b).mp hb).map j⟩
    · intro hw
      obtain ⟨hf,hi⟩ := (mem_physicalNormal F).mp hw
      obtain ⟨b,rfl⟩ := (fieldImage w).mpr hf
      exact ⟨b,(normalized b).mpr ((isIntegral_algHom_iff j j.injective).mp hi),rfl⟩
  exact (V.equivMapOfInjective j.toRingHom j.injective).trans (RingEquiv.subringCongr image_eq)

/-- A prolongation on an abstract affine normalization restricts to the
same old point on its literal embedded image. -/
theorem physicalNormal_fixes {k Ω κ : Type*} [Field k] [Field Ω] [Field κ]
    [Algebra k[X] Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω]
    (K L : IntermediateField (RatFunc k) Ω)
    (h : (PhysicalNormalImage K).toSubring ≤ (PhysicalNormalImage L).toSubring)
    (j : integralClosure k[X] K →+* integralClosure k[X] L)
    (ambient : ∀ a : integralClosure k[X] K, ((j a:L):Ω)=((a:K):Ω))
    (g : PhysicalNormalImage K →+* κ) (f : integralClosure k[X] L →+* κ)
    (fix : f.comp j=g.comp (physicalNormalEquiv K).toRingHom) :
    (f.comp (physicalNormalEquiv L).symm.toRingHom).comp (Subring.inclusion h)=g := by
  let e := physicalNormalEquiv K
  let e' := physicalNormalEquiv L
  ext a
  have ha : e'.symm (Subring.inclusion h a)=j (e.symm a) := by
    apply e'.injective
    rw [e'.apply_symm_apply]
    apply Subtype.ext
    exact (congrArg Subtype.val (e.apply_symm_apply a)).symm.trans (ambient (e.symm a)).symm
  change f (e'.symm (Subring.inclusion h a))=g a
  rw [ha]
  exact (DFunLike.congr_fun fix (e.symm a)).trans (congrArg g (e.apply_symm_apply a))

variable {k C Ω : Type*} [Field k] [Field C] [Algebra k C] [Field Ω]
    [Algebra k[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc k) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower k[X] (RatFunc k) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
attribute [local instance] Polynomial.algebra
variable [IsScalarTower k[X] C[X] Ω]
    (K : IntermediateField (RatFunc k) Ω) (L : IntermediateField (RatFunc C) Ω)
    (contains : K.toSubfield≤L.toSubfield)

include contains in
theorem physicalNormal_constant_le : (PhysicalNormalImage K).toSubring≤(PhysicalNormalImage L).toSubring := by
  intro w hw
  obtain ⟨hf,hi⟩ := (mem_physicalNormal _).mp hw
  exact (mem_physicalNormal _).mpr ⟨contains hf,hi.tower_top⟩

theorem physicalNormal_constant_integral [Algebra.IsIntegral k C] :
    (Subring.inclusion (physicalNormal_constant_le K L contains)).IsIntegral :=
  integral_raw_to_union (PhysicalNormalImage K) (PhysicalNormalImage L).toSubring _ fun b =>
    isIntegral_trans (R := k[X]) _ ((mem_physicalNormal L).mp b.property).2

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

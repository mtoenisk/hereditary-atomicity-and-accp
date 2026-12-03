import HereditaryAtomicity.PrimeCounterexample.MixedBalancedGeometricData
import HereditaryAtomicity.PrimeCounterexample.MixedBalancedImage
import HereditaryAtomicity.PrimeCounterexample.MixedBalancedSuccessor
import HereditaryAtomicity.PrimeCounterexample.MixedCommonImage
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSchedule

/-! # Serving an arithmetic repair using only the geometric boundary -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedBalanced
open CharTwoCounterexample BalancedCover MixedPrincipalSize MixedDivisorDegree
open TwoEndpointTower
open scoped TensorProduct
attribute [local instance] FractionRing.liftAlgebra

abbrev StageFractionSeparable (R A : Type) [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] [Algebra R A] [FaithfulSMul R A] : Prop :=
  Algebra.IsSeparable (FractionRing R) (FractionRing A)

variable {ι k Ω U : Type} [Field k] [Field Ω] [Field U] [Algebra Ω U] [IsAlgClosed U] [IsAlgClosed Ω]
    [Finite ι] [Nonempty ι] [Algebra k Ω] [Algebra k U] [IsScalarTower k Ω U]
    [Algebra.IsSeparable k Ω] [Algebra.IsIntegral k Ω]
variable (T : Stage U) [Algebra k T.ring] [IsScalarTower k T.ring U]
local notation "Geo" => MixedCommonImage.Stage Ω T.ring
local notation "fG" => MixedCommonImage.oldMap Ω T.ring

variable [IsIntegrallyClosed (MixedCommonImage.Stage Ω T.ring)]
    [Algebra (Seed ι Ω) (MixedCommonImage.Stage Ω T.ring)]
    [Module.Finite (Seed ι Ω) (MixedCommonImage.Stage Ω T.ring)]
    [FaithfulSMul (Seed ι Ω) (MixedCommonImage.Stage Ω T.ring)]

variable [StageFractionSeparable (Seed ι Ω) (MixedCommonImage.Stage Ω T.ring)]
variable
    [hgeom : IsDomain (Ω ⊗[k] T.ring)]

/-- The full data retained for the actual arithmetic image at one specified
geometric balanced step. The geometry and all arithmetic children refer
to the same presentation and the same auxiliary prime. -/
def GeometricRound (p L : ℕ) (f : T.ring) : Prop :=
  let n := smallExponent p L
  let m := p*L-n
  let C := FactorCover.Ring f m n
  let j := algebraMap T.ring C
  NormalStep (ι := ι) (k := Ω) Geo (fG f) p L ∧
  ∃ (g : C →+* U), Function.Injective g ∧ g.comp j = T.ring.subtype ∧
    let B := Stage.image g (fun b => j (T.endpoint b)) (j T.ratio)
    ∃ h : Preparation T B, (Subring.inclusion h.le).Finite ∧ Children Ω p T B h.le f ∧
      (letI := (Subring.inclusion h.le).toAlgebra
       letI : FaithfulSMul T.ring B.ring := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subring.inclusion_injective h.le)
       Algebra.IsSeparable (FractionRing T.ring) (FractionRing B.ring)) ∧
      (∀ [Algebra k B.ring] [IsScalarTower k B.ring U], IsDomain (Ω ⊗[k] B.ring)) ∧
      let H := MixedCommonImage.Stage Ω B.ring
      letI : Algebra Geo H := (Subalgebra.inclusion (Algebra.adjoin_mono h.le)).toRingHom.toAlgebra
      ∃ e : FactorCover.Ring (fG f) m n ≃ₐ[Geo] H,
        (e (FactorCover.B (fG f) m n) : U) = g (FactorCover.B f m n) ∧
        (e (FactorCover.C (fG f) m n) : U) = g (FactorCover.C f m n)

include k hgeom in
/-- The nonpower is tested in the arithmetic fraction field and the sole
uniqueness hypothesis concerns the geometric place over the original
hyperplane. Every sufficiently large prime serves the request and keeps
the literal arithmetic realization geometrically integral. -/
theorem eventually_geometric_round (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP Ω p]
    [PerfectRing Ω p] (Q : BoundaryFibre (ι := ι) (k := Ω) Geo) (hq : ∀ q, q = Q)
    (f : T.ring) (hf : ∀ a : FractionRing T.ring, a^p ≠ algebraMap T.ring _ f)
    (hbig : 3 ≤ size (ι := ι) (k := Ω) Geo (fG f)) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime → GeometricRound (ι := ι) (k := k) (Ω := Ω) T p L f := by
  let := MixedCommonImage.oldAlgebra Ω T.ring
  let := MixedCommonImage.oldTower Ω k T.ring
  let := MixedCommonImage.literalPushout Ω k T.ring
  let K := FractionRing T.ring
  have : CharP T.ring p := charP_of_injective_algebraMap (algebraMap k T.ring).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have acts (a : T.ring) : algebraMap K U (algebraMap T.ring K a) = a.val :=
    (IsScalarTower.algebraMap_apply T.ring K U a).symm
  have hfG (a : Geo) : a ^ p ≠ fG f := by
    intro h
    exact nonpower_geometric_adjoin (k := k) (Ω := Ω) p (T.ring : Set U)
      (fun y hy => ⟨_,acts ⟨y,hy⟩⟩) (algebraMap T.ring K f) hf a
      ((congrArg Subtype.val h).trans (acts f).symm)
  obtain ⟨N,hN⟩ := eventually_embedded_normalStep Geo (Geo).val.toRingHom Subtype.val_injective p Q hq (fG f) hfG hbig
  refine ⟨max 7 N,fun L hL hprime => ?_⟩
  obtain ⟨H,gG,hgG,hbase,_,_,_⟩ := hN L (by omega) hprime
  let n := smallExponent p L
  let m := p*L-n
  let C := FactorCover.Ring f m n
  let D := FactorCover.Ring (fG f) m n
  let j := algebraMap T.ring C
  obtain ⟨hc,hh,ht,_⟩ := smallExponent_spec hp.out hprime (by omega : 6 < L)
  change (p*L).Coprime n at hc
  change 2*n < p*L at hh
  change p*L < 3*n at ht
  have hm : 0 < m := by dsimp only [m]; omega
  have hn : 0 < n := by omega
  have hsum : m+n = p*L := by dsimp only [m]; omega
  have hd : p ∣ m+n := by rw [hsum]; exact dvd_mul_right p L
  have hpm : ¬p ∣ m := fun d => hp.out.coprime_iff_not_dvd.mp
    (Nat.coprime_mul_iff_left.mp hc).1 ((Nat.dvd_add_right d).mp hd)
  obtain ⟨_,_,_,_⟩ := finite_free_etale p f hm hn hpm hd
  have hD : IsDomain D := H.choose
  let E := FactorCover.baseChangeEquiv Geo f m n
  let t : C →ₐ[T.ring] Geo ⊗[T.ring] C := Algebra.TensorProduct.includeRight
  let g := gG.comp (E.toRingHom.comp t.toRingHom)
  have htinj : Function.Injective t := Algebra.TensorProduct.includeRight_injective (show
    Function.Injective (algebraMap T.ring Geo) from fun a a' he => Subtype.ext (congrArg (fun u : Geo => (u : U)) he))
  have hg : Function.Injective g := hgG.comp (E.injective.comp htinj)
  have hb : g.comp j = T.ring.subtype := by
    ext a
    have ht : t (j a) = algebraMap Geo _ (fG a) :=
      (t.commutes a).trans (IsScalarTower.algebraMap_apply T.ring Geo (Geo ⊗[T.ring] C) a)
    change gG (E (t (j a))) = a.val
    rw [ht,E.commutes]
    exact RingHom.congr_fun hbase (fG a)
  let B := Stage.image g (fun b => j (T.endpoint b)) (j T.ratio)
  obtain ⟨h,hchildren⟩ := balanced_image_children (F := Ω) T f p hm hn hpm hd g hg hb
  have eq : Subring.inclusion h.le = g.rangeRestrict.comp j := RingHom.ext fun z =>
    Subtype.ext (RingHom.congr_fun hb z).symm
  have hfinite : (Subring.inclusion h.le).Finite := by
    rw [eq]
    exact (RingHom.Finite.of_surjective _ g.rangeRestrict_surjective).comp (RingHom.finite_algebraMap.mpr inferInstance)
  refine ⟨H,g,hg,hb,h,hfinite,hchildren,?_,?_,?_⟩
  · let : Algebra T.ring g.range := (Subring.inclusion h.le).toAlgebra
    have : FaithfulSMul T.ring g.range := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subring.inclusion_injective h.le)
    exact fraction_separable_of_image (A := T.ring) g hg eq.symm
  · intro alg tower
    let := IsScalarTower.of_algebraMap_eq (R := k) (S := T.ring) (A := C) fun _ => rfl
    have := domain_after_constants (k := k) (Ω := Ω) (G := Geo) f m n
    let e : C ≃ₐ[k] B.ring := AlgEquiv.ofBijective
      (⟨g.rangeRestrict,fun c => Subtype.ext ((RingHom.congr_fun hb (algebraMap k T.ring c)).trans
        ((IsScalarTower.algebraMap_apply k T.ring U c).symm.trans (IsScalarTower.algebraMap_apply k B.ring U c)))⟩ :
        C →ₐ[k] B.ring) ⟨fun _ _ he => hg (congrArg Subtype.val he),g.rangeRestrict_surjective⟩
    let F := Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω) e
    exact F.symm.injective.isDomain _
  · exact geometric_image_equiv f m n hm hn g Geo (MixedCommonImage.Stage Ω B.ring)
      (Algebra.adjoin_mono h.le) rfl (fG f) (RingHom.congr_fun hb f).symm
      (fun a => (RingHom.congr_fun hb a).symm ▸ Algebra.subset_adjoin a.property)

end HereditaryAtomicity.PrimeCounterexample.MixedBalanced

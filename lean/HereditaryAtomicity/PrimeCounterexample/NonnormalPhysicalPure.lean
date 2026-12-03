import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalJets
import HereditaryAtomicity.PrimeCounterexample.NonnormalEmbeddedOrders
import HereditaryAtomicity.PrimeCounterexample.NonnormalWeightedOrder
import HereditaryAtomicity.PrimeCounterexample.NonnormalChosenPureGap
import HereditaryAtomicity.PrimeCounterexample.NonnormalMarkedJetTransfer

/-! # The full pure successor of an embedded paired stage -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]

/-- The power map on the actual chosen subfield is surjective onto the
old field. It induces the new boundary and its restriction to the old
field is the expected power. -/
noncomputable def fullPowerMap {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (d : ℕ) (F : IntermediateField k Ω) (u : Ω)
    (hu : F⟮u⟯.toSubfield=(geometricRootField p F d).toSubfield) : F⟮u⟯ →+* F :=
  (rootFieldPowerMap p F.toSubfield d).comp (Subfield.inclusion hu.le)

theorem fullPowerMap_surjective {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing Ω p] (d : ℕ) (F : IntermediateField k Ω) (u : Ω)
    (hu : F⟮u⟯.toSubfield=(geometricRootField p F d).toSubfield) :
    Function.Surjective (fullPowerMap p d F u hu) := by
  intro a
  obtain ⟨b,hb⟩ := (rootFieldPowerMap_bijective p F.toSubfield d).surjective a
  exact ⟨⟨(b:Ω),hu.ge b.property⟩,hb⟩

set_option maxHeartbeats 1200000 in
theorem PhysicalStage.pure_successor [PerfectField C] [CharP C p] [CharP Ω p] [PerfectRing Ω p]
    [Algebra (ZMod p) Ω] [Algebra C Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower C C[X] Ω]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] [IsScalarTower C (RatFunc C) Ω]
    (S : PhysicalStage p C Ω) (hz : 0<(S.boundary (Subfield.inclusion S.fields.contains
      (algebraMap (ZMod p)[X] S.fields.arithmetic X))).log) (d : ℕ) (cut : ℤ) :
    let K := S.fields.arithmetic
    let F := S.fields.geometric
    let v := S.boundary.comap (Subfield.inclusion S.fields.contains)
    ∃ (w b : S.raw) (u : Ω) (S' : PhysicalStage p C Ω),
      u^(p^d)=((w:K):Ω) ∧ cut<(v (w:K)).log ∧ ¬(p:ℤ) ∣ (v (w:K)).log ∧
      cut<(v (b:K)).log ∧ algebraMap (ZMod p)[X] S.raw X ∣ b-1 ∧
      (∀ (P : Ideal S.raw) [P.IsMaximal],algebraMap (ZMod p)[X] S.raw X ∈ P →
        Prime (algebraMap S.raw (Localization.AtPrime P) w) ∧ IsUnit (algebraMap S.raw (Localization.AtPrime P) b)) ∧
      S'.fields.arithmetic.toSubfield=(geometricRootField p K d).toSubfield ∧
      S'.fields.geometric.toSubfield=(geometricRootField p F d).toSubfield ∧
      S'.fields.arithmetic.toSubfield=K⟮u⟯.toSubfield ∧ S'.fields.geometric.toSubfield=F⟮u⟯.toSubfield ∧
      Module.finrank K K⟮u⟯=p^d ∧ Module.finrank F F⟮u⟯=p^d ∧
      S'.scale=S.scale/(p^d:ℕ) ∧ S.order≤S'.order ∧ ((b:K):Ω)*u ∈ S'.order ∧
      S'.order.toSubring=(Algebra.adjoin S.order.toSubring {((b:K):Ω)*u}).toSubring ∧
      (∀ a : K,(a:Ω) ∈ S'.order ↔ a ∈ S.raw) ∧
      (∀ (a : F) (a' : S'.fields.geometric), (a:Ω)=(a':Ω) → S'.boundary a'=(S.boundary a)^(p^d)) ∧
      (∀ a : S'.raw,S'.scale*(S'.boundary (Subfield.inclusion S'.fields.contains (a:S'.fields.arithmetic))).log≤1 →
        ((a:S'.fields.arithmetic):Ω) ∈ S.order) := by
  let K := S.fields.arithmetic
  let F := S.fields.geometric
  let v := S.boundary.comap (Subfield.inclusion S.fields.contains)
  let : FiniteDimensional (RatFunc (ZMod p)) K := S.finiteArithmetic
  let : FiniteDimensional (RatFunc C) F := S.finiteGeometric
  let : Algebra (ZMod p)[X] (RatFunc (ZMod p)) := inferInstance
  let : Algebra.EssFiniteType (ZMod p)[X] (RatFunc (ZMod p)) := .of_isLocalization _ (nonZeroDivisors (ZMod p)[X])
  let : Algebra.EssFiniteType C[X] (RatFunc C) := .of_isLocalization _ (nonZeroDivisors C[X])
  let : Algebra.EssFiniteType (ZMod p) (RatFunc (ZMod p)) := .comp (ZMod p) (ZMod p)[X] (RatFunc (ZMod p))
  let : Algebra.EssFiniteType C (RatFunc C) := .comp C C[X] (RatFunc C)
  let : Algebra.EssFiniteType (ZMod p) K := .comp (ZMod p) (RatFunc (ZMod p)) K
  let : Algebra.EssFiniteType C F := .comp C (RatFunc C) F
  let : Algebra K F := (Subfield.inclusion S.fields.contains).toAlgebra
  let : IsScalarTower K F Ω := .of_algebraMap_eq fun _ => rfl
  let : Algebra.IsSeparable K F := S.fields.separable
  let : Module.Finite (ZMod p)[X] S.raw := S.finiteRaw
  let : IsFractionRing S.raw K := S.fractionRaw
  obtain ⟨w,b,hw,hp,hb,hzb,hjet⟩ := S.choose_jets hz (max (max 0 cut) ⌈1/S.scale⌉)
  have hb₁ := (le_max_left (max (0:ℤ) cut) _).trans_lt hb
  have hw₁ := (le_max_left (max (0:ℤ) cut) _).trans_lt hw
  have hb₀ : b≠0 := by intro eq; simp [eq] at hb₁
  have hw₀ : w≠0 := by intro eq; simp [eq] at hw₁
  obtain ⟨u,hu⟩ := (iterateFrobeniusEquiv Ω p d).surjective ((w:K):Ω)
  change u^(p^d)=((w:K):Ω) at hu
  have := IsScalarTower.of_algebraMap_eq (R := C) (S := C[X]) (A := F) fun c =>
    Subtype.ext (IsScalarTower.algebraMap_apply C C[X] Ω c)
  obtain ⟨hK,hF,dK,dF⟩ := pure_parameter_generates_both_root_fields (k := (ZMod p)) (C := C) p
    (CharP.FunctionField.trdeg_eq_one_of_finite_ratFunc (ZMod p) K) (CharP.FunctionField.trdeg_eq_one_of_finite_ratFunc C F)
    v (w:K) hp u d hu
  have hK' : K⟮u⟯.toSubfield=(geometricRootField p K d).toSubfield := by
    change K⟮u⟯.toSubfield=K.toSubfield.comap _
    rwa [← Subfield.fieldRange_subtype K.toSubfield]
  have hF' : F⟮u⟯.toSubfield=(geometricRootField p F d).toSubfield := by
    change F⟮u⟯.toSubfield=F.toSubfield.comap _
    rwa [← Subfield.fieldRange_subtype F.toSubfield]
  let K' := K⟮u⟯
  let F' := F⟮u⟯
  have hq := pow_pos (Fact.out : p.Prime).pos d
  let : FiniteDimensional K K' := Module.finite_of_finrank_pos (dK ▸ hq)
  let : FiniteDimensional F F' := Module.finite_of_finrank_pos (dF ▸ hq)
  have := IsScalarTower.of_algebraMap_eq (R := RatFunc C) (S := F) (A := F') fun _ => rfl
  let : FiniteDimensional (RatFunc C) F' := Module.Finite.trans F F'
  let : FiniteDimensional (RatFunc (ZMod p)) K' := Module.Finite.trans K K'
  have := IsScalarTower.of_algebraMap_eq (R := (ZMod p)[X]) (S := RatFunc (ZMod p)) (A := K') fun a =>
    Subtype.ext (IsScalarTower.algebraMap_apply (ZMod p)[X] (RatFunc (ZMod p)) Ω a)
  let : FaithfulSMul (ZMod p)[X] K' := (faithfulSMul_iff_algebraMap_injective ..).mpr (by
    rw [IsScalarTower.algebraMap_eq (ZMod p)[X] (RatFunc (ZMod p)) K']
    exact (algebraMap (RatFunc (ZMod p)) K').injective.comp (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p))))
  let : Module.Finite (ZMod p)[X] (integralClosure (ZMod p)[X] K') := AffinePerfection.finite_integralClosure_of_finite_frobenius
    (K := RatFunc (ZMod p)) p (AffinePerfection.finite_over_frobenius_range (ZMod p) (ZMod p)[X] p)
  obtain ⟨Wfin,Wfrac,Wmark⟩ := weighted_order_of_marked_root p d S.raw w b hb₀ u hu hjet
  let U := algebraMap K K' (b:K)*AdjoinSimple.gen K u
  let W := (Algebra.adjoin S.raw {U}).restrictScalars (ZMod p)[X]
  let pair := S.fields.adjoinPure p d u hK' hF'
  let φ := fullPowerMap p d F u hF'
  let ν := S.boundary.comap φ
  let S' : PhysicalStage p C Ω := {
    fields := pair, finiteArithmetic := inferInstanceAs (FiniteDimensional (RatFunc (ZMod p)) K'),
    finiteGeometric := inferInstanceAs (FiniteDimensional (RatFunc C) F'),
    raw := W, finiteRaw := Wfin, fractionRaw := Wfrac, markedNormal := Wmark
    boundary := ν, surjective := S.surjective.comp (fullPowerMap_surjective p d F u hF')
    arithmeticSurjective := S.arithmeticSurjective.comp (fullPowerMap_surjective p d K u hK')
    nonnegative := fun a ha => S.nonnegative (φ a) (ha.pow _)
    scale := S.scale/(p^d:ℕ), scale_pos := div_pos S.scale_pos (by exact_mod_cast hq) }
  have := IsScalarTower.of_algebraMap_eq (R := (ZMod p)[X]) (S := K') (A := Ω) fun _ => rfl
  have rawEq : S'.order.toSubring=(Algebra.adjoin S.order.toSubring {((b:K):Ω)*u}).toSubring := by
    have H := map_single_affine_order (Ω := Ω) S.raw U
    have hU : algebraMap K' Ω U=((b:K):Ω)*u := rfl
    rw [hU] at H
    exact H
  refine ⟨w,b,u,S',hu,(le_max_right ..).trans_lt hw₁,hp,(le_max_right ..).trans_lt hb₁,hzb,
    fun P _ h => (hjet P h).2,hK',hF',rfl,rfl,dK,dF,rfl,?_,?_,rawEq,?_,?_,?_⟩
  · intro a ha
    change a ∈ S'.order.toSubring
    rw [rawEq]
    exact (Algebra.adjoin S.order.toSubring {((b:K):Ω)*u}).algebraMap_mem ⟨a,ha⟩
  · change ((b:K):Ω)*u ∈ S'.order.toSubring
    rw [rawEq]
    exact Algebra.subset_adjoin (Set.mem_singleton _)
  · intro a
    constructor
    · intro ha
      change (a:Ω) ∈ S'.order.toSubring at ha
      rw [rawEq] at ha
      let b₀ : S.order.toSubring := ⟨((b:K):Ω),⟨(b:K),b.property,rfl⟩⟩
      let w₀ : S.order.toSubring := ⟨((w:K):Ω),⟨(w:K),w.property,rfl⟩⟩
      have old : (S.order.toSubring : Set Ω) ⊆ K.toSubfield := by
        rintro _ ⟨a,_,rfl⟩
        exact a.property
      have H := weighted_root_contracts S.order.toSubring K.toSubfield old hq b₀ w₀
        (fun h => hb₀ (Subtype.ext (Subtype.ext (congrArg (fun t : S.order.toSubring => (t:Ω)) h)))) u hu dK ha a.property
      obtain ⟨a',ha',h⟩ := H
      exact (show a'=a from Subtype.ext h) ▸ ha'
    · intro ha
      change (a:Ω) ∈ S'.order.toSubring
      rw [rawEq]
      exact (Algebra.adjoin S.order.toSubring {((b:K):Ω)*u}).algebraMap_mem ⟨(a:Ω),⟨a,ha,rfl⟩⟩
  · intro a a' H
    change S.boundary (φ a')=_
    rw [show φ a'=a^(p^d) from Subtype.ext (congrArg (·^(p^d)) H.symm),map_pow]

  · intro a ha
    by_contra hn
    let ψ := fullPowerMap p d K u hK'
    let μ := v.comap ψ
    have hr (t : K) : μ (algebraMap K K' t)=(v t)^(p^d) := by
      change v (ψ (algebraMap K K' t))=_
      rw [show ψ (algebraMap K K' t)=t^(p^d) from Subtype.ext rfl,map_pow]
    have hp₀ (t : S.raw) : 0≤(v t).log := S.nonnegative (Subfield.inclusion S.fields.contains (t:K))
      ((Algebra.IsIntegral.isIntegral t).map (IsScalarTower.toAlgHom (ZMod p)[X] S.raw Ω))
    have hh := weighted_chosen_order_gap p d S.raw v μ hr hp₀ b w hb₀ hw₀ hp
      (AdjoinSimple.gen K u) (Subtype.ext hu) a.property (by
        rintro ⟨t,ht⟩
        exact hn ⟨(t:K),t.property,congrArg (fun z : K' => (z:Ω)) ht⟩)
    have hcut : 1/S.scale < ((v (b:K)).log:ℚ) :=
      (Int.le_ceil _).trans_lt (by exact_mod_cast (le_max_right (max (0:ℤ) cut) _).trans_lt hb)
    have hb2 := (div_lt_iff₀ S.scale_pos).mp hcut
    have hW := hp₀ w
    have H : (v b).log*(p^d:ℕ) ≤ (μ a.val).log := (Int.le_add_of_nonneg_right hW).trans hh
    have H' : ((v b).log:ℚ)*((p^d:ℕ):ℚ) ≤ ((μ a.val).log:ℚ) := by exact_mod_cast H
    change S.scale/((p^d:ℕ):ℚ)*((μ a.val).log:ℚ)≤1 at ha
    have hQ' : 0<((p^d:ℕ):ℚ) := by exact_mod_cast hq
    have hbound : S.scale*((μ a.val).log:ℚ)≤((p^d:ℕ):ℚ) := by
      rwa [div_mul_eq_mul_div,div_le_iff₀ hQ',one_mul] at ha
    have hlow := mul_le_mul_of_nonneg_left H' S.scale_pos.le
    have hhigh := mul_lt_mul_of_pos_right hb2 hQ'
    nlinarith only [hlow,hbound,hhigh]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

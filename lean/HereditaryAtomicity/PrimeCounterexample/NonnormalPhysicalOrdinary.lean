import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalModel
import HereditaryAtomicity.PrimeCounterexample.NonnormalOrdinaryPairedChoice
import HereditaryAtomicity.PrimeCounterexample.NonnormalRealizedOrdinary

/-! # The physical ordinary transition on the protected normalized curve -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField OrdinaryPresentation CurveSchedule
open scoped Polynomial IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω]

attribute [local instance 2000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- Both physical fields and the actual raw order are enlarged at the
ratio used in the protected comparison. Each previous nonzero affine
element has the prescribed ramification, and the exact pole of this
ratio controls the loss in the endpoint chain. -/
theorem PhysicalStage.ordinary_successor [IsAlgClosed Ω] [CharP Ω p]
    (S : PhysicalStage p C Ω) [Algebra (ZMod p) S.raw] [Algebra.FiniteType (ZMod p) S.raw] [CharP S.raw p]
    (B : Subalgebra (ZMod p)[X] S.fields.arithmetic) [Algebra S.raw B]
    [IsScalarTower S.raw B S.fields.arithmetic] [Algebra.IsIntegral S.raw B]
    [Module.Finite (ZMod p)[X] B] [IsFractionRing B S.fields.arithmetic] [IsDedekindDomain B]
    [Algebra (ZMod p) B] [Algebra.Smooth (ZMod p) B] [CharP B p]
    (e U : S.raw) (he : algebraMap S.raw B e≠0) (hep : ∃ a : B,algebraMap S.raw B e=a^p)
    (β : B →ₐ[(ZMod p)] AlgebraicClosure (ZMod p)) (hβ : ¬ CriticalAt β (algebraMap S.raw B U))
    (hpole : 0<(S.boundary (Subfield.inclusion S.fields.contains (e:S.fields.arithmetic))).log)
    (i cut : ℕ) :
    ∃ (T : PhysicalStage p C Ω) (x y : Ω) (P : Finset (Ideal S.raw))
      (k' : Subfield (AlgebraicClosure (ZMod p))) (_ : Fintype k'),
      ∃ q : InterleavedBlockReturn.Round (p := p) (algebraMap S.raw Ω)
        (algebraMap (ZMod p)[X] S.raw X) e x y (Function.Embedding.subtype (· ∈ P)) k' i,
        cut≤q.round ∧ q.lower.natDegree<q.choice.n ∧
        (letI := S.fractionRaw; q.v=(S.boundary.comap (Subfield.inclusion S.fields.contains)).comap
          (FractionRing.algEquiv S.raw S.fields.arithmetic).toRingHom) ∧
        OrdinaryInfinity.CoefficientSide (S.boundary.comap (Subfield.inclusion S.fields.contains))
          (e:S.fields.arithmetic) 0 (q.lower.map (algebraMap S.raw S.fields.arithmetic)) q.choice.m q.choice.n ∧
        Nonempty (BatchExtension S T) ∧ x ∈ T.order ∧ y ∈ T.order ∧
        T.fields.arithmetic.toSubfield=S.fields.arithmetic⟮y⟯.toSubfield ∧
        T.fields.geometric.toSubfield=S.fields.geometric⟮y⟯.toSubfield ∧
        Module.finrank S.fields.arithmetic S.fields.arithmetic⟮y⟯=q.choice.m+q.choice.n ∧
        Module.finrank S.fields.geometric S.fields.geometric⟮y⟯=q.choice.m+q.choice.n ∧
        Algebra.IsSeparable S.fields.arithmetic S.fields.arithmetic⟮y⟯ ∧
        Algebra.IsSeparable S.fields.geometric S.fields.geometric⟮y⟯ ∧
        T.scale=S.scale/(q.choice.m+q.choice.n:ℕ) ∧
        (∀ a : S.fields.arithmetic,(a:Ω) ∈ T.order ↔ a ∈ S.raw) ∧
        (∀ (a : S.fields.geometric) (b : T.fields.geometric), (a:Ω)=(b:Ω) →
          T.boundary b=(S.boundary a)^(q.choice.m+q.choice.n)) ∧
        (∀ b : T.fields.geometric,(b:Ω)=y → (T.boundary b).log=
          q.choice.m*(S.boundary (Subfield.inclusion S.fields.contains (e:S.fields.arithmetic))).log) ∧
        (∀ b : T.fields.geometric,(b:Ω)=x → (T.boundary b).log=
          q.choice.n*(S.boundary (Subfield.inclusion S.fields.contains (e:S.fields.arithmetic))).log) ∧
        (∃ f : Ring e 0 q.lower q.choice.m q.choice.n →ₐ[S.raw] Ω,
          Function.Injective f ∧ f (endpoint e 0 q.lower q.choice.m q.choice.n)=x ∧
          f (ratio e 0 q.lower q.choice.m q.choice.n)=y ∧ ∀ a : Ω,a∈T.order ↔ a∈f.range) ∧
        (∃ G : S.raw[X],q.lower=G+Polynomial.C U*X ∧ ∀ j,∃ a : S.raw,G.coeff j=a^p) ∧
        Algebra.Smooth (ZMod p) (Ring (algebraMap S.raw B e) 0 (q.lower.map (algebraMap S.raw B)) q.choice.m q.choice.n) ∧
        let y' := AdjoinSimple.gen S.fields.arithmetic y
        let x' := algebraMap S.fields.arithmetic S.fields.arithmetic⟮y⟯ (e:S.fields.arithmetic)/y'
        let V := Algebra.adjoin B ({x',y'}:Set S.fields.arithmetic⟮y⟯)
        V.restrictScalars (ZMod p)[X]=integralClosure (ZMod p)[X] S.fields.arithmetic⟮y⟯ ∧
        ∃ j : Ring (algebraMap S.raw B e) 0 (q.lower.map (algebraMap S.raw B)) q.choice.m q.choice.n ≃ₐ[B] V,
          ((j (endpoint (algebraMap S.raw B e) 0 (q.lower.map (algebraMap S.raw B)) q.choice.m q.choice.n):S.fields.arithmetic⟮y⟯):Ω)=x ∧
          ((j (ratio (algebraMap S.raw B e) 0 (q.lower.map (algebraMap S.raw B)) q.choice.m q.choice.n):S.fields.arithmetic⟮y⟯):Ω)=y := by
  let K := S.fields.arithmetic
  let F := S.fields.geometric
  let : Algebra K F := (Subfield.inclusion S.fields.contains).toAlgebra
  let : IsScalarTower K F Ω := .of_algebraMap_eq fun _ => rfl
  let : Algebra (ZMod p)[X] F := ((algebraMap K F).comp (algebraMap (ZMod p)[X] K)).toAlgebra
  let : IsScalarTower (ZMod p)[X] F Ω := .of_algebraMap_eq fun a => IsScalarTower.algebraMap_apply (ZMod p)[X] K Ω a
  let : FiniteDimensional (RatFunc (ZMod p)) K := S.finiteArithmetic
  let : FiniteDimensional (RatFunc C) F := S.finiteGeometric
  let : Module.Finite (ZMod p)[X] S.raw := S.finiteRaw
  let : IsFractionRing S.raw K := S.fractionRaw
  let : CharP K p := (algebraMap K Ω).charP (algebraMap K Ω).injective p
  let : CharP F p := (algebraMap F Ω).charP (algebraMap F Ω).injective p
  obtain ⟨P,c,fc,x,y,q,hcut,hdeg,hvEq,hside,hcorr,hsmooth,hir,hK,hKs,hF,hFs,μ,ν,hμ,hν,hres,hpos,hcmp,hY⟩ :=
    exists_comparison_in_paired_fields (Ω := Ω) (K := K) e U S.boundary S.surjective S.arithmeticSurjective
      hpole (fun a ha => S.nonnegative a (ha.map (IsScalarTower.toAlgHom (ZMod p)[X] F Ω))) he hep β hβ i cut
  let : Fintype c := fc
  let E := K⟮y⟯
  let J := F⟮y⟯
  let m := q.choice.m
  let n := q.choice.n
  let y' := AdjoinSimple.gen K y
  let x' := algebraMap K E (e:K)/y'
  have heK : (e:K)≠0 := fun h => he ((Subtype.ext h : e=0) ▸ map_zero _)
  have hxy : x*y=algebraMap K Ω (e:K) := q.product
  have hy : y≠0 := right_ne_zero_of_mul (hxy.trans_ne ((map_ne_zero_iff _ (algebraMap K Ω).injective).mpr heK))
  have hx : (x':Ω)=x := (div_eq_iff hy).mpr hxy.symm
  have eqp : x'*y'=algebraMap S.raw E e := Subtype.ext (by
    change (x':Ω)*y=algebraMap K Ω (e:K)
    rwa [hx])
  have eqr : x'^m+y'^n+aeval y' q.lower=0 := by
    apply (algebraMap E Ω).injective
    rw [map_add,map_add,map_pow,map_pow,map_zero]
    have h := q.relation
    change x^m+y^n+aeval y q.lower=0 at h
    have hj : algebraMap E Ω (aeval y' q.lower)=aeval y q.lower :=
      (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom S.raw E Ω) y' q.lower).symm
    change (x':Ω)^m+y^n+algebraMap E Ω (aeval y' q.lower)=0
    rwa [hx,hj]
  have hg : K⟮x',y'⟯=⊤ := by
    have H : K⟮y'⟯=(⊤ : IntermediateField K E) := by
      apply IntermediateField.map_injective E.val
      rw [IntermediateField.adjoin_map,Set.image_singleton,← AlgHom.fieldRange_eq_map,IntermediateField.fieldRange_val]
      rfl
    apply top_unique
    rw [← H]
    exact IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let : FiniteDimensional K E := Module.finite_of_finrank_pos (hK ▸ q.choice.prime.pos)
  let : FiniteDimensional F J := Module.finite_of_finrank_pos (hF ▸ q.choice.prime.pos)
  let : FaithfulSMul (ZMod p)[X] E := (faithfulSMul_iff_algebraMap_injective ..).mpr (by
    rw [IsScalarTower.algebraMap_eq (ZMod p)[X] K E,IsScalarTower.algebraMap_eq (ZMod p)[X] (RatFunc (ZMod p)) K]
    exact (algebraMap K E).injective.comp ((algebraMap (RatFunc (ZMod p)) K).injective.comp (IsFractionRing.injective _ _)))
  obtain ⟨jR,hRx,hRy,hfin,hfrac,hcon,hmark,hN,jN,hNx,hNy⟩ := realized_ordinary_orders S.raw B S.markedNormal e q.lower
    (fun h => he (h ▸ map_zero _)) q.choice.m_pos hdeg hsmooth hir x' y' eqp eqr hg
  let W := (Algebra.adjoin S.raw ({x',y'}:Set E)).restrictScalars (ZMod p)[X]
  let : IsScalarTower (RatFunc (ZMod p)) K E := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower (RatFunc C) F J := .of_algebraMap_eq fun _ => rfl
  have finK : FiniteDimensional (RatFunc (ZMod p)) E := Module.Finite.trans K E
  have finF : FiniteDimensional (RatFunc C) J := Module.Finite.trans F J
  let pair := S.fields.adjoinRoot y hFs
  let T : PhysicalStage p C Ω := {
    fields := pair, finiteArithmetic := finK, finiteGeometric := finF
    raw := W, finiteRaw := hfin, fractionRaw := hfrac, markedNormal := hmark
    boundary := μ, surjective := hμ
    arithmeticSurjective := by
      have h : μ.comap (Subfield.inclusion pair.contains)=ν := by
        ext a
        exact (hcmp a _ rfl).symm
      exact h ▸ hν
    nonnegative := hpos, scale := S.scale/(m+n:ℕ)
    scale_pos := div_pos S.scale_pos (by exact_mod_cast q.choice.prime.pos) }
  have hcontract (a : K) : (a:Ω) ∈ T.order ↔ a ∈ S.raw := by
    constructor
    · rintro ⟨b,hb,h⟩
      exact (hcon a).mp ((show b=algebraMap K E a from Subtype.ext h) ▸ hb)
    · exact fun h => ⟨algebraMap K E a,(hcon a).mpr h,rfl⟩
  have hraw : S.order≤T.order := by
    rintro _ ⟨a,ha,rfl⟩
    exact (hcontract a).mpr ha
  have hr (a : F) (a' : T.fields.geometric) (eq : (a:Ω)=(a':Ω)) :
      T.boundary a'=(S.boundary a)^(m+n) := by
    change μ a'=_
    rw [← show algebraMap F J a=a' from Subtype.ext eq]
    exact hres a
  have ext : BatchExtension S T := {
    arithmetic := fun a (ha : a ∈ K) => E.algebraMap_mem (⟨a,ha⟩ : K)
    geometric := fun a (ha : a ∈ F) => J.algebraMap_mem (⟨a,ha⟩ : F)
    raw := hraw, separable := hFs
    size := by
      intro a b h
      rw [hr a b h,WithZero.log_pow,Int.nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
      change S.scale/((m+n:ℕ):ℚ)*(((m+n:ℕ):ℚ)*(S.boundary a).log)=_
      rw [← mul_assoc,div_mul_cancel₀ _ (show ((m+n:ℕ):ℚ)≠0 by exact_mod_cast q.choice.prime.ne_zero)] }
  let rawR := Algebra.adjoin S.raw ({x',y'} : Set E)
  let f := ((IsScalarTower.toAlgHom S.raw E Ω).comp rawR.val).comp jR.toAlgHom
  have fj (a : Ring e 0 q.lower m n) : f a=((jR a:E):Ω) := rfl
  have mem (a : Ω) : a∈T.order ↔ a∈f.range := by
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨v,hv⟩ := jR.surjective (⟨t,ht⟩ : rawR)
      exact ⟨v,(fj v).trans (congrArg (fun h : rawR => ((h:E):Ω)) hv)⟩
    · rintro ⟨v,rfl⟩
      exact ⟨(jR v:E),(jR v).property,rfl⟩
  have hxW : x' ∈ W := Algebra.subset_adjoin (Set.mem_insert ..)
  have hyW : y' ∈ W := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine ⟨T,x,y,P,c,fc,q,hcut,hdeg,hvEq,hside,⟨ext⟩,⟨x',hxW,hx⟩,
    ⟨y',hyW,rfl⟩,rfl,rfl,hK,hF,hKs,hFs,rfl,
    hcontract,hr,?_,?_,⟨f,(algebraMap E Ω).injective.comp (Subtype.val_injective.comp jR.injective),
      (congrArg (fun a : E => (a:Ω)) hRx).trans hx,congrArg (fun a : E => (a:Ω)) hRy,mem⟩,hcorr,hsmooth,hN,jN,(congrArg (fun a : E => (a:Ω)) hNx).trans hx,
      congrArg (fun a : E => (a:Ω)) hNy⟩
  · intro b hb
    exact (congrArg WithZero.log (hcmp y' b hb.symm)).symm.trans hY
  · intro b hb
    let b' : J := b
    let c : J := AdjoinSimple.gen F y
    let a := Subfield.inclusion S.fields.contains (e:K)
    have H : b'*c=algebraMap F J a := Subtype.ext (by
      change (b:Ω)*y=algebraMap K Ω (e:K)
      rwa [hb])
    have bn : b'≠0 := fun z => left_ne_zero_of_mul (hxy.trans_ne
      ((map_ne_zero_iff _ (algebraMap K Ω).injective).mpr heK)) (hb.symm.trans (congrArg Subtype.val z))
    have cn : c≠0 := fun z => hy (congrArg Subtype.val z)
    have hv := congrArg (fun t : J => (μ t).log) H
    rw [map_mul,WithZero.log_mul (μ.ne_zero_iff.mpr bn) (μ.ne_zero_iff.mpr cn),
      hres,WithZero.log_pow,Int.nsmul_eq_mul] at hv
    have hcv : (μ c).log=(m:ℤ)*(S.boundary a).log :=
      (congrArg WithZero.log (hcmp y' c rfl)).symm.trans hY
    change (μ b').log=(n:ℤ)*(S.boundary a).log
    push_cast at hv
    nlinarith only [hv,hcv]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

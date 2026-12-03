import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalModel
import HereditaryAtomicity.PrimeCounterexample.NonnormalFiringStep

/-! # A realized separable firing on the physical stage -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]

attribute [local instance] Polynomial.algebra

/-- A prepared firing advances the physical state. The field extension is
separable, so remaining translated requests can use the same parameters.
The returned row lies in the very ring supplied as the next state. -/
theorem PhysicalStage.fire [IsAlgClosed C] [IsAlgClosed Ω] [CharP C p] [CharP Ω p]
    [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω] (S : PhysicalStage p C Ω) {i : ℕ}
    (r : RawRequest i) (e h : S.raw) (he : e≠0) (t g : S.fields.arithmetic) (s : ℕ) (hs : 0<s)
    (ht : t^r.rootPower p=(e:S.fields.arithmetic)^r.power) (hg : g^r.rootPower p=(h:S.fields.arithmetic))
    (hsep : (Subfield.inclusion S.fields.contains) g ∉ HereditaryAtomicity.CharP.pthPowers S.fields.geometric p)
    (T H z : integralClosure C[X] S.fields.geometric) (hT : T≠0) (hz : z≠0)
    (htF : (Subfield.inclusion S.fields.contains) t=(T:S.fields.geometric))
    (hhF : (Subfield.inclusion S.fields.contains) (1+g^(p^s)-g)=(H:S.fields.geometric))
    (hzeros : ∀ Q : Ideal (integralClosure C[X] S.fields.geometric),Q.IsPrime → Q≠⊥ →
      T ∈ Q → z ∈ Q ∧ H-1 ∈ Q)
    (hfire : 6<S.scale*(S.boundary T).log) (cut : ℕ) :
    ∃ (S' : PhysicalStage p C Ω) (u : Ω) (L : ℕ), L.Prime ∧ cut<L ∧
      Nonempty (BatchExtension S S') ∧
      S'.fields.arithmetic.toSubfield=S.fields.arithmetic⟮u⟯.toSubfield ∧
      S'.fields.geometric.toSubfield=S.fields.geometric⟮u⟯.toSubfield ∧
      Algebra.IsSeparable S.fields.arithmetic S.fields.arithmetic⟮u⟯ ∧
      Algebra.IsSeparable S.fields.geometric S.fields.geometric⟮u⟯ ∧
      S'.scale=S.scale/L ∧ S.order≤S'.order ∧
      (∀ (a : S.fields.geometric) (b : S'.fields.geometric), (a:Ω)=(b:Ω) →
        S'.boundary b=(S.boundary a)^L) ∧
      (∀ b : S.fields.arithmetic,(b:Ω) ∈ S'.order ↔ b ∈ S.raw) ∧
      (∀ b : S'.raw, S'.scale*(S'.boundary (Subfield.inclusion S'.fields.contains b)).log≤1 →
        ((b:S'.fields.arithmetic):Ω) ∈ S.order) ∧
      ∃ row : ChosenRootRow p S'.order.toSubring ((e:S.fields.arithmetic):Ω) ((h:S.fields.arithmetic):Ω) r,
        row.X=u ∧ row.Y ∈ S'.fields.arithmetic ∧ row.T=(t:Ω) ∧ row.g=(g:Ω) ∧ row.s=s ∧
          row.m+row.n=L ∧ 0<row.m ∧ Module.finrank S.fields.arithmetic S.fields.arithmetic⟮u⟯=L ∧
          Module.finrank S.fields.geometric S.fields.geometric⟮u⟯=L := by
  let K := S.fields.arithmetic
  let F := S.fields.geometric
  let B := integralClosure C[X] F
  let : FiniteDimensional (RatFunc (ZMod p)) K := S.finiteArithmetic
  let : FiniteDimensional (RatFunc C) F := S.finiteGeometric
  let : Module.Finite (ZMod p)[X] S.raw := S.finiteRaw
  let : IsFractionRing S.raw K := S.fractionRaw
  let : Algebra K F := (Subfield.inclusion S.fields.contains).toAlgebra
  let : IsScalarTower K F Ω := .of_algebraMap_eq fun _ => rfl
  let : Algebra (ZMod p)[X] F := ((algebraMap C[X] F).comp (algebraMap (ZMod p)[X] C[X])).toAlgebra
  let : IsScalarTower (ZMod p)[X] F Ω := .of_algebraMap_eq fun t => IsScalarTower.algebraMap_apply (ZMod p)[X] C[X] Ω t
  let : Algebra (ZMod p)[X] B := ((algebraMap C[X] B).comp (algebraMap (ZMod p)[X] C[X])).toAlgebra
  let : IsScalarTower (ZMod p)[X] B F := .of_algebraMap_eq fun _ => rfl
  let : Algebra C F := ((algebraMap C[X] F).comp (algebraMap C C[X])).toAlgebra
  let : IsScalarTower C C[X] F := .of_algebraMap_eq fun _ => rfl
  let : Algebra C B := ((algebraMap C[X] B).comp (algebraMap C C[X])).toAlgebra
  let : IsScalarTower C B F := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower C (RatFunc C) F := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply C C[X] F,IsScalarTower.algebraMap_apply C[X] (RatFunc C) F]
    rw [← IsScalarTower.algebraMap_apply C C[X] (RatFunc C)]
  let : Algebra.EssFiniteType C[X] (RatFunc C) := .of_isLocalization (RatFunc C) (nonZeroDivisors C[X])
  let : Algebra.EssFiniteType C (RatFunc C) := .comp C C[X] (RatFunc C)
  let : Algebra.EssFiniteType C F := .comp C (RatFunc C) F
  let : IsFractionRing B F := IsIntegralClosure.isFractionRing_of_finite_extension C[X] (RatFunc C) F B
  let : Module.Finite C[X] B := AffinePerfection.finite_integralClosure_of_finite_frobenius (K := RatFunc C) p
    (AffinePerfection.finite_over_frobenius_range C C[X] p)
  let : IsDedekindDomain B := {
    __ := IsNoetherianRing.of_finite C[X] B
    __ := Ring.DimensionLEOne.of_isIntegral C[X] B
    __ := integralClosure.isIntegrallyClosedOfFiniteExtension (RatFunc C) }
  obtain ⟨u,L,hL,hcut,hFd,hFs,hKd,hKs,μ,ν,hμ,hν,hrestrict,hcomp,hpos,D,Dfin,Dfrac,Dmark,Dcontract,Dsmall,row⟩ :=
    exists_firing_step (Ω := Ω) (p := p) (CharP.FunctionField.trdeg_eq_one_of_finite_ratFunc C F)
      S.raw (partialOrder_le_of_normal_stalks _ S.markedNormal) r e h he t g s hs ht hg hsep T H z
      hT hz htF hhF (fun Q hQ => hzeros Q.asIdeal Q.isPrime Q.ne_bot hQ) S.boundary S.surjective
      S.arithmeticSurjective (fun b _ => geometric_normalization_nonnegative S b) S.scale S.scale_pos hfire cut
  let F' := F⟮u⟯
  let K' := K⟮u⟯
  let : FiniteDimensional F F' := Module.finite_of_finrank_pos (hFd ▸ hL.pos)
  let : FiniteDimensional K K' := Module.finite_of_finrank_pos (hKd ▸ hL.pos)
  let : IsScalarTower (RatFunc (ZMod p)) K K' := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower (RatFunc C) F F' := .of_algebraMap_eq fun _ => rfl
  have finK : FiniteDimensional (RatFunc (ZMod p)) K' := Module.Finite.trans K K'
  have finF : FiniteDimensional (RatFunc C) F' := Module.Finite.trans F F'
  let newFields := S.fields.adjoinRoot u hFs
  let S' : PhysicalStage p C Ω := {
    fields := newFields
    finiteArithmetic := finK
    finiteGeometric := finF
    raw := D, finiteRaw := Dfin, fractionRaw := Dfrac, markedNormal := Dmark
    boundary := μ, surjective := hμ
    arithmeticSurjective := by
      have H : μ.comap (Subfield.inclusion newFields.contains)=ν := by
        ext b
        exact (hcomp b _ rfl).symm
      exact H ▸ hν
    nonnegative := hpos, scale := S.scale/L, scale_pos := div_pos S.scale_pos (by exact_mod_cast hL.pos) }
  have H (b : K) : (b:Ω) ∈ S'.order ↔ b ∈ S.raw := by
    constructor
    · rintro ⟨d,hd,hdb⟩
      exact (Dcontract b).mp ((show d=algebraMap K K' b from Subtype.ext hdb) ▸ hd)
    · exact fun hb => ⟨algebraMap K K' b,(Dcontract b).mpr hb,rfl⟩
  have hle : S.order≤S'.order := by
    rintro _ ⟨b,hb,rfl⟩
    exact (H b).mpr hb
  have hKle : K.toSubfield≤S'.fields.arithmetic.toSubfield := fun a ha =>
    IntermediateField.algebraMap_mem K' (⟨a,ha⟩ : K)
  have hFle : F.toSubfield≤S'.fields.geometric.toSubfield := fun a ha =>
    IntermediateField.algebraMap_mem F' (⟨a,ha⟩ : F)
  have hx (a : F) (b : S'.fields.geometric) (hab : (a:Ω)=(b:Ω)) : S'.boundary b=(S.boundary a)^L := by
    change μ b=(S.boundary a)^L
    rw [← show algebraMap F F' a=b from Subtype.ext hab]
    exact hrestrict a
  obtain ⟨R,hRX,hRY,hRT,hRg,hRs,hRL,hRm⟩ := row
  refine ⟨S',u,L,hL,hcut,⟨⟨hKle,hFle,hle,hFs,?_⟩⟩,rfl,rfl,hKs,hFs,rfl,hle,hx,H,?_,R,hRX,hRY,hRT,hRg,hRs,hRL,hRm,hKd,hFd⟩
  · intro a b hab
    rw [hx a b hab,WithZero.log_pow,Int.nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
    change S.scale/(L:ℚ)*((L:ℚ)*(S.boundary a).log)=_
    field_simp [show (L:ℚ)≠0 by exact_mod_cast hL.ne_zero]
  · intro b hb
    let b' : K' := b.val
    change S.scale/L*(μ (Subfield.inclusion newFields.contains b')).log≤1 at hb
    let c : F' := Subfield.inclusion newFields.contains b.val
    have compare : ν b'=μ c := hcomp b' c rfl
    have small : S.scale/L*(ν b').log≤1 := compare.symm ▸ hb
    obtain ⟨a,ha⟩ := Dsmall b small
    exact ⟨(a:K),a.property,congrArg (fun z : K' => (z:Ω)) ha⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

import HereditaryAtomicity.PrimeCounterexample.InterleavedPureLog
import HereditaryAtomicity.PrimeCounterexample.InterleavedPhysicalGeometry
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalRound
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalPureJets
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalPure
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalOrdinary
import HereditaryAtomicity.PrimeCounterexample.NonnormalFiniteBatch

/-! # Choosing the next ordinary move after the actual pure predecessor -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField OrdinaryPresentation
open scoped Polynomial IntermediateField WithZero

attribute [local instance] Polynomial.algebra
attribute [local instance 2000] Algebra.toModule Algebra.toSMul

attribute [local instance] ChronologicalRound.finite

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]

omit [Algebra (ZMod p) C] in
theorem exists_full_pure_step [PerfectField C] [CharP C p] [CharP Ω p] [PerfectRing Ω p]
    [Algebra C Ω] [IsScalarTower C C[X] Ω] [IsScalarTower C (RatFunc C) Ω]
    (S : PhysicalStage p C Ω) (hz : 0<(S.boundary (Subfield.inclusion S.fields.contains
      (algebraMap (ZMod p)[X] S.fields.arithmetic X))).log) (d : ℕ) :
    ∃ T : PhysicalStage p C Ω, Nonempty (FullPureStep S T d) := by
  obtain ⟨w,b,u,T,hpow,_,_,_,_,jets,hK,hF,hKu,hFu,dK,dF,scale,inc,coord,order,con,ram,small⟩ :=
    S.pure_successor hz d 0
  exact ⟨T,⟨⟨w,b,u,hpow,jets,hK,hF,hKu,hFu,dK,dF,scale,inc,coord,order,con,ram,small⟩⟩⟩

private theorem smooth_of_prime_scalar_change {R : Type*} [CommRing R]
    (a b : Algebra (ZMod p) R) (h : @Algebra.Smooth (ZMod p) _ R _ a) :
    @Algebra.Smooth (ZMod p) _ R _ b := by
  obtain rfl := Subsingleton.elim a b
  exact h

private theorem marked_of_prime_scalar_change {R : Type*} [CommRing R]
    (a b : Algebra (ZMod p) R) (u z : R)
    (h : letI := a; ∀ α : R →ₐ[ZMod p] AlgebraicClosure (ZMod p), α z=0 → ¬CriticalAt α u) :
    letI := b
    ∀ α : R →ₐ[ZMod p] AlgebraicClosure (ZMod p), α z=0 → ¬CriticalAt α u := by
  obtain rfl := Subsingleton.elim a b
  exact h

set_option maxHeartbeats 3000000 in
/-- The complete finite ordinary successor and all insertions exist jointly.
The input chooses only a natural cutoff for its interpolation and a cutoff
on each later firing; the ring and the prime degrees are constructed. -/
theorem exists_chronological_round [IsAlgClosed C] [IsAlgClosed Ω] [CharP C p] [CharP Ω p] [PerfectRing Ω p]
    [Algebra C Ω] [IsScalarTower C C[X] Ω] [IsScalarTower C (RatFunc C) Ω]
    [Algebra.IsIntegral (ZMod p) C] [IsScalarTower (ZMod p)[X] C[X] Ω]
    (i : ℕ) (S : PhysicalStage p C Ω) (H : PhysicalHistory S i)
    (hz : 0<S.rawLog (algebraMap (ZMod p)[X] S.raw X)) (hpole : 0<S.rawLog (H.e (Fin.last i)))
    (ordinaryCut fireCut : PhysicalStage p C Ω → ℕ) :
    ∃ (T : PhysicalStage p C Ω) (H' : PhysicalHistory T (i+1)), ∃ step : ChronologicalRound i S T H H',
      ordinaryCut step.before≤step.protectedChoice.round ∧ step.cutoff=fireCut := by
  classical
  obtain ⟨P,⟨pure⟩⟩ := exists_full_pure_step S hz (i+1)
  let K := S.fields.arithmetic
  let K' := P.fields.arithmetic
  let N := integralClosure (ZMod p)[X] K'
  let : FiniteDimensional (RatFunc (ZMod p)) K := S.finiteArithmetic
  let : FiniteDimensional (RatFunc (ZMod p)) K' := P.finiteArithmetic
  let : Module.Finite (ZMod p)[X] S.raw := S.finiteRaw
  let : IsFractionRing S.raw K := S.fractionRaw
  let : Module.Finite (ZMod p)[X] P.raw := P.finiteRaw
  let : IsFractionRing P.raw K' := P.fractionRaw
  let : IsScalarTower (ZMod p) (ZMod p)[X] K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let : IsScalarTower (ZMod p) (ZMod p)[X] K' := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let : IsDedekindDomain (integralClosure (ZMod p)[X] K) := (physical_normalization_geometry S).2.2.2
  obtain ⟨fin,frac,smooth,ded⟩ := physical_normalization_geometry P
  let : Module.Finite (ZMod p)[X] N := fin
  let : IsFractionRing N K' := frac
  let : Algebra.Smooth (ZMod p) N := smooth
  let : IsDedekindDomain N := ded
  have raw : P.raw≤N := fun x hx => (Algebra.IsIntegral.isIntegral (⟨x,hx⟩ : P.raw)).map P.raw.val
  let j := Subalgebra.inclusion raw
  let := j.toRingHom.toAlgebra
  let : IsScalarTower (ZMod p)[X] P.raw N := .of_algebraMap_eq' j.comp_algebraMap.symm
  let : IsScalarTower P.raw N K' := .of_algebraMap_eq fun _ => rfl
  let : Algebra.IsIntegral P.raw N := Algebra.IsIntegral.tower_top (S := P.raw) (T := N) (ZMod p)[X]
  let : IsScalarTower (ZMod p) (ZMod p)[X] P.raw := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let : Algebra.FiniteType (ZMod p) P.raw := Algebra.FiniteType.trans (S := (ZMod p)[X]) inferInstance inferInstance
  let : CharP P.raw p := charP_of_injective_algebraMap (algebraMap (ZMod p) P.raw).injective p
  let : CharP N p := charP_of_injective_algebraMap (algebraMap (ZMod p) N).injective p
  let history := H.map pure.inclusion
  let old := history.e (Fin.last i)
  let U := P.rawEquiv.symm (⟨_,pure.coordinate⟩ : P.order)
  have hu : ((U:K'):Ω)=((pure.b:K):Ω)*pure.u := congrArg Subtype.val (P.rawEquiv.apply_symm_apply _)
  have hold : ((old:K'):Ω)=((H.e (Fin.last i):K):Ω) := PhysicalStage.liftRaw_val _ _
  have ho : 0<P.rawLog old := pure.pos_liftRaw (H.e (Fin.last i)) hpole
  have he : j old≠0 := by
    intro h
    have eq := Subalgebra.inclusion_injective raw (h.trans j.map_zero.symm)
    simp [eq,PhysicalStage.rawLog] at ho
  obtain ⟨β,hβ⟩ := exists_marked_point (k := (ZMod p)) (K := K') p
  have hh := realized_pure_slot_noncritical (p := p) K K' S.raw (i+1) pure.arithmetic S.markedNormal
    pure.w pure.b pure.oldJets pure.u pure.power (j U) hu β hβ
  have hep := old_endpoint_root_on_realized_pure_field (p := p) K K' (Nat.succ_pos i) pure.arithmetic
    (H.e (Fin.last i):K) (j old) hold
  obtain ⟨O,x,y,points,c,fc,q,late,hdeg,comparisonVal,hside,⟨ext⟩,hx,hy,hK,hF,dK,dF,sK,sF,scale,_,_,hY,hX,rawSigned,corr,signedSmooth,hNorm,J,hJx,hJy⟩ :=
    P.ordinary_successor N old U he hep β hh ho i (max (i+1) (ordinaryCut P))
  let : Fintype c := fc
  let x' := O.rawEquiv.symm (⟨x,hx⟩:O.order)
  let y' := O.rawEquiv.symm (⟨y,hy⟩:O.order)
  have ex : ((x':O.fields.arithmetic):Ω)=x := congrArg Subtype.val (O.rawEquiv.apply_symm_apply _)
  have ey : ((y':O.fields.arithmetic):Ω)=y := congrArg Subtype.val (O.rawEquiv.apply_symm_apply _)
  have prod : (history.map ext.raw).e (Fin.last i)=x'*y' := by
    apply O.rawEquiv.injective
    apply Subtype.ext
    change (((PhysicalStage.liftRaw ext.raw old):O.fields.arithmetic):Ω)=
      ((x':O.fields.arithmetic):Ω)*((y':O.fields.arithmetic):Ω)
    rw [PhysicalStage.liftRaw_val,ex,ey,q.product]
    rfl
  let hist := (history.map ext.raw).append x' y' prod
  obtain ⟨T,_,⟨path⟩⟩ := exists_full_batch O hist.requestEndpoint hist.requestBlock fireCut
  let q' : InterleavedBlockReturn.Round p (algebraMap P.raw Ω) (algebraMap (ZMod p)[X] P.raw X) old
      ((x':O.fields.arithmetic):Ω) ((y':O.fields.arithmetic):Ω) (Function.Embedding.subtype (· ∈ points)) c i := {
    q with relation := by rw [ex,ey]; exact q.relation
           product := by rw [ex,ey]; exact q.product }
  have allMarks (α : N →ₐ[ZMod p] AlgebraicClosure (ZMod p)) (hα : α (algebraMap (ZMod p)[X] N X)=0) :
      ¬CriticalAt α (j U) := realized_pure_slot_noncritical (p := p) K K' S.raw (i+1) pure.arithmetic
        S.markedNormal pure.w pure.b pure.oldJets pure.u pure.power (j U) hu α hα
  have chart : Nonempty (NormalizedOrdinaryChart P old q.lower x y q.choice.m q.choice.n) := by
    let W := Algebra.adjoin N ({algebraMap K' K'⟮y⟯ (old:K')/AdjoinSimple.gen K' y,AdjoinSimple.gen K' y}:Set K'⟮y⟯)
    refine ⟨{ old := j old, polynomial := q.lower.map j.toRingHom, old_value := rfl, polynomial_value := ?_
              separating := j U, old_power := hep, correction := ?_, pure_slot := marked_of_prime_scalar_change _ _ _ _ allMarks
              smooth := smooth_of_prime_scalar_change _ _ signedSmooth
              degree := natDegree_map_le.trans_lt hdeg, constant := ?_
              ring := W, normalized := hNorm, signed := J, endpoint := hJx, ratio := hJy }⟩
    · rw [Polynomial.map_map]
      rfl
    · obtain ⟨G,hG,hcoeff⟩ := corr
      refine ⟨G.map j.toRingHom,?_,?_⟩
      · rw [hG,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]
        rfl
      · intro n
        obtain ⟨a,ha⟩ := hcoeff n
        exact ⟨j a,by rw [coeff_map,ha,map_pow]; rfl⟩
    · rw [Polynomial.coeff_map,q.constant,map_one]
  let rawAt (a b : Ω) : Prop := ∃ f : Ring old 0 q.lower q.choice.m q.choice.n →ₐ[P.raw] Ω,
    Function.Injective f ∧ f (endpoint old 0 q.lower q.choice.m q.choice.n)=a ∧
    f (ratio old 0 q.lower q.choice.m q.choice.n)=b ∧ ∀ t : Ω,t∈O.order ↔ t∈f.range
  let chartAt (a b : Ω) := NormalizedOrdinaryChart P old q.lower a b q.choice.m q.choice.n
  refine ⟨T,hist.map path.extension.raw,{
    before := P, ordinary := O, pure := pure, ordinaryInclusion := ext
    x := x', y := y', points := points, constants := c, finite := fc
    protectedChoice := q', late := (le_max_left ..).trans late, comparison_valuation := comparisonVal, lower_degree := hdeg, side := hside
    arithmetic_field := ey.symm ▸ hK, geometric_field := ey.symm ▸ hF
    arithmetic_degree := (congrArg (fun t : Ω => Module.finrank K' K'⟮t⟯) ey).trans dK
    geometric_degree := (congrArg (fun t : Ω => Module.finrank P.fields.geometric P.fields.geometric⟮t⟯) ey).trans dF
    arithmetic_separable := ey.symm ▸ sK, geometric_separable := ey.symm ▸ sF
    raw_chart := (congrArg₂ rawAt ex ey).mpr rawSigned
    chart := cast (congrArg₂ chartAt ex ey).symm chart.some
    product := prod, cutoff := fireCut, path := path, retained := rfl
    ratio_pole := fun a h => hY a (h.trans ey), endpoint_pole := fun a h => hX a (h.trans ex), scale := scale },(le_max_right ..).trans late,rfl⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

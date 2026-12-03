import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricSuccessor
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSelectedPolicyOutput
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointPolicyPrefix
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricResidueTests
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricData
import HereditaryAtomicity.PrimeCounterexample.MixedBoundaryChoice
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeneric

/-! # Geometric witnesses for the selected marked arithmetic round

The old geometric state fixes the residue requests. The prepared tags and
weights then fix one nonempty cubic open. Every actual arithmetic selection
on that open satisfies the absolute degree and marked smoothness tests.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open Polynomial MixedCommonImage MixedAdaptiveTower MixedRoundPreparation MixedSpecialization
  IdealEndpointGluing IdealEndpointExponents MixedOrdinary TwoEndpointProjection AffinePerfection
open scoped Polynomial WithZero

variable {p : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {i ℓ s : ℕ} (Z : Stage p S ℓ i) (u : Fin s → S)

local notation "Ω₀" => ConstantClosure p
local notation "G" => MixedCommonImage.Stage Ω₀ Z.base.A
local notation "tA" => oldMap Ω₀ Z.base.A

/-- The zero-cubic arithmetic tag data evaluated in the absolute function field. -/
def geometricZeroTail {K : Type*} [Field K] [Algebra G K] (T : Tags Z.base.A) : K[X] :=
  (taggedTail (fun j : T.slots => tA (T.a j)) Subtype.val (0 : Ω₀) 0 0 0).map (algebraMap G K)

theorem selected_root_geometric {u : Fin s → S} {B : Prepared Z.base u} {q Δ}
    (Y : Selected Z B q Δ) :
    let F := taggedTail (fun j : B.T.slots => tA (B.T.a j)) Subtype.val
      (Y.K.val.toRingHom Y.coeff.1) (Y.K.val.toRingHom Y.coeff.2.1) (Y.K.val.toRingHom Y.coeff.2.2.1) (Y.K.val.toRingHom Y.coeff.2.2.2)
    aeval (Y.y : U) (eliminant (tA Z.base.endpoint) (tA B.P.w) F B.weights.m B.weights.n q) = 0 := by
  let f := (algebraMap Ω₀ G).comp Y.K.val.toRingHom
  have he := Y.ratio_root_over tA f (fun _ => rfl) (RingHom.ext fun _ => rfl)
  dsimp only
  rw [taggedTail_eq_oldTagged B.T.slots (fun j => tA (B.T.a j))]
  simpa only [f,MixedOrdinary.cubic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X,Polynomial.map_pow,RingHom.comp_apply] using he

/-- The absolute Newton side chosen with the weights determines the degree
of the actual selected root for every specialization of the four coefficients. -/
theorem selected_geometric_degree {u : Fin s → S} {B : Prepared Z.base u} {q Δ}
    (Y : Selected Z B q Δ) {K : Type*} [Field K] [Algebra G K] [FaithfulSMul G K]
    [Algebra K U] [IsScalarTower G K U] (v : Valuation K ℤᵐ⁰)
    (hside : MarkedExponents v (algebraMap G K (tA Z.base.endpoint)) (algebraMap G K (tA B.P.w))
      (geometricZeroTail Z B.T) ((algebraMap G K).comp (algebraMap Ω₀ G)) p ℓ q B.weights.n) :
    LinearIndependent G (fun j : Fin (B.weights.m+B.weights.n) => (Y.y : U)^j.val) := by
  let c := Y.coeff
  let a (j : B.T.slots) := tA (B.T.a j)
  let cs : Fin 4 → Ω₀ := (algebraMap Y.K Ω₀) ∘ coordinates c
  let F := taggedTail a Subtype.val (cs 0) (cs 1) (cs 2) (cs 3)
  let α := algebraMap G K
  have hc : correctedTail (geometricZeroTail Z B.T) (α.comp (algebraMap Ω₀ G)) cs = F.map α :=
    correctedTail_tagged α a Subtype.val cs
  have hd : (F.map α).natDegree < B.weights.n := hc ▸ hside.degree cs
  have he : aeval (Y.y : U) (eliminant (α (tA Z.base.endpoint)) (α (tA B.P.w)) (F.map α)
      B.weights.m B.weights.n q) = 0 := by
    have hmap : (eliminant (tA Z.base.endpoint) (tA B.P.w) F B.weights.m B.weights.n q).map α =
        eliminant (α (tA Z.base.endpoint)) (α (tA B.P.w)) (F.map α) B.weights.m B.weights.n q := by
      simp [eliminant]
    rw [←hmap,aeval_map_algebraMap]
    exact selected_root_geometric Z Y
  have hmin := minpoly_eliminant (m := B.weights.m) (n := B.weights.n) (q := q) v
    (α (tA Z.base.endpoint)) (α (tA B.P.w)) (F.map α) (Nat.zero_lt_of_lt B.weights.m_large)
    hd hside.H_ne (by rw [Y.m_eq]; exact hside.primitive)
    (fun j _ => by rw [Y.m_eq,←hc]; exact hside.side cs j) he
  apply independent_powers_of_degree (K := K)
  rw [hmin,degree_eliminant _ _ _ hd]

/-- The selected root has full absolute degree; its geometric chart and its arithmetic
component preserve the fixed and residual radical ideals. -/
def Selected.certifiesGeometry {Z : Stage p S ℓ i} {u : Fin s → S} {B : Prepared Z.base u}
    {q Δ} (Y : Selected Z B q Δ) (I : Ideal Z.base.A) (z : Z.base.A) : Prop :=
  LinearIndependent (MixedCommonImage.Stage Ω₀ Z.base.A) (fun j : Fin (B.weights.m + B.weights.n) => (Y.y : U)^j.val) ∧
    (letI := oldAlgebra Ω₀ Z.base.A;
     RealizedGeometry (k := Ω₀) I (Z.J.map (oldMap Ω₀ Z.base.A)) (Y.y : U) (oldMap Ω₀ Z.base.A z) (oldMap Ω₀ Z.base.A Z.base.endpoint) ℓ
           (B.weights.m + B.weights.n)) ∧
        (letI alKU : Algebra Y.K U := Y.nextBase.ambientAlgebra
         letI alKY : Algebra Y.K Y.A := Y.nextBase.coefficientAlgebra
         letI : @IsScalarTower Y.K Y.A U alKY.toSMul (inferInstance : Algebra Y.A U).toSMul alKU.toSMul := Y.nextBase.coefficientTower
         letI := intermediateNextAlgebra Y.K Z.base.A Y.A Y.inc
         ArithmeticGeometry (k := Y.K) (Ω := Ω₀) (A := MixedCommonImage.Stage Y.K Z.base.A)
           (I.map (Subring.inclusion Y.inc)) Y.J' (B.weights.m + B.weights.n))

/-- The selected ordinary round supplies the old geometric hypotheses for the next
round on the literal image of its own affine ring. -/
theorem Selected.next_fixed_geometry {Z : Stage p S ℓ i} {u : Fin s → S} {B : Prepared Z.base u}
    {q Δ} (Y : Selected Z B q Δ) (I : Ideal S) (z : Z.base.A)
    (hint : Z.base.geometricallyIntegral) (hz : z ≠ 0)
    (hpre : Z.fixedIdeal I = Ideal.span {z}*Z.J) (h : Y.certifiesGeometry (Z.fixedIdeal I) z) :
    Y.nextBase.geometricallyIntegral ∧ ((Y.next.fixedIdeal I).map (oldMap Ω₀ Y.A)).IsRadical ∧
      (Y.J'.map (oldMap Ω₀ Y.A)).IsRadical ∧
      (∀ P : PrimeSpectrum (MixedCommonImage.Stage Ω₀ Y.A), P.asIdeal.height ≤ 1 →
        Algebra.IsSmoothAt Ω₀ P.asIdeal) ∧
      (Subring.inclusion Y.inc z * Y.y ≠ 0) ∧
      Y.next.fixedIdeal I = Ideal.span {Subring.inclusion Y.inc z * Y.y} * Y.J' := by
  have hfixed : (Z.fixedIdeal I).map (Subring.inclusion Y.inc) = Y.next.fixedIdeal I :=
    Ideal.map_map (I := I) (Subring.inclusion Z.base.inc) (Subring.inclusion Y.inc)
  obtain ⟨hi,hr,hj,hs⟩ := Y.next_geometry_of_realized (Z.fixedIdeal I) (oldMap Ω₀ Z.base.A z)
    hint h.1 h.2.1
  rw [hfixed] at hr
  have hz' : (z : U) ≠ 0 := fun e => hz (Subtype.ext e)
  exact ⟨hi,hr,hj,hs,fun e => mul_ne_zero hz' Y.y_ne (congrArg Subtype.val e),Y.fixedIdeal_prefix I hpre⟩

/-- The open is chosen after the old affine tags and weights and before the
new constants, coefficients or ratio. The same finite set of residue requests
works for every later choice of weights and tags. -/
theorem exists_selected_geometry_policy {P₀ K : Type*} [CommRing P₀] [IsDomain P₀]
    [IsNoetherianRing P₀] [UniqueFactorizationMonoid P₀] [Algebra P₀ G] [Module.Finite P₀ G]
    [Module.Flat P₀ G] [Algebra P₀ U] [IsScalarTower P₀ G U] [IsNoetherianRing G]
    [Algebra.FinitePresentation Ω₀ G] [Field K] [Algebra G K] [FaithfulSMul G K]
    [Algebra K U] [IsScalarTower G K U] (v : Valuation K ℤᵐ⁰)
    (hinf : ¬Module.Finite Ω₀ G) (hint : Z.base.geometricallyIntegral)
    (hold : ∀ P : PrimeSpectrum G, P.asIdeal.height ≤ 1 → Algebra.IsSmoothAt Ω₀ P.asIdeal)
    (I : Ideal Z.base.A) {r : ℕ} (t z : Z.base.A) (hr : r ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0)
    (hseed : I^r = Ideal.span {t}) (hred : (I.map tA).IsRadical)
    (hprefix : I = Ideal.span {z} * Z.J) :
    ∃ pts : Finset (Z.base.A →+* Ω₀), ∀ (B : Prepared Z.base u), pts ⊆ B.J → ∀ q,
      B.weights.m = ℓ*q →
      MarkedExponents v (algebraMap G K (tA Z.base.endpoint)) (algebraMap G K (tA B.P.w))
        (geometricZeroTail Z B.T) ((algebraMap G K).comp (algebraMap Ω₀ G)) p ℓ q B.weights.n →
      ∃ Δ : MvPolynomial (Fin 4) Ω₀, Δ ≠ 0 ∧ ∀ Y : Selected Z B q Δ,
        Y.certifiesGeometry I z := by
  classical
  let := oldAlgebra Ω₀ Z.base.A
  have inj : Function.Injective tA := fun _ _ h => Subtype.ext (congrArg (fun z : G => (z : U)) h)
  have ht' := (map_ne_zero_iff tA inj).mpr ht
  obtain ⟨pts,hpts⟩ := exists_geometric_residue_requests Z u (tA t) ht'
  refine ⟨pts,?_⟩
  intro B hsub q heq hside
  let a (j : B.T.slots) := tA (B.T.a j)
  have ha : Algebra.adjoin Ω₀ (Set.range a) = ⊤ := geometricTags_generate Z.base u B.T B.θ B.weights.N 0 0
  have hp : (Z.J.map tA)^ℓ = Ideal.span {tA Z.base.endpoint} := by
    rw [← Ideal.map_pow,Z.power,Ideal.map_span,Set.image_singleton]
  have hpre : I.map tA = Ideal.span {tA z} * Z.J.map tA := by
    rw [hprefix,Ideal.map_mul,Ideal.map_span,Set.image_singleton]
  have hH : tA Z.base.endpoint ≠ 0 := (map_ne_zero_iff tA inj).mpr fun h => Z.base.nonzero (congrArg Subtype.val h)
  obtain ⟨Δ,hΔ,hgood⟩ := exists_realized_geometry_open (S := P₀) (E := U)
    Subtype.val_injective hinf hold I (Z.J.map tA) (tA B.P.w) hr hseed ht' hred
    ((map_ne_zero_iff tA inj).mpr hz) hpre (Nat.zero_lt_of_lt B.weights.m_large) heq hp hH
    a ha Subtype.val Subtype.val_injective (fun j => Nat.zero_lt_of_lt (B.T.positive _ j.property))
  exact ⟨Δ,hΔ,fun Y => by
    let cs := (algebraMap Y.K Ω₀) ∘ coordinates Y.coeff
    have hdeg := selected_geometric_degree Z Y v hside
    have hF := MixedIncidence.taggedTail_natDegree_lt a Subtype.val cs B.six (fun j => B.bound _ j.property)
    have hgeom := hgood cs Y.onOpen (Y.y : U) Y.y_ne hF (selected_root_geometric Z Y) hdeg (hpts B hsub Y)
    exact ⟨hdeg,hgeom,Y.arithmeticGeometry_of_realized I (tA z) hint hdeg hgeom⟩⟩

/-- Prepare the arithmetic stage itself, preserving any other finite set of requested points
and all three lower bounds. The old boundary valuation selects the Newton exponents before
the cubic open is evaluated. -/
theorem exists_prepared_geometry {P₀ K ρ : Type*} [CommRing P₀] [IsDomain P₀]
    [IsNoetherianRing P₀] [UniqueFactorizationMonoid P₀] [Algebra P₀ G] [Module.Finite P₀ G]
    [Module.Flat P₀ G] [Algebra P₀ U] [IsScalarTower P₀ G U] [IsNoetherianRing G]
    [Algebra.FinitePresentation Ω₀ G] [Field K] [Algebra G K] [FaithfulSMul G K]
    [Algebra K U] [IsScalarTower G K U] [Fintype ρ] [Algebra.FiniteType ℤ S]
    (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (request : Tags Z.base.A → Requests Z.base) (hℓ : ¬p ∣ ℓ) (v : Valuation K ℤᵐ⁰)
    (hpole : 0 < (v (algebraMap G K (tA Z.base.endpoint))).log)
    (hint : Z.base.geometricallyIntegral)
    (hold : ∀ P : PrimeSpectrum G, P.asIdeal.height ≤ 1 → Algebra.IsSmoothAt Ω₀ P.asIdeal)
    (I : Ideal S) {r : ℕ} (t : S) (z : Z.base.A) (hr : r ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0)
    (hseed : I^r = Ideal.span {t}) (hred : ((Z.fixedIdeal I).map tA).IsRadical)
    (hprefix : Z.fixedIdeal I = Ideal.span {z} * Z.J)
    (firstBound protect : ℕ) (secondBound : ℕ → ℕ) :
    ∃ (B : Prepared Z.base u) (q : ℕ) (Δ : MvPolynomial (Fin 4) Ω₀),
      (request B.T).extraPoints ⊆ B.J ∧ B.J = baseLabels a ha Z.base B.request ∧
      B.request.generatorBound = (request B.T).generatorBound ∧
      B.request.endpointPole = (request B.T).endpointPole ∧
      B.request.extraDegree = (request B.T).extraDegree ∧
      0 < q ∧ B.weights.m = ℓ*q ∧ IdealEndpointTaggedSpecialization.labelPeriod B.P Z.base.k ∣ q ∧
      firstBound < B.weights.m ∧ secondBound q < B.weights.n ∧ B.weights.m*protect < B.weights.m+B.weights.n ∧
      MarkedExponents v (algebraMap G K (tA Z.base.endpoint)) (algebraMap G K (tA B.P.w))
        (geometricZeroTail Z B.T) ((algebraMap G K).comp (algebraMap Ω₀ G)) p ℓ q B.weights.n ∧
      Δ ≠ 0 ∧ ∀ Y : Selected Z B q Δ, Y.certifiesGeometry (Z.fixedIdeal I) z := by
  classical
  have hconst (c : Ω₀) : v (algebraMap G K (algebraMap Ω₀ G c)) ≤ 1 :=
    MixedOrdinarySuccessor.Data.valuation_constants_le_one (ZMod p) ((algebraMap G K).comp (algebraMap Ω₀ G)) v c
  have hinf : ¬Module.Finite Ω₀ G := by
    intro hfin
    let := hfin
    obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ω₀) (K := G)).2 (tA Z.base.endpoint)
    have hv : v (algebraMap G K (tA Z.base.endpoint)) ≠ 0 := by
      intro he
      simp [he] at hpole
    have hle : v (algebraMap G K (tA Z.base.endpoint)) ≤ 1 := hc ▸ hconst c
    exact hpole.not_ge (by simpa using (WithZero.log_le_log hv one_ne_zero).mpr hle)
  have ht' : Subring.inclusion Z.base.inc t ≠ 0 :=
    fun e => ht (Subtype.ext (congrArg (fun z : Z.base.A => (z : U)) e))
  obtain ⟨pts,hpts⟩ := exists_selected_geometry_policy (P₀ := P₀) Z u v hinf hint hold (Z.fixedIdeal I)
    (Subring.inclusion Z.base.inc t) z hr ht' hz (Z.fixedIdeal_pow I hseed) hred hprefix
  let req (T : Tags Z.base.A) : Requests Z.base :=
    {request T with extraPoints := (request T).extraPoints ∪ pts}
  obtain ⟨B,q,hreq,hJ,hq,hm,hper,hm₀,hn₀,hprot,hside⟩ := prepare Z a ha u req hℓ
    ((algebraMap G K).comp tA) v hpole (geometricZeroTail Z)
    ((algebraMap G K).comp (algebraMap Ω₀ G)) hconst firstBound protect secondBound
  have hsub : (request B.T).extraPoints ∪ pts ⊆ B.J := by
    rw [hJ,baseLabels,hreq]
    exact Finset.subset_union_right
  obtain ⟨Δ,hΔ,hgeom⟩ := hpts B (Finset.subset_union_right.trans hsub) q hm hside
  exact ⟨B,q,Δ,Finset.subset_union_left.trans hsub,hJ,(by rw [hreq] : B.request.generatorBound = (request B.T).generatorBound),
    (by rw [hreq] : B.request.endpointPole = (request B.T).endpointPole),(by rw [hreq] : B.request.extraDegree = (request B.T).extraDegree),hq,hm,hper,hm₀,hn₀,hprot,hside,hΔ,hgeom⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalSheets

/-! # Specializing a marked cover inside one ordinary interval -/

universe u

noncomputable section
set_option maxHeartbeats 800000
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IsDedekindDomain
open scoped Polynomial WithZero

variable {Ω κ : Type*} [Field Ω] [Field κ] [IsAlgClosed κ]

/-- Transport the signed presentation of the physical ordinary
normalization through its literal embedding and the rest of the batch. -/
def NormalizedSpacer.of_signed_model {Ω B : Type u} [Field Ω] [CommRing B]
    {A Prep Signed Later : Subring Ω} (old : A ≤ Prep) (first : Prep ≤ Signed)
    (last : Signed ≤ Later) (pure : (Subring.inclusion old).IsIntegral)
    (tail : (Subring.inclusion last).IsIntegral) (ident : B ≃+* Prep) (e : A) (b : B)
    (eb : ident b=Subring.inclusion old e) (F : Polynomial B) {m n : ℕ}
    (hm : 0<m) (hn : F.natDegree<n) (hc : F.coeff 0=1)
    (J : OrdinaryPresentation.Ring b 0 F m n ≃+* Signed)
    (base : J.toRingHom.comp (algebraMap B _)=(Subring.inclusion first).comp ident.toRingHom) :
    NormalizedSpacer A Later e
      (Subring.inclusion last (J (OrdinaryPresentation.endpoint b 0 F m n)))
      (Subring.inclusion last (J (OrdinaryPresentation.ratio b 0 F m n))) where
  prepared := Prep
  old := old
  later := first.trans last
  pureIntegral := pure
  model := B
  identify := ident
  seed := b
  seedValue := eb
  m := m
  n := n
  lower := F
  m_pos := hm
  lower_degree := hn
  constant := hc
  map := (Subring.inclusion last).comp J.toRingHom
  injective := (Subring.inclusion_injective last).comp J.injective
  integral := (J.toRingHom.isIntegral_of_surjective J.surjective).trans _ _ tail
  base := RingHom.ext (fun t => congrArg (Subring.inclusion last) (DFunLike.congr_fun base t))
  endpoint := rfl
  ratio := rfl

/-- The interval containing the chosen firing has three actual
normalizations: immediately before it, immediately after it, and the
one after the remaining batch. The old endpoint used by the request
continues to be the same ambient function throughout. -/
structure FiringInterval (A D : Subring Ω) (e z : A) (x y B C : D) where
  before : Subring Ω
  after : Subring Ω
  old : A ≤ before
  next : before ≤ after
  last : after ≤ D
  tailIntegral : (Subring.inclusion last).IsIntegral
  endpoint : before
  ratio : before
  endpointValue : (endpoint : Ω)=x
  ratioValue : (ratio : Ω)=y
  ordinary : NormalizedSpacer A before e endpoint ratio
  first : after
  second : after
  firstValue : (first : Ω)=B
  secondValue : (second : Ω)=C
  split : ∀ g : before →+* κ, g (Subring.inclusion old z)=0 →
    ∃ α β : after →+* κ, α.comp (Subring.inclusion next)=g ∧ β.comp (Subring.inclusion next)=g ∧
      α first=1 ∧ β second=1

/-- Both cover sheets survive the rest of the finite batch on the
active ordinary branch, fixing the prescribed old geometric point. -/
theorem FiringInterval.branches {A D : Subring Ω} {e z : A} {x y B C : D}
    (W : FiringInterval (κ := κ) A D e z x y B C) (φ : A →+* κ) (he : φ e=0) (hz : φ z=0) :
    ∃ α β : D →+* κ, α.comp (Subring.inclusion (W.old.trans (W.next.trans W.last)))=φ ∧
      β.comp (Subring.inclusion (W.old.trans (W.next.trans W.last)))=φ ∧
      α x=0 ∧ β x=0 ∧ α y≠0 ∧ β y≠0 ∧ α B=1 ∧ β C=1 := by
  obtain ⟨g,_,hg,_,gx,gy,_,_⟩ := W.ordinary.branches φ he
  change g.comp (Subring.inclusion W.old)=φ at hg
  obtain ⟨f,h,hf,hh,fB,hC⟩ := W.split g ((DFunLike.congr_fun hg z).trans hz)
  let last := Subring.inclusion W.last
  obtain ⟨α,hα⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral last
    (Subring.inclusion_injective _) W.tailIntegral f
  obtain ⟨β,hβ⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral last
    (Subring.inclusion_injective _) W.tailIntegral h
  have fa (w : W.before) : α (Subring.inclusion (W.next.trans W.last) w)=g w :=
    (DFunLike.congr_fun hα (Subring.inclusion W.next w)).trans (DFunLike.congr_fun hf w)
  have fb (w : W.before) : β (Subring.inclusion (W.next.trans W.last) w)=g w :=
    (DFunLike.congr_fun hβ (Subring.inclusion W.next w)).trans (DFunLike.congr_fun hh w)
  have x' : Subring.inclusion (W.next.trans W.last) W.endpoint=x := Subtype.ext W.endpointValue
  have y' : Subring.inclusion (W.next.trans W.last) W.ratio=y := Subtype.ext W.ratioValue
  have b' : last W.first=B := Subtype.ext W.firstValue
  have c' : last W.second=C := Subtype.ext W.secondValue
  exact ⟨α,β,RingHom.ext (fun w => (fa (Subring.inclusion W.old w)).trans (DFunLike.congr_fun hg w)),
    RingHom.ext (fun w => (fb (Subring.inclusion W.old w)).trans (DFunLike.congr_fun hg w)),
    x' ▸ (fa _).trans gx,x' ▸ (fb _).trans gx,y' ▸ (fa _).trans_ne gy,y' ▸ (fb _).trans_ne gy,
    b' ▸ (DFunLike.congr_fun hα _).trans fB,c' ▸ (DFunLike.congr_fun hβ _).trans hC⟩

section Orders
variable {k : Type*} [Field k] [Algebra k Ω] [Algebra k[X] Ω] [IsScalarTower k k[X] Ω]
    (E : ℕ →o IntermediateField k Ω) (A : ℕ →o Subring Ω)
    (rings : ∀ n, A n=(normalizedInField (E n)).toSubring)
variable [∀ i, IsDedekindDomain (A i)] (e : ∀ i, A i) (y : ∀ i, A (i+1))
variable (prod : ∀ i, e (i+1)*y i=affineStepMap A i (e i))
    (ordinary : ActiveContinuation.Branches (κ := κ) A e y)

omit [IsAlgClosed κ] in
include prod in
private theorem prolong_active {j : ℕ} (P : SheetPoint (A j) κ) (g : A (j+1) →+* κ)
    (ext : g.comp (affineStepMap A j)=P.hom) (unit : g (y j)≠0) :
    ∃ Q : SheetPoint (A (j+1)) κ, Q.hom=g ∧ ∃ a>0,
      Q.place.intValuation (e (j+1))=P.place.intValuation (e j)^(a:ℕ) ∧
      ∀ w, Q.place.intValuation (affineStepMap A j w)=P.place.intValuation w^a := by
  obtain ⟨Q,hQ,a,ha,all⟩ := P.extend_orders (affineStepMap A j) (Subring.inclusion_injective _) g ext
  have hu : Q.hom (y j)≠0 := hQ ▸ unit
  have hy := (Q.place.intValuation_eq_one_iff_mem_primeCompl (y j)).mpr hu
  have he := congrArg Q.place.intValuation (prod j)
  rw [map_mul,hy,mul_one,all] at he
  exact ⟨Q,hQ,a,ha,he,all⟩

private theorem scale_multiplicity {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : HeightOneSpectrum R) {b : R} (hb : b≠0) (m : ℕ) :
    P.intValuation b ^ m=WithZero.exp (-(m*localMultiplicity P b : ℕ) : ℤ) := by
  rw [P.intValuation_eq_exp_neg_multiplicity hb,← WithZero.exp_nsmul,Int.nsmul_eq_mul,localMultiplicity]
  congr 1
  push_cast
  ring

include rings prod ordinary in
/-- A physical firing within round `j`, reached along the active path
from the prescribed old stage `t`, gives both prolonged rows at exactly
the multiplicities of the original height-one prime. -/
theorem rootRowSheets_of_interval {S : Subring Ω} (F : Finset S) (t j : ℕ) (htj : t ≤ j)
    (B C : A (j+1)) (power : ℕ) (f : S → A t) (ef : ∀ w ∈ F, (f w : Ω)=w)
    (hne : e t≠0) (nf : ∀ w ∈ F, f w≠0)
    (geom : ∀ v : HeightOneSpectrum (A t), ∃ P : SheetPoint (A t) κ, P.place=v)
    (W : FiringInterval (κ := κ) (A j) (A (j+1)) (e j) (Subring.inclusion (A.monotone htj) (e t))
      (e (j+1)) (y j) B C)
    (powerEq : B*C=(Subring.inclusion (A.monotone (htj.trans (Nat.le_succ j))) (e t))^power) :
    RootRowSheets F (normalizedEndpointZeros (e t)) (fun w v => localMultiplicity v (f w))
      (fun v => localMultiplicity v (e t)) E (fun n => (y n:Ω)) (j+1) B power := by
  let incl := Subring.inclusion (A.monotone htj)
  let all := Subring.inclusion (A.monotone (htj.trans (Nat.le_succ j)))
  apply rootRowSheets_of_firing_points E A rings e y prod ordinary F _ _ _ (j+1) power B C (all (e t))
    (fun w => all (f w)) ef powerEq
  intro v hv
  obtain ⟨P,rfl⟩ := geom v
  obtain ⟨J,hJ,d,hd,ve,old⟩ := ActiveContinuation.active_prefix A e y prod ordinary t P hv j htj
  have hz : J.hom (incl (e t))=0 := by
    apply (J.place.intValuation_lt_one_iff_mem _).mp
    rw [old]
    exact pow_lt_one₀ zero_le ((P.place.intValuation_lt_one_iff_mem _).mpr hv) hd.ne'
  obtain ⟨α,β,hα,hβ,αx,βx,αy,βy,αb,βc⟩ := W.branches J.hom hJ hz
  obtain ⟨Q,hQ,a,ha,Qe,Qold⟩ := prolong_active A e y prod J α hα αy
  obtain ⟨R,hR,b,hb,Re,Rold⟩ := prolong_active A e y prod J β hβ βy
  have eqOrder (w : A t) : R.place.intValuation (all w)=P.place.intValuation w^(d*b) := by
    exact (Rold (incl w)).trans (by rw [old,pow_mul])
  refine ⟨Q,R,hQ ▸ αx,hR ▸ βx,hQ ▸ αb.trans_ne one_ne_zero,hR ▸ βc.trans_ne one_ne_zero,
    d*a,Nat.mul_pos hd ha,d*b,Nat.mul_pos hd hb,?_,?_,?_,fun w hw => (eqOrder (f w)).trans
      (scale_multiplicity P.place (nf w hw) _)⟩
  · rw [Qe,ve,← pow_mul,scale_multiplicity _ hne]
  · rw [Re,ve,← pow_mul,scale_multiplicity _ hne]
  · rw [eqOrder,Re,ve,pow_mul]
end Orders

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

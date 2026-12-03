import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalContinuation

/-! # Finite marked points give the sheets required by raw tuple covers -/

universe u

noncomputable section
set_option maxHeartbeats 800000
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain Polynomial
open scoped Polynomial WithZero

section NormalImage
variable {a Ω : Type*} [Field a] [Field Ω] [Algebra a[X] Ω] [Algebra (RatFunc a) Ω]
    [IsScalarTower a[X] (RatFunc a) Ω] (F : IntermediateField (RatFunc a) Ω)

def PhysicalNormalImage : Subalgebra a[X] Ω :=
  (integralClosure a[X] F).map (F.val.restrictScalars a[X])

def physicalNormalEquiv : integralClosure a[X] F ≃ₐ[a[X]] PhysicalNormalImage F :=
  (integralClosure a[X] F).equivMapOfInjective (F.val.restrictScalars a[X]) (F.val.restrictScalars a[X]).injective

theorem mem_physicalNormal {w : Ω} : w ∈ PhysicalNormalImage F ↔ w ∈ F ∧ IsIntegral a[X] w := by
  let j := F.val.restrictScalars a[X]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b.property,hb.map j⟩
  · rintro ⟨hw,hi⟩
    exact ⟨⟨w,hw⟩,(isIntegral_algHom_iff j j.injective).mp hi,rfl⟩
/-- The finite field's affine image is exactly the normalization used
in the tuple-cover valuation statements. -/
theorem physicalNormal_eq_normalized [Algebra a Ω] [IsScalarTower a (RatFunc a) Ω]
    [IsScalarTower a a[X] Ω] :
    (PhysicalNormalImage F).toSubring=(normalizedInField (F.restrictScalars a)).toSubring :=
  SetLike.ext (fun _ => mem_physicalNormal F)

end NormalImage

variable {k Ω κ : Type*} [Field k] [Field Ω] [Algebra k Ω] [Algebra k[X] Ω]
    [IsScalarTower k k[X] Ω] [Field κ]

private theorem scale_exp (n a r : ℕ) :
    (WithZero.exp (-(a*n : ℕ) : ℤ) : ℤᵐ⁰)^r=WithZero.exp (-((a*r)*n : ℕ) : ℤ) := by
  rw [← WithZero.exp_nsmul,Int.nsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- Each closed point of an affine Dedekind curve over a field has a
geometric representative in the chosen algebraically closed extension. -/
theorem SheetPoint.of_heightOne {B : Type*} [CommRing B] [IsDedekindDomain B]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra k κ] [IsAlgClosed κ]
    (P : HeightOneSpectrum B) : ∃ Q : SheetPoint B κ, Q.place=P := by
  let : Field (B ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  let : Module.IsTorsionFree k (B ⧸ P.asIdeal) := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (algebraMap k (B ⧸ P.asIdeal)).injective
  let : Module.Finite k (B ⧸ P.asIdeal) := finite_of_finite_type_of_isJacobsonRing k _
  let j := IsAlgClosed.lift (R := k) (S := B ⧸ P.asIdeal) (M := κ)
  let φ := j.toRingHom.comp (Ideal.Quotient.mk P.asIdeal)
  have h : RingHom.ker φ = P.asIdeal := by
    ext x
    exact (map_eq_zero_iff j j.injective).trans Ideal.Quotient.eq_zero_iff_mem
  exact ⟨⟨φ,h ▸ P.ne_bot⟩,HeightOneSpectrum.ext h⟩

/-- Transport a height-one prime from its field-valued normalization to its
literal image in the common field. -/
def imagePlace {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    (j : A ≃+* B) (P : IsDedekindDomain.HeightOneSpectrum A) : IsDedekindDomain.HeightOneSpectrum B :=
  ⟨P.asIdeal.map j,Ideal.map_isPrime_of_equiv j,fun h => P.ne_bot (j.idealComapOrderIso.symm.injective
    (h.trans j.idealComapOrderIso.symm.map_bot.symm))⟩

theorem localMultiplicity_image {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] (j : A ≃+* B) (P : IsDedekindDomain.HeightOneSpectrum A) (a : A) :
    localMultiplicity (imagePlace j P) (j a)=localMultiplicity P a := by
  let m : Ideal A ≃* Ideal B := {j.idealComapOrderIso.symm.toEquiv with
    map_mul' := fun I J => Ideal.map_mul ..}
  have h := multiplicity_map_eq m (a := P.asIdeal) (b := Ideal.span {a})
  change multiplicity (P.asIdeal.map j) ((Ideal.span {a}).map j)=_ at h
  simpa only [localMultiplicity,imagePlace,Ideal.map_span,Set.image_singleton] using h

/-- A pure preparation, signed ordinary chart and its integral
postordinary cover order in the same ambient field. -/
structure NormalizedSpacer {Ω : Type u} [Field Ω] (A B : Subring Ω) (e : A) (x y : B) where
  prepared : Subring Ω
  old : A ≤ prepared
  later : prepared ≤ B
  pureIntegral : (Subring.inclusion old).IsIntegral
  model : Type u
  [ring : CommRing model]
  identify : model ≃+* prepared
  seed : model
  seedValue : identify seed=Subring.inclusion old e
  m : ℕ
  n : ℕ
  lower : Polynomial model
  m_pos : 0<m
  lower_degree : lower.natDegree<n
  constant : lower.coeff 0=1
  map : OrdinaryPresentation.Ring seed 0 lower m n →+* B
  injective : Function.Injective map
  integral : map.IsIntegral
  base : map.comp (algebraMap model _)=(Subring.inclusion later).comp identify.toRingHom
  endpoint : map (OrdinaryPresentation.endpoint _ _ _ _ _)=x
  ratio : map (OrdinaryPresentation.ratio _ _ _ _ _)=y

attribute [instance] NormalizedSpacer.ring

/-- Arbitrary intervening integral covers and a pure preparation preserve
both ordinary specializations of the prescribed old normalized point. -/
theorem NormalizedSpacer.branches [IsAlgClosed κ] {A B : Subring Ω}
    {e : A} {x y : B} (W : NormalizedSpacer A B e x y) (φ : A →+* κ) (hz : φ e=0) :
    ∃ α β : B →+* κ, α.comp (Subring.inclusion (W.old.trans W.later))=φ ∧
      β.comp (Subring.inclusion (W.old.trans W.later))=φ ∧
      α x=0 ∧ α y≠0 ∧ β y=0 ∧ β x≠0 := by
  let j := Subring.inclusion W.old
  obtain ⟨g,hg⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral
    j (Subring.inclusion_injective _) W.pureIntegral φ
  let φ₀ := g.comp W.identify.toRingHom
  have h₀ : φ₀ W.seed=0 := by
    change g (W.identify W.seed)=0
    rw [W.seedValue]
    exact (DFunLike.congr_fun hg e).trans hz
  obtain ⟨α,β,hα,hβ,ax,ay,by',bx⟩ := ordinary_two_sheets_through_overring W.seed W.lower W.m_pos
    W.lower_degree W.constant W.map W.injective W.integral φ₀ h₀
  rw [W.base] at hα hβ
  have restricts (f : B →+* κ) (h : f.comp ((Subring.inclusion W.later).comp W.identify.toRingHom)=φ₀) :
      f.comp (Subring.inclusion (W.old.trans W.later))=φ := by
    ext a
    have q := DFunLike.congr_fun h (W.identify.symm (j a))
    change f (Subring.inclusion W.later (W.identify (W.identify.symm (j a))))=
      g (W.identify (W.identify.symm (j a))) at q
    rw [W.identify.apply_symm_apply] at q
    exact q.trans (DFunLike.congr_fun hg a)
  exact ⟨α,β,restricts α hα,restricts β hβ,W.endpoint ▸ ax,W.ratio ▸ ay,W.ratio ▸ by',W.endpoint ▸ bx⟩

def affineStepMap {Ω : Type*} [Field Ω] (A : ℕ →o Subring Ω) (i : ℕ) : A i →+* A (i+1) :=
  Subring.inclusion (A.monotone (Nat.le_succ i))

/-- Orders on an old abstract normalization agree with those on the
literal image used by the continuation. -/
theorem mem_imagePlace {B D : Type*} [CommRing B] [IsDedekindDomain B] [CommRing D] [IsDedekindDomain D]
    (j : B ≃+* D) (P : HeightOneSpectrum B) {b : B} (h : b ∈ P.asIdeal) :
    j b ∈ (imagePlace j P).asIdeal := Ideal.mem_map_of_mem j h

/-- Literal affine normalizations of a tower of embedded fields. -/
def affineNormalizations (E : ℕ →o IntermediateField k Ω) : ℕ →o Subring Ω where
  toFun i := (normalizedInField (E i)).toSubring
  monotone' _ _ h _ ha := ⟨E.monotone h ha.1,ha.2⟩

private theorem pair_on_literal_ring {K : IntermediateField k Ω} {R : Subring Ω}
    (eqR : R=(normalizedInField K).toSubring) (z b : R) (v : Valuation R ℤᵐ⁰)
    (r seed ord : ℕ) (hr : 0<r) (le : ∀ a, v a≤1)
    (vz : v z=WithZero.exp (-(r*seed : ℕ) : ℤ)) (vb : v b=WithZero.exp (-(r*ord : ℕ) : ℤ)) :
    NormalizedPairOrders K (z:Ω) b seed ord := by
  subst R
  exact ⟨z.property,b.property,v,r,hr,le,vz,vb⟩

private theorem cover_on_literal_ring {K : IntermediateField k Ω} {R : Subring Ω}
    (eqR : R=(normalizedInField K).toSubring) (t f z B C : R) (v : Valuation R ℤᵐ⁰)
    (r seed ord power : ℕ) (hr : 0<r) (le : ∀ a, v a≤1)
    (vt : v t=WithZero.exp (-(r*seed : ℕ) : ℤ)) (vf : v f=WithZero.exp (-(r*ord : ℕ) : ℤ))
    (vz : v z=WithZero.exp (-(r*seed : ℕ) : ℤ)) (vc : v C=1) (hprod : B*C=z^power) :
    NormalizedCoverOrders K (t:Ω) f B seed ord power := by
  subst R
  exact coverOrders_of_complement_unit t.property f.property z.property B.property C.property v hr le
    vt vf vz vc (congrArg Subtype.val hprod)

variable (E : ℕ →o IntermediateField k Ω) (A : ℕ →o Subring Ω)
    (rings : ∀ n, A n=(normalizedInField (E n)).toSubring)
variable [∀ i, IsDedekindDomain (A i)] (e : ∀ i, A i) (y : ∀ i, A (i+1))
variable (prod : ∀ i, e (i+1)*y i=affineStepMap A i (e i))
    (ordinary : ActiveContinuation.Branches (κ := κ) A e y)

include rings prod ordinary in
/-- A single active specialization controls every later ratio and every
old entry simultaneously. The witnessing normalization is the one just
after the switch. -/
theorem late_pair_of_physical_point (t : ℕ) (P : SheetPoint (A t) κ)
    (hz : P.hom (e t)=0) (f : A t) (seed ord a : ℕ) (ha : 0<a)
    (he : P.place.intValuation (e t)=WithZero.exp (-(a*seed : ℕ) : ℤ))
    (hf : P.place.intValuation f=WithZero.exp (-(a*ord : ℕ) : ℤ))
    (i : ℕ) (hi : t ≤ i) : NormalizedPairOrders (E (i+1)) (y i) f seed ord := by
  obtain ⟨Q,r,hr,hy,old⟩ := ActiveContinuation.switched_orders A e y prod ordinary t P hz i hi
  let j := Subring.inclusion (A.monotone (hi.trans (Nat.le_succ i)))
  apply pair_on_literal_ring (rings (i+1)) (y i) (j f) Q.place.intValuation
    (a*r) seed ord (Nat.mul_pos ha hr) Q.place.intValuation_le_one
  · exact hy.trans (by rw [he,scale_exp])
  · exact (old f).trans (by rw [hf,scale_exp])

include rings prod ordinary in
/-- The terminal-parameter hypothesis in the cover assembly follows from
the old height-one point itself. Its residue embedding fixes its kernel
and its orders are the actual prime multiplicities. -/
theorem terminalSheets_of_old_points {S : Subring Ω} (F : Finset S) (t : ℕ)
    (f : S → A t) (eqf : ∀ b ∈ F, (f b : Ω)=b) (hne : e t≠0)
    (nonzero : ∀ b ∈ F, f b≠0)
    (point : ∀ v : HeightOneSpectrum (A t), ∃ P : SheetPoint (A t) κ, P.place=v) :
    ∀ b ∈ F, ∀ v ∈ normalizedEndpointZeros (e t), ∃ cut, ∀ i ≥ cut,
      ∃ j, NormalizedPairOrders (E j) (y i) (b : Ω) (localMultiplicity v (e t)) (localMultiplicity v (f b)) := by
  intro b hb v hv
  obtain ⟨P,rfl⟩ := point v
  refine ⟨t,fun i hi => ⟨i+1,?_⟩⟩
  rw [← eqf b hb]
  apply late_pair_of_physical_point E A rings e y prod ordinary t P hv (f b) _ _ 1 (by decide) _ _ i hi
  · simpa only [one_mul,localMultiplicity] using P.place.intValuation_eq_exp_neg_multiplicity hne
  · simpa only [one_mul,localMultiplicity] using P.place.intValuation_eq_exp_neg_multiplicity (nonzero b hb)

include rings prod ordinary in
/-- Terminal sheet values for height-one primes of the old affine order's
normalization, before embedding it into the common ambient field. -/
theorem terminalSheets_for_old_normalization {S : Subring Ω} (F : Finset S) (t : ℕ)
    {B : Type*} [CommRing B] [IsDedekindDomain B] (η : B ≃+* A t)
    (z : B) (hz : η z=e t) (f : S → B) (ef : ∀ b ∈ F, (η (f b) : Ω)=b)
    (hne : z≠0) (nonzero : ∀ b ∈ F, f b≠0)
    [Algebra k (A t)] [Algebra.FiniteType k (A t)] [Algebra k κ] [IsAlgClosed κ] :
    ∀ b ∈ F, ∀ v ∈ normalizedEndpointZeros z, ∃ cut, ∀ i ≥ cut,
      ∃ j, NormalizedPairOrders (E j) (y i) (b : Ω) (localMultiplicity v z) (localMultiplicity v (f b)) := by
  have T := terminalSheets_of_old_points E A rings e y prod ordinary F t (fun b => η (f b)) ef
    (hz ▸ (map_ne_zero_iff η η.injective).mpr hne) (fun b hb => (map_ne_zero_iff η η.injective).mpr (nonzero b hb))
    (fun v => SheetPoint.of_heightOne (k := k) v)
  intro b hb v hv
  have H := T b hb (imagePlace η v) (hz ▸ mem_imagePlace η v hv)
  simpa only [← hz,localMultiplicity_image] using H

include rings prod ordinary in
/-- After firing, the late switched sheet measures the full powered
coordinate whenever its complementary coordinate is a unit. All three
old elements are prolonged using a single ramification index. -/
theorem late_cover_of_physical_point (t : ℕ) (P : SheetPoint (A t) κ) (hz : P.hom (e t)=0)
    (f z B C : A t) (seed ord power a : ℕ) (ha : 0<a)
    (he : P.place.intValuation (e t)=WithZero.exp (-(a*seed : ℕ) : ℤ))
    (hf : P.place.intValuation f=WithZero.exp (-(a*ord : ℕ) : ℤ))
    (hseed : P.place.intValuation z=P.place.intValuation (e t))
    (unit : P.hom C≠0) (hproduct : B*C=z^power)
    (i : ℕ) (hi : t ≤ i) : NormalizedCoverOrders (E (i+1)) (y i) f B seed ord power := by
  obtain ⟨Q,r,hr,hy,old⟩ := ActiveContinuation.switched_orders A e y prod ordinary t P hz i hi
  let j := Subring.inclusion (A.monotone (hi.trans (Nat.le_succ i)))
  apply cover_on_literal_ring (rings (i+1)) (y i) (j f) (j z) (j B) (j C) Q.place.intValuation
    (a*r) seed ord power (Nat.mul_pos ha hr) Q.place.intValuation_le_one
  · exact hy.trans (by rw [he,scale_exp])
  · exact (old f).trans (by rw [hf,scale_exp])
  · exact (old z).trans (by rw [hseed,he,scale_exp])
  · exact (old C).trans (by rw [(P.place.intValuation_eq_one_iff_mem_primeCompl C).mpr unit,one_pow])
  · rw [← map_mul,hproduct,map_pow]

include rings prod ordinary in
/-- The two points of one firing suffice for both rows of the cover
assembly. The cutoff is its own stage and the witnesses are its actual
ordinary successors. -/
theorem rootRowSheets_of_firing_points {S : Subring Ω} {ι : Type*}
    (F : Finset S) (V : Set ι) (ord : S → ι → ℕ) (seed : ι → ℕ)
    (t power : ℕ) (B C z : A t) (f : S → A t) (ef : ∀ b ∈ F, (f b : Ω)=b)
    (hprod : B*C=z^power)
    (points : ∀ v ∈ V, ∃ P Q : SheetPoint (A t) κ,
      P.hom (e t)=0 ∧ Q.hom (e t)=0 ∧ P.hom B≠0 ∧ Q.hom C≠0 ∧
      ∃ a>0, ∃ b>0, P.place.intValuation (e t)=WithZero.exp (-(a*seed v : ℕ) : ℤ) ∧
        Q.place.intValuation (e t)=WithZero.exp (-(b*seed v : ℕ) : ℤ) ∧
        Q.place.intValuation z=Q.place.intValuation (e t) ∧
        ∀ w ∈ F, Q.place.intValuation (f w)=WithZero.exp (-(b*ord w v : ℕ) : ℤ)) :
    RootRowSheets F V ord seed E (fun i => (y i : Ω)) t B power := by
  intro v hv
  obtain ⟨P,Q,hP,hQ,hB,hC,a,ha,b,hb,vP,vQ,vz,vf⟩ := points v hv
  refine ⟨⟨t,le_rfl,fun i hi => ⟨i+1,hi.trans (Nat.le_succ i),?_⟩⟩,?_⟩
  · apply late_pair_of_physical_point E A rings e y prod ordinary t P hP B _ _ a ha vP _ i hi
    simpa using (P.place.intValuation_eq_one_iff_mem_primeCompl B).mpr hB
  · intro w hw
    refine ⟨t,le_rfl,fun i hi => ⟨i+1,hi.trans (Nat.le_succ i),?_⟩⟩
    rw [← ef w hw]
    exact late_cover_of_physical_point E A rings e y prod ordinary t Q hQ (f w) z B C _ _ _ b hb vQ
      (vf w hw) vz hC hprod i hi

/-- View both sheets at the height-one zeros of the original raw model
using the ring isomorphism with its embedded normalization. -/
theorem RootRowSheets.of_old_model {B D : Type*} [CommRing B] [IsDedekindDomain B]
    [CommRing D] [IsDedekindDomain D] (η : B ≃+* D) {S : Subring Ω} (F : Finset S)
    (f : S → B) (z : B) (stages : ℕ → IntermediateField k Ω) (r : ℕ → Ω) (t : ℕ) (b : Ω) (power : ℕ)
    (h : RootRowSheets F (normalizedEndpointZeros (η z)) (fun a v => localMultiplicity v (η (f a)))
      (fun v => localMultiplicity v (η z)) stages r t b power) :
    RootRowSheets F (normalizedEndpointZeros z) (fun a v => localMultiplicity v (f a))
      (fun v => localMultiplicity v z) stages r t b power := by
  intro v hv
  simpa only [localMultiplicity_image] using h (imagePlace η v) (mem_imagePlace η v hv)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

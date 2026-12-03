import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalMarkedPoint
import HereditaryAtomicity.PrimeCounterexample.NonnormalPairedFrobenius

/-! # Jet certificates for the two actual arithmetic fields of a physical pure step -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [CharP Ω p] [PerfectRing Ω p]
variable [Algebra (ZMod p) Ω] [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω]

local instance physicalTriangle (K : IntermediateField (RatFunc (ZMod p)) Ω) : IsScalarTower (ZMod p)[X] K Ω :=
  .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply (ZMod p)[X] (RatFunc (ZMod p)) K,← IsScalarTower.algebraMap_apply (RatFunc (ZMod p)) K Ω,
      ← IsScalarTower.algebraMap_apply (ZMod p)[X] (RatFunc (ZMod p)) Ω]

/-- The equalities of subfields, root and weighted coordinate are the
literal outputs of `PhysicalStage.pure_successor`. They give the pointwise
jet needed on the intrinsic ring in `PhysicalStage.ordinary_successor`. -/
theorem realized_pure_slot_noncritical (K K' : IntermediateField (RatFunc (ZMod p)) Ω)
    [IsScalarTower (ZMod p) (ZMod p)[X] K] [IsScalarTower (ZMod p) (ZMod p)[X] K'] [FiniteDimensional (RatFunc (ZMod p)) K]
    [IsDedekindDomain (integralClosure (ZMod p)[X] K)] (O : Subalgebra (ZMod p)[X] K)
    [Module.Finite (ZMod p)[X] O] [IsFractionRing O K] (d : ℕ)
    (field : K'.toSubfield=(geometricRootField p K d).toSubfield)
    (good : ∀ M : MaximalSpectrum O, algebraMap (ZMod p)[X] O X∈M.asIdeal →
      IsIntegrallyClosed (LocalSubring.ofPrime O.toSubring M.asIdeal).toSubring)
    (w b : O) (jets : ∀ (P : Ideal O) [P.IsMaximal], algebraMap (ZMod p)[X] O X∈P →
      Prime (algebraMap O (Localization.AtPrime P) w) ∧ IsUnit (algebraMap O (Localization.AtPrime P) b))
    (u : Ω) (root : u^(p^d)=((w:K):Ω)) (U : integralClosure (ZMod p)[X] K')
    (weighted : ((U:K'):Ω)=((b:K):Ω)*u) (β : integralClosure (ZMod p)[X] K' →ₐ[(ZMod p)] AlgebraicClosure (ZMod p))
    (hz : β (algebraMap (ZMod p)[X] _ X)=0) : ¬ CriticalAt β U := by
  let F := K.restrictScalars (ZMod p)
  let j := IsScalarTower.toAlgHom (ZMod p)[X] K Ω
  let j' := IsScalarTower.toAlgHom (ZMod p)[X] K' Ω
  have maps (a : K) : j a∈F := a.property
  have onto (x : Ω) (hx : x∈F) : ∃ a, j a=x := ⟨(⟨x,hx⟩:K),rfl⟩
  let : Algebra.Smooth (ZMod p) (normalizedInField F) := (normalized_geometry_of_finite_arithmetic p j F maps onto).1
  have nz : algebraMap (ZMod p)[X] K X ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (ZMod p)[X] (RatFunc (ZMod p)) K]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc (ZMod p)) K).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))).mpr Polynomial.X_ne_zero)
  apply noncritical_on_physical_pure_normalization p F d (fun c => ZMod.pow_card_pow c) j j' maps onto
    (fun a => field.le a.property) (fun x hx => ⟨(⟨x,field.ge hx⟩:K'),rfl⟩) O nz good w b jets U _ β hz
  change ((U:K'):Ω)^(p^d)=((b:K):Ω)^(p^d)*((w:K):Ω)
  rw [weighted,mul_pow,root]

omit [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] in
/-- The positive pure depth already contains a pth root of every old
integral function, including the endpoint used as the next ordinary input. -/
theorem old_endpoint_root_on_realized_pure_field (K K' : IntermediateField (RatFunc (ZMod p)) Ω)
    {d : ℕ} (hd : 0<d) (field : K'.toSubfield=(geometricRootField p K d).toSubfield)
    (e : K) (e' : integralClosure (ZMod p)[X] K') (he : ((e':K'):Ω)=(e:Ω)) :
    ∃ a : integralClosure (ZMod p)[X] K', e'=a^p := by
  obtain ⟨t,ht⟩ := (frobeniusEquiv Ω p).surjective (e:Ω)
  change t^p=(e:Ω) at ht
  have hmem : t∈K' := by
    apply field.ge
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    change t^(p^(n+1)) ∈ K
    rw [pow_succ',pow_mul,ht]
    exact K.toSubalgebra.pow_mem e.property (p^n)
  let a : K' := ⟨t,hmem⟩
  have hpa : a^p=(e':K') := Subtype.ext (ht.trans he.symm)
  have ha : IsIntegral (ZMod p)[X] a := (hpa.symm ▸ e'.property).of_pow (Fact.out : p.Prime).pos
  exact ⟨⟨a,ha⟩,Subtype.ext hpa.symm⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

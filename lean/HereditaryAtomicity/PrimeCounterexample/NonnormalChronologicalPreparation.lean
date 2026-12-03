import HereditaryAtomicity.PrimeCounterexample.NonnormalHistorySeparation
import HereditaryAtomicity.PrimeCounterexample.NonnormalEndpointBudget
import HereditaryAtomicity.PrimeCounterexample.NonnormalRequestRoots
import HereditaryAtomicity.PrimeCounterexample.InterleavedPhysicalGeometry
import HereditaryAtomicity.PrimeCounterexample.NonnormalPreparePhysical
import HereditaryAtomicity.PrimeCounterexample.InterleavedOrdinaryModel

/-! # Every request passing the numerical pole test fires on the realized run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

open Polynomial IntermediateField OrdinaryPresentation
open scoped Polynomial IntermediateField WithZero
attribute [local instance] Polynomial.algebra

attribute [local instance] ChronologicalRound.finite

variable {p : ℕ} [hp : Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω] [CharP Ω p] [PerfectRing Ω p]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω] [IsScalarTower (ZMod p)[X] C[X] Ω]
    [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    {stage : ℕ → PhysicalStage p C Ω} (H : ∀ i,PhysicalHistory (stage i) i)
    (steps : ∀ i,ChronologicalRound i (stage i) (stage (i+1)) (H i) (H (i+1)))

/-- The finite batch is exhaustive on all requests meeting the local numerical
size test. The preparation supplies the arithmetic roots, a common marked unit
point, and the noncritical terminal coordinate in its actual affine model. -/
theorem eligible_of_pole_test_and_tangent (i : ℕ) (r : RawRequest i)
    (positive : 0 < (steps i).ordinary.rawLog (steps i).x)
    (tangent : ∀ w : integralClosure (ZMod p)[X] (steps i).ordinary.fields.arithmetic,
      ((w:(steps i).ordinary.fields.arithmetic):Ω)=(((steps i).y:(steps i).ordinary.fields.arithmetic):Ω) →
      ∀ β : integralClosure (ZMod p)[X] (steps i).ordinary.fields.arithmetic →ₐ[ZMod p] AlgebraicClosure (ZMod p),
      β (algebraMap (ZMod p)[X] _ X)=0 → β w≠0 → ¬OrdinaryPresentation.CriticalAt β w)
    (budget : 6 < (r.power:ℚ)*((steps i).ordinary.scale*(steps i).ordinary.rawLog ((steps i).appended.requestEndpoint r))/
      (r.rootPower p:ℚ)) :
    Nonempty (Eligible (steps i).ordinary (steps i).appended.requestEndpoint (steps i).appended.requestBlock r) := by
  let s := steps i
  let O := s.ordinary
  let K := O.fields.arithmetic
  let N := integralClosure (ZMod p)[X] K
  let h := s.appended
  let e := h.requestEndpoint r
  let g := h.requestBlock r
  let : Module.Finite (ZMod p)[X] O.raw := O.finiteRaw
  let : IsScalarTower (ZMod p) (ZMod p)[X] K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨fin,frac,smooth,ded⟩ := physical_normalization_geometry O
  let : Module.Finite (ZMod p)[X] N := fin
  let : IsFractionRing N K := frac
  let : Algebra.Smooth (ZMod p) N := smooth
  let : IsDedekindDomain N := ded
  let : Algebra.FiniteType (ZMod p) N := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType (ZMod p) (ZMod p)[X])
    (inferInstance : Algebra.FiniteType (ZMod p)[X] N)
  have raw : O.raw≤N := fun a ha => (Algebra.IsIntegral.isIntegral (⟨a,ha⟩ : O.raw)).map O.raw.val
  let j := Subalgebra.inclusion raw
  let z := algebraMap (ZMod p)[X] N X
  have zn : z≠0 := by
    intro hz
    have zero : algebraMap (ZMod p)[X] K X=0 := congrArg Subtype.val hz
    rw [IsScalarTower.algebraMap_apply (ZMod p)[X] (RatFunc (ZMod p)) K] at zero
    exact Polynomial.X_ne_zero ((IsFractionRing.injective (ZMod p)[X] (RatFunc (ZMod p)))
      (((algebraMap (RatFunc (ZMod p)) K).injective (zero.trans (map_zero _).symm)).trans (map_zero _).symm))
  have ed : j e ∣ z := _root_.map_dvd j (h.endpoint_dvd_seed r.1.castSucc.castSucc)
  have en : e≠0 := fun eq => zn (by rw [eq,map_zero] at ed; exact zero_dvd_iff.mp ed)
  let V := O.boundary.comap (Subfield.inclusion O.fields.contains)
  have reg (b : N) : 0≤(V (algebraMap N K b)).log := O.nonnegative _ (b.property.map (IsScalarTower.toAlgHom (ZMod p)[X] K Ω))
  have last : h.e (Fin.last (i+1))=s.x := Fin.snoc_last (α := fun _ : Fin (i+2) => O.raw) s.x _
  have nonunit : ¬IsUnit (j (h.e (Fin.last (i+1)))) :=
    nonunit_of_positive_regular_pole V reg (last.symm ▸ positive)
  obtain ⟨β,mark,hy,hunit⟩ := exists_normalized_batch_point H steps i N j.toRingHom nonunit
  let y (a : ℕ) := if ha : a < i+1 then j (h.y ⟨a,ha⟩) else 1
  have eq : j g=r.block y := by
    change j (∏ a ∈ Finset.range (i+1), (if ha : a < i+1 then h.y ⟨a,ha⟩ else 1)^r.exponent a)=_
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro a ha
    simp only [y,dite_eq_left (Finset.mem_range.mp ha),map_pow]
  have ey : y i=j s.y := by
    rw [show y i=if ha : i < i+1 then j (h.y ⟨i,ha⟩) else 1 from rfl,dite_eq_left (Nat.lt_succ_self _)]
    exact congrArg j (Fin.snoc_last (α := fun _ : Fin (i+1) => O.raw) s.y _)
  have hcrit : ¬CriticalAt β (y i) := ey.symm ▸ tangent (j s.y) rfl β mark hy
  have re : ∃ b : N,b^(p*r.rootPower p)=j e := by
    let a := (H i).e r.1.castSucc
    obtain ⟨b,hb⟩ := s.request_old_root r a
    have id := (historical_endpoint H steps i r.1.castSucc).trans (request_endpoint H steps i r).symm
    exact ⟨b,Subtype.ext (Subtype.ext (hb.trans id))⟩
  have ry (a : ℕ) (ha : a < i) : ∃ b : N,b^(p*r.rootPower p)=y a := by
    obtain ⟨b,hb⟩ := s.request_old_root r ((H i).y ⟨a,ha⟩)
    have id := (historical_ratio H steps i ⟨a,ha⟩).trans
      ((historical_ratio H steps (i+1) ⟨a,ha.trans (Nat.lt_succ_self _)⟩).symm.trans (s.stored_y _))
    refine ⟨b,?_⟩
    rw [show y a=j (h.y ⟨a,ha.trans (Nat.lt_succ_self _)⟩) by simp only [y,dite_eq_left (ha.trans (Nat.lt_succ_self _))]]
    exact Subtype.ext (Subtype.ext (hb.trans id))
  obtain ⟨a,he,hh⟩ := eligible_of_marked_block O r e g en N raw z zn ed y eq re ry β
    (eq ▸ hunit r) hcrit budget
  exact ⟨⟨a,he,hh⟩⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover.PhysicalRun

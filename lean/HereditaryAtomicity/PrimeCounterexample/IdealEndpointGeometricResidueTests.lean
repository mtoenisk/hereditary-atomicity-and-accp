import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricTests
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
import HereditaryAtomicity.PrimeCounterexample.MixedCommonImage
import HereditaryAtomicity.PrimeCounterexample.MixedIncidenceCharts

/-! # Selected marked sheets at the geometric prime divisors

The geometric divisor can split after the constants grow. We reserve one
arithmetic ring map for each geometric component before selecting the cubic.
Monicity then detects separability on that component from its reserved point.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open AffinePerfection Polynomial MixedAdaptiveTower MixedConstantChoice MixedOrdinary
  MixedSpecialization IdealEndpointFibreDegrees IdealEndpointTaggedSpecialization
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {i ℓ s q : ℕ} {u : Fin s → S} {Z : Stage p S ℓ i}
    {B : Prepared Z.base u} {Δ : MvPolynomial (Fin 4) (ConstantClosure p)}

local notation "Geom" => ConstantClosure p

/-- A registered label certifies the actual weighted branch at a prime of
the coefficient-enlarged affine stage. The specialised cubic uses the selected
constants in Geom, even if the residue polynomial splits over Geom. -/
theorem Selected.geometric_residue_tests (Y : Selected Z B q Δ)
    {C : Type*} [CommRing C] [Nontrivial C] [Algebra Geom C] (t : Z.base.A →+* C)
    (P : Ideal C) [P.IsPrime] (v : C →ₐ[Geom] Geom) (hv : P ≤ RingHom.ker v.toRingHom)
    (hreq : v.toRingHom.comp t ∈ B.J) (hbranch : v (t B.P.e) = 0 ↔ t B.P.e ∈ P) :
    let F := taggedTail (fun j : B.T.slots => t (B.T.a j)) Subtype.val
      (Y.coeff.1 : Geom) (Y.coeff.2.1 : Geom) (Y.coeff.2.2.1 : Geom) (Y.coeff.2.2.2 : Geom)
    let f := algebraMap C P.ResidueField
    (f (t B.P.e) = 0 → f (t B.P.w) - (F.map f).coeff 0 ≠ 0 ∧ (B.weights.m : P.ResidueField) ≠ 0) ∧
      (protectedPolynomial (f (t B.P.e)) (f (t B.P.e)) (f (t B.P.w)) (F.map f)
        B.weights.m B.weights.n q).Separable := by
  classical
  let c := Y.coeff
  let a (j : B.T.slots) := t (B.T.a j)
  let T := taggedTail a Subtype.val (c.1 : Geom) (c.2.1 : Geom) (c.2.2.1 : Geom) (c.2.2.2 : Geom)
  let l : B.P.points := ⟨v.toRingHom.comp t,hreq⟩
  let D := coords B.P Y.K {l.val}
  let φ : D →+* Geom := algebraMap D Geom
  let : Algebra Y.K C := ((algebraMap Geom C).comp (algebraMap Y.K Geom)).toAlgebra
  have hc (b : Y.K) : φ (algebraMap Y.K D b) = v (algebraMap Y.K C b) := by
    change (b : Geom) = v (algebraMap Geom C (b : Geom))
    exact (v.commutes b.val).symm
  have hco (b : Y.K) : algebraMap Y.K C b = algebraMap Geom C (b : Geom) := rfl
  have hmap := map_markedSheet_at_probe B.P Y.K c B.weights.m B.weights.n q l t v.toRingHom φ
    (fun _ => rfl) hc
  have hsep := (Y.protected_at l).2.1.map (f := φ)
  change ((markedSheet B.P Y.K c B.weights.m B.weights.n q l).map φ).Separable at hsep
  rw [hmap] at hsep
  have hT : (taggedTail (fun j : B.P.slots => t (B.P.tags j)) Subtype.val
      c.1 c.2.1 c.2.2.1 c.2.2.2) = T := by
    change taggedTail a Subtype.val c.1 c.2.1 c.2.2.1 c.2.2.2 = _
    simp only [T,taggedTail,MixedOrdinary.cubic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,hco]
  have sep : (protectedPolynomial (v.toRingHom (t B.P.e)) (v.toRingHom (t B.P.e)) (v.toRingHom (t B.P.w))
      (T.map v.toRingHom) B.weights.m B.weights.n q).Separable := by simpa only [hT] using hsep
  have deg : T.natDegree < B.weights.n :=
    MixedIncidence.taggedTail_natDegree_lt a Subtype.val ![(c.1 : Geom),c.2.1,c.2.2.1,c.2.2.2]
      B.six (fun j => B.bound _ j.property)
  have hav : (c.1 : Geom) ≠ v (t B.P.w) := by
    intro h
    apply Y.avoid
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨v.toRingHom.comp t,hreq,h.symm⟩
  have ht₀ : T.coeff 0 = algebraMap Geom C (c.1 : Geom) :=
    taggedTail_coeff_zero a Subtype.val (fun j => Nat.zero_lt_of_lt (B.T.positive j j.property)) ..
  have hc0 : (T.map v.toRingHom).coeff 0 = (c.1 : Geom) := by
    rw [coeff_map,ht₀]
    exact v.commutes _
  exact generic_separable_protected P v.toRingHom hv (t B.P.e) (t B.P.w) T deg hbranch
    (fun _ => ⟨by rw [hc0]; exact sub_ne_zero.mpr hav.symm,
      fun h => B.weights.tame ((CharP.cast_eq_zero_iff Geom p _).mp h)⟩) sep

/-- Before choosing any cubic parameters, reserve finitely many old affine
evaluations for all geometric height-one zeros of a fixed nonzero seed
element. The resulting generic tests apply directly to the literal geometric
coefficient stage used in `exists_realized_geometry_open`. -/
theorem exists_geometric_residue_requests (Z : Stage p S ℓ i) (u : Fin s → S)
    [IsNoetherianRing (MixedCommonImage.Stage Geom Z.base.A)]
    [Algebra.FiniteType Geom (MixedCommonImage.Stage Geom Z.base.A)]
    (t₀ : MixedCommonImage.Stage Geom Z.base.A) (ht₀ : t₀ ≠ 0) :
    ∃ pts : Finset (Z.base.A →+* Geom), ∀ (B : Prepared Z.base u), pts ⊆ B.J →
      ∀ {q : ℕ} {Δ : MvPolynomial (Fin 4) Geom} (Y : Selected Z B q Δ)
        (P : HeightOnePoint (MixedCommonImage.Stage Geom Z.base.A)), t₀ ∈ P.val.asIdeal →
        let t := MixedCommonImage.oldMap Geom Z.base.A
        let F := taggedTail (fun j : B.T.slots => t (B.T.a j)) Subtype.val
          (Y.coeff.1 : Geom) (Y.coeff.2.1 : Geom) (Y.coeff.2.2.1 : Geom) (Y.coeff.2.2.2 : Geom)
        let f := algebraMap (MixedCommonImage.Stage Geom Z.base.A) P.val.asIdeal.ResidueField
        (f (t B.P.e) = 0 → f (t B.P.w) - (F.map f).coeff 0 ≠ 0 ∧ (B.weights.m : P.val.asIdeal.ResidueField) ≠ 0) ∧
          (protectedPolynomial (f (t B.P.e)) (f (t B.P.e)) (f (t B.P.w)) (F.map f)
            B.weights.m B.weights.n q).Separable := by
  let C := MixedCommonImage.Stage Geom Z.base.A
  let t := MixedCommonImage.oldMap Geom Z.base.A
  let zeros := MixedDivisorMarking.seedZeros C t₀
  obtain ⟨pts,h⟩ := MixedDivisorProbes.finite_arithmetic_requests (k := Geom) (Ω := Geom)
    t zeros (t Z.base.endpoint)
  refine ⟨pts,fun B hsub _ _ Y P hP => ?_⟩
  have hmem : P ∈ zeros := (MixedDivisorMarking.mem_seedZeros P t₀).mpr ⟨ht₀,hP⟩
  obtain ⟨v,hv,hvP,hb⟩ := h P hmem
  exact Y.geometric_residue_tests t P.val.asIdeal v hvP (hsub hv) hb

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

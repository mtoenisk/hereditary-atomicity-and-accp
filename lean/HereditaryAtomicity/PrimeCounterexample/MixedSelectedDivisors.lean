import HereditaryAtomicity.PrimeCounterexample.MixedDivisorProbeLifts
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
import HereditaryAtomicity.PrimeCounterexample.MixedIncidenceCharts
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreRamification
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointUnion

/-! # The selected cubic protects the generic points tested by its finite list -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open Polynomial MixedSpecialization MixedConstantChoice OrdinaryPresentation
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {s i : ℕ} {u : Fin s → S} {Z : State p S i} {B : Prepared Z u}
    {H : MvPolynomial (Fin 4) (ConstantClosure p)} (Y : Selected B H)

private theorem fibre_map {K E : Type*} [Field K] [Field E] (φ : K →+* E) {ι : Type*} [Fintype ι]
    (e w : K) (h : ι → K) (slot : ι → ℕ) (c₀ c₁ c₂ c₃ : K) (m n : ℕ) :
    (taggedFibre e w h slot c₀ c₁ c₂ c₃ m n).map φ =
      taggedFibre (φ e) (φ w) (φ ∘ h) slot (φ c₀) (φ c₁) (φ c₂) (φ c₃) m n := by
  classical
  by_cases he : e = 0
  · simp [taggedFibre,he,endpointZeroPolynomial,MixedOrdinary.taggedTail,MixedOrdinary.cubic,Polynomial.map_sum]
  · have hne := (map_ne_zero_iff φ φ.injective).mpr he
    simp [taggedFibre,he,hne,ratioEliminant,MixedOrdinary.taggedTail,MixedOrdinary.cubic,Polynomial.map_sum]

/-- The finite-field irreducibility supplied by the selector gives geometric
separability at each of the actually requested evaluations. -/
theorem Selected.probe_separable (v : B.J) :
    (taggedFibre (v.val Z.endpoint) (v.val B.P.w) (fun j : B.T.slots => v.val (B.T.a j)) Subtype.val
      (Y.coeff.1 : ConstantClosure p) Y.coeff.2.1 Y.coeff.2.2.1 Y.coeff.2.2.2 B.weights.m B.weights.n).Separable := by
  classical
  let E := coords B.P Y.K {v.val}
  let := Y.finiteK
  let : Finite Y.K := Module.finite_of_finite Z.k
  let : Algebra.IsIntegral Z.k (ConstantClosure p) := ⟨fun x => (Algebra.IsIntegral.isIntegral (R := ZMod p) x).tower_top⟩
  let : Module.Finite Y.K E := IntermediateField.finiteDimensional_adjoin
    fun x _ => (Algebra.IsIntegral.isIntegral (R := Z.k) x).tower_top
  let : Finite E := Module.finite_of_finite Y.K
  have h := (PerfectField.separable_of_irreducible (Y.irreducible v)).map (f := algebraMap E (ConstantClosure p))
  unfold sheet at h
  rw [fibre_map] at h
  exact h

/-- The lower polynomial as it actually occurs on a model with the new constants. -/
def Selected.probeTail {C : Type*} [CommRing C] [Algebra Y.K C] (t : Z.A →+* C) : C[X] :=
  MixedOrdinary.taggedTail (fun j : B.T.slots => t (B.T.a j)) Subtype.val
    Y.coeff.1 Y.coeff.2.1 Y.coeff.2.2.1 Y.coeff.2.2.2

/-- The two generic chart conditions used by the norm-excess and radicality estimates. -/
def Selected.protectedCharts {C : Type*} [CommRing C] [Algebra Y.K C]
    (t : Z.A →+* C) (P : Ideal C) [P.IsPrime] : Prop :=
  let π := algebraMap C P.ResidueField
  let e := π (t Z.endpoint)
  let w := π (t B.P.w)
  let F := (Y.probeTail t).map π
  (e = 0 → w - F.coeff 0 ≠ 0 ∧ (B.weights.m : P.ResidueField) ≠ 0 ∧
      (endpointZeroPolynomial w F B.weights.n).Separable) ∧
    (e ≠ 0 → (ratioEliminant e w F B.weights.m B.weights.n).Separable)

/-- A requested point certifies that the height-one ideal stays radical in
the actual affine presentation, over any intermediate field of constants. -/
theorem Selected.radical_at_probe {C : Type*} [CommRing C] [IsDomain C] [Algebra Y.K C]
    (t : Z.A →+* C) (P : Ideal C) [P.IsPrime] (v : C →+* ConstantClosure p)
    (hv : P ≤ RingHom.ker v) (hc : v.comp (algebraMap Y.K C) = Y.K.val.toRingHom)
    (hreq : v.comp t ∈ B.J) (he : v (t Z.endpoint) = 0 ↔ t Z.endpoint ∈ P)
    (he₀ : t Z.endpoint ≠ 0) :
    Y.protectedCharts t P ∧ (P.map (algebraMap C (Ring (t Z.endpoint) (t B.P.w) (Y.probeTail t) B.weights.m B.weights.n))).IsRadical := by
  classical
  let c := Y.coeff
  let F := Y.probeTail t
  let h (j : B.T.slots) := v (t (B.T.a j))
  let u' : B.J := ⟨v.comp t,hreq⟩
  have hs := Y.probe_separable u'
  have deg : F.natDegree < B.weights.n := MixedIncidence.taggedTail_natDegree_lt
    (fun j : B.T.slots => t (B.T.a j)) Subtype.val ![c.1,c.2.1,c.2.2.1,c.2.2.2] B.six (fun j => B.bound _ j.property)
  have hF : F.map v = MixedOrdinary.taggedTail h Subtype.val (c.1 : ConstantClosure p) (c.2.1 : ConstantClosure p)
      (c.2.2.1 : ConstantClosure p) (c.2.2.2 : ConstantClosure p) := by
    have scalar (a : Y.K) : v (algebraMap Y.K C a) = (a : ConstantClosure p) := DFunLike.congr_fun hc a
    simp [F,Selected.probeTail,MixedOrdinary.taggedTail,MixedOrdinary.cubic,Polynomial.map_sum,h,scalar,c]
  change (taggedFibre (v (t Z.endpoint)) (v (t B.P.w)) h Subtype.val
      (c.1 : ConstantClosure p) (c.2.1 : ConstantClosure p) (c.2.2.1 : ConstantClosure p)
      (c.2.2.2 : ConstantClosure p) B.weights.m B.weights.n).Separable at hs
  have az : (c.1 : ConstantClosure p) ≠ v (t B.P.w) := by
    intro hz
    apply Y.avoid
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨v.comp t,hreq,hz.symm⟩
  have tests := MixedDivisorProbes.generic_residue_tests P v hv (t Z.endpoint) (t B.P.w) F deg he (m := B.weights.m)
    (fun hz => by
      refine ⟨?_,fun eq => B.weights.tame ((CharP.cast_eq_zero_iff (ConstantClosure p) p _).mp eq),?_⟩
      · rw [hF,MixedOrdinary.taggedTail_coeff_zero h Subtype.val (fun j => Nat.zero_lt_of_lt (B.T.positive j j.property))]
        exact sub_ne_zero.mpr az.symm
      · simpa [taggedFibre,hz,hF] using hs)
    (fun hne => by simpa [taggedFibre,hne,hF] using hs)
  refine ⟨tests,?_⟩
  let A := Ring (t Z.endpoint) (t B.P.w) F B.weights.m B.weights.n
  have hm : 0 < B.weights.m := Nat.zero_lt_of_lt B.weights.m_large
  let : Module.Free C A := .of_basis (signedBasis _ _ F he₀ hm deg)
  let : IsReduced (TensorProduct C P.ResidueField A) :=
    OrdinaryFibreRamification.reduced_specialization _ _ F hm deg tests.1 tests.2
  exact IdealEndpointUnion.map_prime_isRadical_of_reduced_generic_fibre P

/-- Transport a reduced ideal fibre along the old-ring-linear equivalence
between the ordinary presentation and the selected common subring. -/
theorem radical_of_model {A C D : Type*} [CommRing A] [CommRing C] [CommRing D]
    [Algebra A C] [Algebra A D] (E : C ≃ₐ[A] D) (P : Ideal A)
    (h : (P.map (algebraMap A C)).IsRadical) : (P.map (algebraMap A D)).IsRadical := by
  have eq : E.toRingEquiv.toRingHom.comp (algebraMap A C) = algebraMap A D := RingHom.ext E.commutes
  rw [← eq, ← Ideal.map_map]
  change ((P.map (algebraMap A C)).map (E.toRingEquiv : C →+* D)).IsRadical
  rw [Ideal.map_comap_of_equiv E.toRingEquiv]
  exact h.comap _

/-- Fix the actual finite requests before choosing the parameters. Every
subsequent selected ordinary step preserves every marked divisor over the
eventual constant field, regardless of which algebraic subfield it is. -/
theorem exists_protecting_requests {T G : Type*} [CommRing T] [Nontrivial T]
    [CommRing G] [IsDomain G] [IsNoetherianRing G] [Algebra T G] [FaithfulSMul T G]
    [Algebra (ConstantClosure p) G] [Algebra.FiniteType (ConstantClosure p) G]
    (j : Z.A →+* G) (enum : ℕ → T) :
    ∃ points : Finset (Z.A →+* ConstantClosure p), ∀ (B : Prepared Z u), points ⊆ B.J →
      ∀ (H : MvPolynomial (Fin 4) (ConstantClosure p)) (Y : Selected B H)
        (C : Type) [CommRing C] [IsDomain C] [IsNoetherianRing C] [Algebra T C]
        [FaithfulSMul T C] [Algebra C G] [IsScalarTower T C G] [FaithfulSMul C G]
        [Algebra.IsIntegral C G] [Algebra Y.K C] (t : Z.A →+* C),
        (algebraMap C G).comp t = j →
        (∀ c : Y.K, algebraMap C G (algebraMap Y.K C c) = algebraMap (ConstantClosure p) G c.val) →
        t Z.endpoint ≠ 0 → ∀ P ∈ MixedDivisorMarking.marked C enum i,
          Y.protectedCharts t P.val.asIdeal ∧ (P.val.asIdeal.map (algebraMap C (Ring (t Z.endpoint) (t B.P.w) (Y.probeTail t)
            B.weights.m B.weights.n))).IsRadical := by
  obtain ⟨points,probes⟩ := MixedDivisorProbes.finite_requests_for_submodels
    (k := ConstantClosure p) (Ω := ConstantClosure p) j enum i Z.endpoint
  refine ⟨points,fun B hpts H Y C _ _ _ _ _ _ _ _ _ _ t ht hK he₀ P hP => ?_⟩
  obtain ⟨b,hreq,hv,he⟩ := probes C t ht P hP
  let v := b.toRingHom.comp (algebraMap C G)
  apply Y.radical_at_probe t P.val.asIdeal v hv _ (hpts hreq) he he₀
  ext c
  change b (algebraMap C G (algebraMap Y.K C c)) = c.val
  exact (congrArg b (hK c)).trans (b.commutes c.val)

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

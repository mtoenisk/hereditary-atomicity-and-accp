import HereditaryAtomicity.PrimeCounterexample.MixedSelectedDivisors
import HereditaryAtomicity.PrimeCounterexample.MixedProtectedSeed

/-! # Schedule the endpoint hypersurface together with the finite divisor probes -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open MixedDivisorMarking OrdinaryPresentation

variable {p : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U] {S : Subring U}
    {s i : ℕ} (Z : State p S i) (u : Fin s → S)
    {T G : Type} [CommRing T] [Nontrivial T] [CommRing G] [IsDomain G] [IsNoetherianRing G]
    [Algebra T G] [FaithfulSMul T G] [Algebra (ConstantClosure p) G] [Algebra.FiniteType (ConstantClosure p) G]
    (j : Z.A →+* G) (enum : ℕ → T) (z : T)

/-- These maps can be placed directly in the scheduler's extraPoints field. -/
def divisorRequests : Finset (Z.A →+* ConstantClosure p) :=
  (exists_protecting_requests (Z := Z) (u := u) j (prependSeed z enum)).choose

/-- With the actual scheduler's list equality, the finite request protects the
original endpoint along with every ordinary zero in the enumerated prefix. -/
theorem divisorRequests_spec {ρ : Type*} [Fintype ρ] (a : ρ → S) (hgen : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (B : Prepared Z u) (hreq : divisorRequests Z u j enum z ⊆ B.request.extraPoints)
    (hJ : B.J = baseLabels a hgen Z B.request) {H : MvPolynomial (Fin 4) (ConstantClosure p)}
    (Y : Selected B H) (C : Type) [CommRing C] [IsDomain C] [IsNoetherianRing C]
    [Algebra T C] [FaithfulSMul T C] [Algebra C G] [IsScalarTower T C G] [FaithfulSMul C G]
    [Algebra.IsIntegral C G] [Algebra Y.K C] (t : Z.A →+* C) (ht : (algebraMap C G).comp t = j)
    (hK : ∀ c : Y.K, algebraMap C G (algebraMap Y.K C c) = algebraMap (ConstantClosure p) G c.val)
    (he : t Z.endpoint ≠ 0) :
    (∀ P ∈ marked C (prependSeed z enum) i,
      Y.protectedCharts t P.val.asIdeal ∧
      (P.val.asIdeal.map (algebraMap C (Ring (t Z.endpoint) (t B.P.w) (Y.probeTail t) B.weights.m B.weights.n))).IsRadical) ∧
    (z ≠ 0 → IsRadical (algebraMap T C z) →
      IsRadical (algebraMap C (Ring (t Z.endpoint) (t B.P.w) (Y.probeTail t) B.weights.m B.weights.n)
        (algebraMap T C z))) := by
  classical
  have pts : divisorRequests Z u j enum z ⊆ B.J := by
    rw [hJ]
    exact fun v hv => Finset.mem_union_right _ (hreq hv)
  have marks := (exists_protecting_requests (Z := Z) (u := u) j (prependSeed z enum)).choose_spec B pts H Y C t ht hK he
  refine ⟨marks, fun hz hr => ?_⟩
  let D := Ring (t Z.endpoint) (t B.P.w) (Y.probeTail t) B.weights.m B.weights.n
  have hm : 0 < B.weights.m := Nat.zero_lt_of_lt B.weights.m_large
  have hd : (Y.probeTail t).natDegree < B.weights.n := MixedIncidence.taggedTail_natDegree_lt
    (fun h : B.T.slots => t (B.T.a h)) Subtype.val ![Y.coeff.1,Y.coeff.2.1,Y.coeff.2.2.1,Y.coeff.2.2.2]
    B.six (fun h => B.bound _ h.property)
  let : Module.Free C D := .of_basis (signedBasis _ _ (Y.probeTail t) he hm hd)
  exact seed_radical_successor z hz enum i hr (fun P hP => (marks P hP).2)

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

import HereditaryAtomicity.PrimeCounterexample.MixedDivisorMarking
import HereditaryAtomicity.PrimeCounterexample.MixedTangentLineMap
import HereditaryAtomicity.PrimeCounterexample.CurveFirstStep
import HereditaryAtomicity.CharTwoCounterexample.EndpointFibres

/-! # Testing a protected divisor at a single geometric closed point

A finite affine model has a closed geometric point on each protected prime
divisor where the endpoint has the same vanishing status as at its generic
point. The separability of either monic ordinary fibre polynomial there
certifies separability at that generic point.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedDivisorProbes

open AffinePerfection Polynomial OrdinaryPresentation
open scoped Polynomial

noncomputable section

/-- Find a geometric point on a prescribed divisor, away from a given
nonvanishing function. The residue fields of the closed points may be finite
extensions of the coefficient field. -/
theorem exists_probe {k A Ω : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (P : Ideal A) [P.IsPrime] (a : A) (ha : a ∉ P) :
    ∃ v : A →ₐ[k] Ω, P ≤ RingHom.ker v.toRingHom ∧ v a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have hra : a ∉ P.jacobson := by rwa [← P.radical_eq_jacobson, (inferInstance : P.IsPrime).isRadical.radical]
  obtain ⟨M,hPM,hm⟩ : ∃ M : Ideal A, (P ≤ M ∧ M.IsMaximal) ∧ a ∉ M := by
    by_contra hn
    apply hra
    apply Ideal.mem_sInf.mpr
    intro I hI
    by_contra hx
    exact hn ⟨I,hI,hx⟩
  let : M.IsMaximal := hPM.2
  let : Field (A ⧸ M) := Ideal.Quotient.field M
  let : Module.Finite k (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing k _
  let j : A ⧸ M →ₐ[k] Ω := IsAlgClosed.lift
  refine ⟨j.comp (Ideal.Quotient.mkₐ k M),fun x hx => ?_, ?_⟩
  · change j (Ideal.Quotient.mk M x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hPM.1 hx),map_zero]
  · change j (Ideal.Quotient.mk M a) ≠ 0
    exact (map_ne_zero_iff _ j.injective).mpr (Ideal.Quotient.eq_zero_iff_mem.not.mpr hm)

/-- The two ordinary charts are selected by exactly the same endpoint test
at a chosen closed point and at its divisor's generic point. -/
theorem exists_endpoint_probe {k A Ω : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (P : Ideal A) [P.IsPrime] (e : A) :
    ∃ v : A →ₐ[k] Ω, P ≤ RingHom.ker v.toRingHom ∧ (v e = 0 ↔ e ∈ P) := by
  by_cases he : e ∈ P
  · obtain ⟨v,hv,_⟩ := exists_probe (k := k) (Ω := Ω) P 1 (Ideal.one_notMem P)
    exact ⟨v,hv,iff_of_true (hv he) he⟩
  · obtain ⟨v,hv,h⟩ := exists_probe (k := k) (Ω := Ω) P e he
    exact ⟨v,hv,iff_of_false h he⟩

/-- Finite extra requests on the *arithmetic* ring, as required before
choosing the next coefficients. The geometric points on the selected prime
components restrict to the actual arithmetic embeddings in this list. -/
theorem finite_arithmetic_requests {k A B Ω : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (j : A →+* B) (s : Finset (HeightOnePoint B)) (e : B) :
    ∃ points : Finset (A →+* Ω), ∀ P ∈ s, ∃ v : B →ₐ[k] Ω,
      v.toRingHom.comp j ∈ points ∧ P.val.asIdeal ≤ RingHom.ker v.toRingHom ∧ (v e = 0 ↔ e ∈ P.val.asIdeal) := by
  classical
  choose v hv using fun P : s => exists_endpoint_probe (k := k) (Ω := Ω) P.val.val.asIdeal e
  refine ⟨Finset.univ.image (fun P : s => (v P).toRingHom.comp j),fun P hP => ?_⟩
  exact ⟨v ⟨P,hP⟩,Finset.mem_image.mpr ⟨⟨P,hP⟩, Finset.mem_univ _,rfl⟩,hv ⟨P,hP⟩⟩

/-- A monic polynomial separable at a point of a prime divisor is separable
over the divisor's own residue function field. -/
theorem generic_separable {A Ω : Type*} [CommRing A] [Field Ω] (P : Ideal A) [P.IsPrime]
    (v : A →+* Ω) (hv : P ≤ RingHom.ker v) (F : A[X]) (hF : F.Monic) (hs : (F.map v).Separable) :
    (F.map (algebraMap A P.ResidueField)).Separable := by
  let j := Ideal.Quotient.lift P v hv
  let π := Ideal.Quotient.mk P
  let ι := algebraMap (A ⧸ P) P.ResidueField
  have h := MixedTangentLineMap.separable_of_separable_specialization (hF.map π) j ι
    (IsFractionRing.injective (A ⧸ P) P.ResidueField) (show ((F.map π).map j).Separable by
      rw [Polynomial.map_map]; exact hs)
  rw [Polynomial.map_map] at h
  exact h

private theorem mapEndpoint {A K : Type*} [CommRing A] [CommRing K]
    (w : A) (F : A[X]) (n : ℕ) (φ : A →+* K) :
    (endpointZeroPolynomial w F n).map φ = endpointZeroPolynomial (φ w) (F.map φ) n := by
  simp [endpointZeroPolynomial]

/-- Both protected generic chart tests follow from a single old closed point.
Only the nonzero-chart polynomial is tested when the endpoint is nonzero. -/
theorem generic_residue_tests {A Ω : Type*} [CommRing A] [Nontrivial A] [Field Ω]
    (P : Ideal A) [P.IsPrime] (v : A →+* Ω) (hv : P ≤ RingHom.ker v) (e w : A) (F : A[X]) {m n : ℕ}
    (hF : F.natDegree < n) (he : v e = 0 ↔ e ∈ P)
    (hzero : v e = 0 → v w - (F.map v).coeff 0 ≠ 0 ∧ (m : Ω) ≠ 0 ∧
      (endpointZeroPolynomial (v w) (F.map v) n).Separable)
    (hnonzero : v e ≠ 0 → (ratioEliminant (v e) (v w) (F.map v) m n).Separable) :
    let π := algebraMap A P.ResidueField
    (π e = 0 → π w - (F.map π).coeff 0 ≠ 0 ∧ (m : P.ResidueField) ≠ 0 ∧
      (endpointZeroPolynomial (π w) (F.map π) n).Separable) ∧
    (π e ≠ 0 → (ratioEliminant (π e) (π w) (F.map π) m n).Separable) := by
  let π := algebraMap A P.ResidueField
  have live (x : A) (h : v x ≠ 0) : π x ≠ 0 := fun hz => h (hv (Ideal.algebraMap_residueField_eq_zero.mp hz))
  constructor
  · intro hz
    obtain ⟨hconst,hm,hsep⟩ := hzero (he.mpr (Ideal.algebraMap_residueField_eq_zero.mp hz))
    refine ⟨?_, ?_, ?_⟩
    · simpa [coeff_map] using live (w - F.coeff 0) (by simpa [coeff_map] using hconst)
    · simpa using live (m : A) (by simpa using hm)
    · rw [← mapEndpoint w F n π]
      exact generic_separable P v hv _ (endpointZeroPolynomial_monic w F hF) ((mapEndpoint w F n v).symm ▸ hsep)
  · intro hne
    have hs := hnonzero (fun h => hne (Ideal.algebraMap_residueField_eq_zero.mpr (he.mp h)))
    rw [← CurveFirstStep.map_ratioEliminant] at hs ⊢
    exact generic_separable P v hv _ (isMonicOfDegree_ratioEliminant e w F hF).monic hs

end
end HereditaryAtomicity.PrimeCounterexample.MixedDivisorProbes

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedDivisorProbes

open AffinePerfection MixedDivisorMarking

/-- Incomparability makes contraction of prime spectra strictly monotone for
an arbitrary integral extension, including an infinite extension of constants. -/
theorem height_le_under_of_integral {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] (Q : PrimeSpectrum B) :
    Q.asIdeal.height ≤ (Q.asIdeal.under A).height := by
  let φ := PrimeSpectrum.comap (algebraMap A B)
  have hφ : StrictMono φ := fun x y h => Ideal.IsIntegral.under_lt_under (R := A) (I := x.asIdeal) (J := y.asIdeal) h
  change Q.asIdeal.height ≤ (φ Q).asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight,PrimeSpectrum.height_eq_orderHeight]
  exact Order.height_le_height_apply_of_strictMono _ hφ Q

/-- Each height-one prime over a final-constant stage lifts to the larger
geometric model at height one, even if the field extension has infinite degree. -/
theorem exists_height_one_over {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [FaithfulSMul A B] [Algebra.IsIntegral A B] (P : HeightOnePoint A) :
    ∃ Q : HeightOnePoint B, Q.val.asIdeal.under A = P.val.asIdeal := by
  obtain ⟨⟨I,hprime,hlies⟩⟩ := P.val.asIdeal.nonempty_primesOver (S := B)
  let Q : PrimeSpectrum B := ⟨I,hprime⟩
  have hu : I.under A = P.val.asIdeal := hlies.over.symm
  have hle := height_le_under_of_integral (A := A) Q
  change I.height ≤ (I.under A).height at hle
  rw [hu,P.property] at hle
  have hne : I ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (Ideal.ne_bot_of_height_eq_one P.property) ⟨hprime,hlies⟩
  have hone : 1 ≤ I.height := by simpa [Order.one_le_iff_ne_zero] using hne
  exact ⟨⟨Q,hle.antisymm hone⟩,hu⟩

/-- One finite set of evaluations on the arithmetic ring works simultaneously
over every intermediate constant field. Its choice uses only the largest
geometric model and the seed equations already listed at this stage. -/
theorem finite_requests_for_submodels
    {S k A B Ω : Type*} [CommRing S] [Nontrivial S] [Field k] [CommRing A] [CommRing B]
    [IsDomain B] [IsNoetherianRing B] [Algebra S B] [FaithfulSMul S B]
    [Algebra k B] [Algebra.FiniteType k B] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (j : A →+* B) (u : ℕ → S) (i : ℕ) (e : A) :
    ∃ points : Finset (A →+* Ω), ∀ (C : Type*) [CommRing C] [IsDomain C] [IsNoetherianRing C]
      [Algebra S C] [FaithfulSMul S C] [Algebra C B] [IsScalarTower S C B] [FaithfulSMul C B]
      [Algebra.IsIntegral C B] (t : A →+* C) (_ht : (algebraMap C B).comp t = j)
      (P : HeightOnePoint C), P ∈ marked C u i → ∃ b : B →ₐ[k] Ω,
        let v := b.toRingHom.comp (algebraMap C B)
        v.comp t ∈ points ∧ P.val.asIdeal ≤ RingHom.ker v ∧ (v (t e) = 0 ↔ t e ∈ P.val.asIdeal) := by
  obtain ⟨pts,hpts⟩ := finite_arithmetic_requests (k := k) (Ω := Ω) j (marked B u i) (j e)
  refine ⟨pts,fun C _ _ _ _ _ _ _ _ _ t ht P hP => ?_⟩
  obtain ⟨Q,hu⟩ := exists_height_one_over (B := B) P
  obtain ⟨n,hn,hu₀,huP⟩ := (mem_marked u i P).mp hP
  have markedQ : Q ∈ marked B u i := (mem_marked u i Q).mpr ⟨n,hn,hu₀,by
    rw [IsScalarTower.algebraMap_apply S C B]
    exact (show _ ∈ Q.val.asIdeal.under C by rwa [hu])⟩
  obtain ⟨v,hv,hPv,he⟩ := hpts Q markedQ
  have heq : algebraMap C B (t e) = j e := DFunLike.congr_fun ht e
  refine ⟨v, ?_, fun x hx => ?_, ?_⟩
  · rwa [RingHom.comp_assoc,ht]
  · exact hPv (show x ∈ Q.val.asIdeal.under C by rwa [hu])
  · change v ((algebraMap C B) (t e)) = 0 ↔ t e ∈ P.val.asIdeal
    rw [← hu,Ideal.mem_comap,heq]
    exact he

end HereditaryAtomicity.PrimeCounterexample.MixedDivisorProbes

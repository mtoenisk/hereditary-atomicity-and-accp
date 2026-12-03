import HereditaryAtomicity.PrimeCounterexample.NonnormalPureProtection
import HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn
import HereditaryAtomicity.PrimeCounterexample.CurveSeed
import HereditaryAtomicity.PrimeCounterexample.NonnormalOrdinaryDivisor

/-! # A protected ordinary comparison round on the actual nonnormal affine order -/

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open Polynomial OrdinaryPresentation
open scoped Polynomial WithZero IntermediateField

variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "Ω" => AlgebraicClosure k

/-- The cutoff on the minimal polynomial of the seed residue coincides
with the finite list obtained by lifting bounded-degree polynomial primes. -/
theorem pointsOverDegreeLE_of_seed_minpoly {A : Type*} [CommRing A] [Algebra k A]
    [Algebra k[X] A] [Module.Finite k[X] A] (q : Ideal A) [q.IsMaximal] {i : ℕ}
    (hi : (minpoly k (Ideal.Quotient.mk q (algebraMap k[X] A X))).natDegree ≤ i) :
    q ∈ CurveSeed.pointsOverDegreeLE p A i := by
  let P := q.under k[X]
  let : IsScalarTower k k[X] A := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let : Field (A ⧸ q) := Ideal.Quotient.field q
  let : Algebra.FiniteType k A := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  let : Module.Finite k (A ⧸ q) := finite_of_finite_type_of_isJacobsonRing k _
  let z := Ideal.Quotient.mk q (algebraMap k[X] A X)
  let f := minpoly k z
  have hpoly : f ∈ P := by
    change algebraMap k[X] A f ∈ q
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    have h := minpoly.aeval k z
    change aeval (algebraMap A (A ⧸ q) (algebraMap k[X] A X)) f=0 at h
    have heval : algebraMap A (A ⧸ q) (algebraMap k[X] A f)=0 := by
      simpa only [aeval_algebraMap_apply,aeval_X_left_apply] using h
    exact (show algebraMap A (A ⧸ q) (algebraMap k[X] A f)=_ from rfl).symm.trans heval
  let g := Submodule.IsPrincipal.generator P
  have hspan : Ideal.span {g}=P := Ideal.span_singleton_generator P
  have hdvd : g ∣ f := Ideal.mem_span_singleton.mp (hspan ▸ hpoly)
  refine CurveSeed.mem_pointsOverDegreeLE_of_liesOver p A (P := P) ?_
  rw [← hspan,finrank_quotient_span_eq_natDegree]
  exact (natDegree_le_of_dvd hdvd (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z))).trans hi

/-- One finite choice on a pure raw order supplies all bounded seed
fibres, all coordinate values and power twists, the corrected smooth
normalized equation and its comparison witness on the signed successor. -/
theorem exists_nonnormal_comparison_round {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] [Algebra.IsIntegral A B]
    [Algebra k A] [Algebra k[X] A] [Module.Finite k[X] A] [Algebra.FiniteType k A]
    [CharP A p] [Algebra k B] [Algebra.Smooth k B] [CharP B p]
    (e U : A) (v : Valuation (FractionRing A) ℤᵐ⁰)
    (hpole : 0<(v (algebraMap A (FractionRing A) e)).log) (he : algebraMap A B e≠0)
    (hep : ∃ a : B, algebraMap A B e=a^p)
    (β : B →ₐ[k] Ω) (hβ : ¬ CriticalAt β (algebraMap A B U)) (i cutoff : ℕ) :
    ∃ S : Finset (Ideal A), ∃ (K : Subfield Ω) (_ : Fintype K),
      ∃ m n : ℕ, ∃ F : A[X], F.natDegree<n ∧
        (∃ G : A[X], F=G+C U*X ∧ ∀ j, ∃ a : A, G.coeff j=a^p) ∧
        Algebra.Smooth k (Ring (algebraMap A B e) 0 (F.map (algebraMap A B)) m n) ∧
        ∃ q : InterleavedBlockReturn.Round (p := p) (algebraMap A (Ring e 0 F m n))
          (algebraMap k[X] A X) e (endpoint e 0 F m n) (ratio e 0 F m n)
          (Function.Embedding.subtype (· ∈ S)) K i, cutoff≤q.round ∧ q.v=v ∧ q.choice.m=m ∧ q.choice.n=n ∧ q.lower=F ∧
          OrdinaryInfinity.CoefficientSide v (algebraMap A (FractionRing A) e) 0
            (F.map (algebraMap A (FractionRing A))) m n := by
  classical
  let Z := (CurveSeed.finite_pointsOverDegreeLE p A i).toFinset
  have hZ (P : Ideal A) (hP : P ∈ Z) : P.IsMaximal := by
    obtain ⟨q,hq,_,hpr,hover⟩ := (CurveSeed.finite_pointsOverDegreeLE p A i).mem_toFinset.mp hP
    let := hq
    let := hpr
    let := hover
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := k[X]) P (hover.over ▸ hq)
  obtain ⟨S,hZS,hS,hgeo⟩ := exists_finite_protection_of_pure_jet (algebraMap A B e)
    (algebraMap A B U) he β hβ Z hZ
  let I : S ↪ Ideal A := Function.Embedding.subtype (· ∈ S)
  have hI (a : S) : (I a).IsMaximal := hS _ a.property
  obtain ⟨K,hK,hfield⟩ := exists_finite_coordinate_field p I hI
  let inst : Fintype K := @Fintype.ofFinite K hK
  let twists := boundedPowerTwists K Ω i
  have hsu (a : S) := closedPointHsuEstimate_nonnormal p (I a) (hI a)
  obtain ⟨r,hr,Q,G,hG,hdeg,hzero,hfib,hside⟩ := exists_protected_pure_slot e U v hpole I hI hsu twists
    (fun _ h => pow_mem_boundedPowerTwists h p) (fun _ h => inv_mem_boundedPowerTwists h) (max i cutoff)
  let F := G+C U*X
  refine ⟨S,K,inst,Q.m,Q.n,F,hdeg,⟨G,rfl,hG⟩,smooth_corrected_ordinary_on_normalization Q G hG hep hfib hI
    (fun α h => ⟨⟨_,hgeo α h⟩,rfl⟩),{
      v := v, round := r, width := i, width_ge := le_rfl, choice := Q
      lower := F, constant := hzero, residue := hfib
      product := ?_, relation := ?_, covers := ?_, coordinates := hfield },
      (le_max_right ..).trans hr,rfl,rfl,rfl,rfl,hside⟩
  · simpa only [map_zero,aeval_def] using coordinate_equation e 0 F Q.m Q.n
  · exact mul_coordinates e 0 F Q.m Q.n
  · intro q hq hdeg
    let := hq
    exact ⟨⟨q,hZS ((CurveSeed.finite_pointsOverDegreeLE p A i).mem_toFinset.mpr
      (pointsOverDegreeLE_of_seed_minpoly q hdeg))⟩,rfl⟩

/-- Realize the corrected signed equation on its actual two coordinates
inside the fixed closure. The raw image is finite, contracts in the old
field and its ratio generates the full prescribed field degree. -/
theorem exists_embedded_signed_ordinary {A K Ω' : Type*} [CommRing A] [IsDomain A] [Field K]
    [Field Ω'] [IsAlgClosed Ω'] [Algebra A K] [IsFractionRing A K] [Algebra K Ω']
    [Algebra A Ω'] [IsScalarTower A K Ω'] (e : A) (F : A[X]) {m n : ℕ}
    (he : e≠0) (hm : 0<m) (hF : F.natDegree<n)
    (hir : Irreducible (ratioEliminant (algebraMap A K e) 0 (F.map (algebraMap A K)) m n)) :
    ∃ φ : Ring e 0 F m n →ₐ[A] Ω', Function.Injective φ ∧
      let x := φ (endpoint e 0 F m n)
      let y := φ (ratio e 0 F m n)
      x*y=algebraMap A Ω' e ∧ x^m+y^n+aeval y F=0 ∧
        Algebra.adjoin A ({x,y} : Set Ω')=φ.range ∧ Module.Finite A φ.range ∧
        Module.finrank K K⟮y⟯=m+n ∧
        ∀ z : K, algebraMap K Ω' z ∈ φ.range ↔ z ∈ (algebraMap A K).range := by
  let P := ratioEliminant (algebraMap A K e) (algebraMap A K 0) (F.map (algebraMap A K)) m n
  let E := AdjoinRoot P
  have hP : Irreducible P := by simpa [P] using hir
  let : Fact (Irreducible P) := ⟨hP⟩
  have hmon := isMonicOfDegree_ratioEliminant (algebraMap A K e) (algebraMap A K 0)
    (F.map (algebraMap A K)) (m := m) (natDegree_map_le.trans_lt hF)
  let : Module.Finite K E := hmon.monic.finite_adjoinRoot
  obtain ⟨ψ,hψ⟩ := CurveFirstStep.exists_injective_comparison (K := K) e 0 F he hm hF
  let j := IsAlgClosed.lift (R := K) (S := E) (M := Ω')
  let φ := (j.restrictScalars A).comp ψ
  have hinj := j.injective.comp hψ
  let x := φ (endpoint e 0 F m n)
  let y := φ (ratio e 0 F m n)
  have hxy : x*y=algebraMap A Ω' e := by
    simpa only [x,y,map_mul,AlgHom.commutes] using congrArg φ (mul_coordinates e 0 F m n)
  have hrel : x^m+y^n+aeval y F=algebraMap A Ω' 0 := by
    simpa only [x,y,map_add,map_pow,aeval_algHom_apply,AlgHom.commutes] using
      congrArg φ (coordinate_equation e 0 F m n)
  have hrange : Algebra.adjoin A ({x,y} : Set Ω')=φ.range := by
    rw [← Algebra.map_top,← adjoin_coordinates e 0 F m n,AlgHom.map_adjoin]
    simp [x,y]
  let b := signedBasis e 0 F he hm hF
  let ε := AlgEquiv.ofInjective φ hinj
  have hy : aeval y P=0 := by
    rw [show P=(ratioEliminant e 0 F m n).map (algebraMap A K) from
      (CurveFirstStep.map_ratioEliminant _ _ _ _ _ _).symm,aeval_map_algebraMap]
    exact aeval_ratioEliminant e 0 F hxy hrel
  have hmin := minpoly.eq_of_irreducible_of_monic hP hy hmon.monic
  refine ⟨φ,hinj,hxy,hrel.trans (map_zero _),hrange,Module.Finite.of_basis (b.map ε.toLinearEquiv),?_,?_⟩
  · rw [IntermediateField.adjoin.finrank (show IsIntegral K y from ⟨P,hmon.monic,hy⟩),←hmin]
    exact hmon.natDegree_eq
  · exact signed_ordinary_contracts e 0 F he hm hF φ.range ε

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

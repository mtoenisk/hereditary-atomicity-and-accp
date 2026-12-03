import HereditaryAtomicity.PrimeCounterexample.CommonDivisorPartialNormalization
import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverModel
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Algebra.Polynomial.Lifts

/-! # Descent from a geometric cover of unchanged degree

The same signed cover has prime degree before and after enlarging the
constants. Its old-field membership therefore descends by comparing the
two minimal polynomials. Denominator membership also descends under
faithful extension of the constants.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped Polynomial TensorProduct IntermediateField WithZero

/-- Submodule membership reflects along the scalar extension used for the
geometric conductor, with the same denominator and the same exponents. -/
theorem one_tmul_mem_baseChange_iff {k L E : Type*} [CommRing k] [CommRing L] [Algebra k L]
    [Module.FaithfullyFlat k L] [AddCommGroup E] [Module k E] (A : Submodule k E) (x : E) :
    (1 : L) ⊗ₜ[k] x ∈ A.baseChange L ↔ x ∈ A := by
  constructor
  · intro hx
    have hle : (Submodule.span k {x}).baseChange L ≤ A.baseChange L := by
      rw [Submodule.baseChange_span,Set.image_singleton,Submodule.span_singleton_le_iff_mem]
      exact hx
    exact Submodule.baseChange_le_iff.mp hle (Submodule.subset_span rfl)
  · exact Submodule.tmul_mem_baseChange_of_mem _

/-- The special case used for the conductor of the signed root order.
Its algebra of geometric coefficients can be realized in any faithful
tensor model. -/
theorem affine_conductor_descends {k L E : Type*} [Field k] [Field L] [Algebra k L]
    [CommRing E] [Algebra k E] (R : Subalgebra k E) (z : E) (b : ℕ) (w : E)
    (h : ((1:L) ⊗ₜ[k] z)^b*((1:L) ⊗ₜ[k] w) ∈ R.toSubmodule.baseChange L) :
    z^b*w ∈ R := by
  apply (one_tmul_mem_baseChange_iff (L := L) R.toSubmodule _).mp
  change Algebra.TensorProduct.includeRight (R := k) (A := L) (z^b*w) ∈ _
  simpa only [map_mul,map_pow,Algebra.TensorProduct.includeRight_apply] using h

/-- Every finite constant extension keeps its degree on an arithmetic
curve whose algebraic constants are exactly the ground field. This is
the finite-constant input for realizing the geometric normalization. -/
theorem constant_minpoly_of_full_constant_field {k K Ω : Type*} [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]
    (hfull : ∀ a : K, IsAlgebraic k a → a ∈ (algebraMap k K).range)
    (c : Ω) (hc : IsIntegral k c) :
    minpoly K c=(minpoly k c).map (algebraMap k K) := by
  let P := minpoly k c
  let Q := minpoly K c
  have hP : P.Monic := minpoly.monic hc
  have hQ : Q.Monic := minpoly.monic hc.tower_top
  have hd : Q ∣ P.map (algebraMap k K) := minpoly.dvd K c
    ((aeval_map_algebraMap K c P).trans (minpoly.aeval k c))
  exact (minpoly.map_algebraMap hc ((lifts_iff_coeff_lifts Q).mpr (fun i =>
    hfull _ (isIntegral_coeff_of_dvd P Q hP hQ hd i).isAlgebraic))).symm

/-- A simple root field whose degree stays unchanged on the geometric
base has trivial intersection with the geometric base over its own base.
No separability assumption on the enlargement of constants is needed. -/
theorem mem_old_field_of_geometric_membership {K F Ω : Type*} [Field K] [Field F] [Field Ω]
    [Algebra K F] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]
    (u : Ω) (hu : IsIntegral K u) (hdegree : (minpoly K u).natDegree=(minpoly F u).natDegree)
    (w : K⟮u⟯) (hw : (w : Ω) ∈ (algebraMap F Ω).range) : (w : Ω) ∈ (algebraMap K Ω).range := by
  obtain ⟨v,hv⟩ := hw
  let P := IntermediateField.adjoin.powerBasis hu
  obtain ⟨g,hg,he⟩ := P.exists_eq_aeval w
  have hgu : aeval u g=(w : Ω) := by
    exact (aeval_algHom_apply (K⟮u⟯).val P.gen g).trans (congrArg (K⟮u⟯).val he.symm)
  let Q := g.map (algebraMap K F)-C v
  have hdim : P.dim=(minpoly F u).natDegree := hdegree
  have hdeg : Q.natDegree < (minpoly F u).natDegree := by
    rw [← hdim]
    exact (natDegree_sub_le _ _).trans_lt (max_lt (natDegree_map_le.trans_lt hg)
      (by simpa only [natDegree_C] using Nat.pos_of_ne_zero P.dim_ne_zero))
  have hQ : aeval u Q=0 := by
    rw [show Q=g.map (algebraMap K F)-C v from rfl,map_sub,aeval_C,aeval_map_algebraMap,hgu,hv,sub_self]
  have hpoly : Q=0 := by
    by_contra hne
    exact hdeg.not_ge (natDegree_le_of_dvd (minpoly.dvd F u hQ) hne)
  have hconst := congrArg (fun t : F[X] => t.coeff 0) (sub_eq_zero.mp hpoly)
  have hcv : algebraMap K F (g.coeff 0)=v := by simpa only [coeff_map,coeff_C_zero] using hconst
  exact ⟨g.coeff 0,by rw [IsScalarTower.algebraMap_apply K F Ω,hcv,hv]⟩

/-- For a geometrically irreducible finite equation, choose an actual root
in the fixed closure. The two simple extensions have its prescribed degree
and the arithmetic extension intersects the geometric base in the
arithmetic base. -/
theorem exists_arithmetic_geometric_root {K F Ω : Type*} [Field K] [Field F] [Field Ω]
    [IsAlgClosed Ω] [Algebra K F] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]
    (P : K[X]) (hmon : P.Monic) (hdeg : P.degree≠0)
    (hir : Irreducible (P.map (algebraMap K F))) :
    ∃ u : Ω, aeval u P=0 ∧
      Module.finrank K K⟮u⟯=P.natDegree ∧ Module.finrank F F⟮u⟯=P.natDegree ∧
      ∀ w : K⟮u⟯, (w : Ω) ∈ (algebraMap F Ω).range → (w : Ω) ∈ (algebraMap K Ω).range := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_aeval_eq_zero Ω P hdeg
  have hf : aeval u (P.map (algebraMap K F))=0 := (aeval_map_algebraMap F u P).trans hu
  have hK := minpoly.eq_of_irreducible_of_monic (hmon.irreducible_of_irreducible_map _ _ hir) hu hmon
  have hF := minpoly.eq_of_irreducible_of_monic hir hf (hmon.map _)
  have hk : IsIntegral K u := ⟨P,hmon,hu⟩
  have hfg : IsIntegral F u := hk.tower_top
  have hdeg' : (minpoly K u).natDegree=(minpoly F u).natDegree := by
    rw [← hK,← hF,natDegree_map_eq_of_injective (algebraMap K F).injective]
  exact ⟨u,hu,(IntermediateField.adjoin.finrank hk).trans (congrArg natDegree hK.symm),
    (IntermediateField.adjoin.finrank hfg).trans (hdeg'.symm.trans (congrArg natDegree hK.symm)),
    mem_old_field_of_geometric_membership u hk hdeg'⟩

/-- Descent of the one-pole gap for an arithmetic cover. Integral elements
of its partially normalized raw order stay integral on the geometric
curve. A small element consequently belongs to the old field and then
to the old raw order by contraction. -/
theorem partial_order_small_pole_of_geometric_gap {k K F Ω B : Type*} [Field k] [Field K]
    [Field F] [Field Ω] [CommRing B] [Algebra k[X] K] [Algebra k[X] Ω] [Algebra K F]
    [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω] [IsScalarTower k[X] K Ω]
    [Algebra k[X] B] [Algebra B Ω] [IsScalarTower k[X] B Ω]
    (u : Ω) (hu : IsIntegral K u) (hdegree : (minpoly K u).natDegree=(minpoly F u).natDegree)
    (A : Subalgebra k[X] K) (R : Subalgebra k[X] Ω)
    (hraw : ∀ x : K, algebraMap K Ω x ∈ R → x ∈ A)
    (hold : partialOrder A (integralClosure k[X] K) ≤ A)
    (small : Ω → Prop)
    (hgap : ∀ w : F⟮u⟯, IsIntegral B (w : Ω) → small w → (w : Ω) ∈ (algebraMap F Ω).range)
    (w : K⟮u⟯) (hw : (w : Ω) ∈ partialOrder R (integralClosure k[X] Ω))
    (hs : small w) : ∃ a : A, algebraMap K Ω a=(w : Ω) := by
  have hsub : K⟮u⟯ ≤ (F⟮u⟯).restrictScalars K :=
    IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self F u)
  have hgeom := hgap ⟨(w : Ω),hsub w.property⟩ (show IsIntegral k[X] (w : Ω) from hw.1).tower_top hs
  obtain ⟨a,ha⟩ := mem_old_field_of_geometric_membership u hu hdegree w hgeom
  exact ⟨⟨a,partialOrder_contracts (IsScalarTower.toAlgHom k[X] K Ω) A R hraw hold
    (ha.symm ▸ hw)⟩,ha⟩

/-- The arithmetic simple field in a fixed closure embeds back in the
chosen geometric root field, fixing every element in the ambient closure.
This lets the stage use its chosen boundary valuation even if the root
equation has several conjugate solutions in the closure. -/
theorem exists_map_to_chosen_root_field {K F G Ω : Type*}
    [Field K] [Field F] [Field G] [Field Ω] [Algebra K F] [Algebra F G] [Algebra F Ω]
    [Algebra K G] [Algebra K Ω] [IsScalarTower K F G] [IsScalarTower K F Ω]
    (j : G →ₐ[F] Ω) (x : G) :
    ∃ φ : K⟮j x⟯ →ₐ[K] K⟮x⟯, ∀ w, j (φ w : G)=(w : Ω) := by
  let f := (j.restrictScalars K).comp (K⟮x⟯).val
  have hsub : K⟮j x⟯ ≤ f.fieldRange := IntermediateField.adjoin_simple_le_iff.mpr
    ⟨IntermediateField.AdjoinSimple.gen K x,rfl⟩
  let i := IntermediateField.inclusion hsub
  refine ⟨f.equivFieldRange.symm.toAlgHom.comp i,fun w => ?_⟩
  exact congrArg Subtype.val (f.equivFieldRange.apply_symm_apply (i w))

/-- The geometric simple field in the fixed ambient closure is the
actual embedded root algebra. Hence its next normalized boundary can be
computed on that same component, including after repeated covers. -/
theorem embedded_root_field_equiv {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (P : F[X]) [Fact (Irreducible P)] (j : AdjoinRoot P →ₐ[F] Ω) :
    ∃ e : F⟮j (AdjoinRoot.root P)⟯ ≃ₐ[F] AdjoinRoot P,
      ∀ a, j (e a)=(a : Ω) := by
  have h := congrArg (IntermediateField.map j) (IntermediateField.adjoin_root_eq_top P)
  rw [IntermediateField.adjoin_map,Set.image_singleton,← AlgHom.fieldRange_eq_map] at h
  let i := IntermediateField.equivOfEq h
  exact ⟨i.trans j.equivFieldRange.symm,fun a =>
    congrArg Subtype.val (j.equivFieldRange.apply_symm_apply (i a))⟩

/-- Choose the embedding of the actual computed geometric field and pull
its boundary back to the arithmetic root field in the fixed closure.
The old-field gap, integrality test and pole cutoff all refer to the
same root as the two transferred coordinate equations. -/
theorem exists_realized_cover_boundary {K F G Ω A Γ : Type*}
    [Field K] [Field F] [Field G] [Field Ω] [IsAlgClosed Ω] [Algebra K F]
    [Algebra F G] [Algebra.IsAlgebraic F G] [Algebra F Ω] [Algebra K G] [Algebra K Ω]
    [IsScalarTower K F G] [IsScalarTower K F Ω] [CommRing A] [Algebra A G]
    [LinearOrderedCommGroupWithZero Γ]
    (T H : K) (m n : ℕ) (P : K[X]) (hm : P.Monic) (hr : Irreducible (P.map (algebraMap K F)))
    (x y : G) (hx : aeval x P=0) (hxy : x*y=algebraMap K G T) (hs : x^m+y^n=algebraMap K G H)
    (v : Valuation G Γ) (small : Γ → Prop)
    (hgap : ∀ w : G, IsIntegral A w → small (v w) → w ∈ (algebraMap F G).range) :
    ∃ (j : G →ₐ[F] Ω) (u w : Ω), j x=u ∧ j y=w ∧ u*w=algebraMap K Ω T ∧
      u^m+w^n=algebraMap K Ω H ∧ Module.finrank K K⟮u⟯=P.natDegree ∧
      ∃ (φ : K⟮u⟯ →ₐ[K] K⟮x⟯) (t : Valuation K⟮u⟯ Γ),
        (∀ a, j (φ a : G)=(a : Ω)) ∧ (∀ a,t a=v (φ a : G)) ∧
        ∀ a, IsIntegral A (φ a : G) → small (t a) → (a : Ω) ∈ (algebraMap K Ω).range := by
  let j := IsAlgClosed.lift (R := F) (S := G) (M := Ω)
  let jk := j.restrictScalars K
  have hk : IsIntegral K x := ⟨P,hm,hx⟩
  have hK := minpoly.eq_of_irreducible_of_monic (hm.irreducible_of_irreducible_map _ _ hr) hx hm
  have hF := minpoly.eq_of_irreducible_of_monic hr ((aeval_map_algebraMap F x P).trans hx) (hm.map _)
  have hdegree : (minpoly K x).natDegree=(minpoly F x).natDegree := by
    rw [← hK,← hF,natDegree_map_eq_of_injective (algebraMap K F).injective]
  obtain ⟨φ,hφ⟩ := exists_map_to_chosen_root_field (K := K) j x
  let t := v.comap ((K⟮x⟯).val.comp φ).toRingHom
  refine ⟨j,j x,j y,rfl,rfl,?_,?_,?_,φ,t,hφ,fun _ => rfl,?_⟩
  · exact (map_mul j x y).symm.trans ((congrArg j hxy).trans (jk.commutes T))
  · simpa only [map_add,map_pow] using (congrArg j hs).trans (jk.commutes H)
  · change Module.finrank K K⟮jk x⟯=P.natDegree
    rw [IntermediateField.adjoin.finrank (hk.map jk), minpoly.algHom_eq jk jk.injective,← hK]
  · intro a hi hsma
    obtain ⟨c,hc⟩ := mem_old_field_of_geometric_membership x hk hdegree (φ a) (hgap _ hi hsma)
    exact ⟨c,(jk.commutes c).symm.trans ((congrArg j hc).trans (hφ a))⟩

/-- The normalized geometric boundary stays surjective on the arithmetic
successor. A preimage of pole one downstairs has pole L upstairs, and a
new root has pole order coprime to L. Their Bezout combination gives a
uniformizer in the arithmetic field itself. -/
theorem surjective_restricted_boundary {K E : Type*} [Field K] [Field E] [Algebra K E]
    (v : Valuation K ℤᵐ⁰) (t : Valuation E ℤᵐ⁰) (hsur : Function.Surjective v)
    (L : ℕ) (hscale : ∀ x : K,t (algebraMap K E x)=(v x)^L)
    (x : E) (hx : x≠0) (hcop : IsCoprime (L : ℤ) (t x).log) : Function.Surjective t := by
  obtain ⟨a,ha⟩ := hsur (WithZero.exp 1)
  obtain ⟨s,r,hbez⟩ := hcop
  have h₁ : t (algebraMap K E a)=WithZero.exp (L : ℤ) := by
    rw [hscale,ha,← WithZero.exp_nsmul,Nat.smul_one_eq_cast]
  let b := (algebraMap K E a)^s*x^r
  have hb : t b=WithZero.exp 1 := by
    rw [show b=(algebraMap K E a)^s*x^r from rfl,map_mul,map_zpow₀,map_zpow₀,h₁,
      ← WithZero.exp_log (t.ne_zero_iff.mpr hx),← WithZero.exp_zsmul,← WithZero.exp_zsmul,
      ← WithZero.exp_add,Int.zsmul_eq_mul,Int.zsmul_eq_mul]
    exact congrArg WithZero.exp hbez
  intro z
  by_cases hz : z=0
  · exact ⟨0,(map_zero _).trans hz.symm⟩
  exact ⟨b^z.log,by rw [map_zpow₀,hb,← WithZero.exp_zsmul,Int.zsmul_eq_mul,mul_one,WithZero.exp_log hz]⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

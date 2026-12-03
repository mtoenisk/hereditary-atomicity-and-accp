import HereditaryAtomicity.PrimeCounterexample.MixedGenericSection
import HereditaryAtomicity.PrimeCounterexample.MixedRationalParameters
import HereditaryAtomicity.PrimeCounterexample.MixedRootPairsTransport

/-!
# Double transitivity of the generic mixed graph section

Keep the higher coefficients in the ground field and first mark one root.
Transcendence of that coordinate over the linear coefficient identifies the
generic constant term. Over the marked-root field the remaining linear
coefficient yields the irreducible divided-difference pencil.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedGenericRootAction

open Polynomial IntermediateField MixedAnchoredSection MixedRationalParameters
open scoped Polynomial algebraAdjoinAdjoin

noncomputable section

attribute [local instance] Polynomial.algebra

variable {K : Type*} [Field K]

/-- The true polynomial over the two independent generic coefficients.
The inner field is k(b), parametrized by the linear cubic coefficient. -/
def generic (U V : K[X]) : (RatFunc (secondField K))[X] :=
  let B := secondField K
  let b : B := AdjoinSimple.gen K (second K)
  let ι := algebraMap K B
  let j := algebraMap B (RatFunc B)
  (U.map ι + C b * (X * V.map ι)).map j + C RatFunc.X * (V.map ι).map j


/-- The generic graph polynomial acts doubly transitively on the roots in
its own splitting field. This is uniform in all coefficients of degree ≥2
incorporated into the numerator U. -/
theorem isMultiplyPretransitive_of_map_generic {F : Type*} [Field F]
    (U V : K[X]) (hc : IsCoprime U V) (hV : V ≠ 0) (hd : V.natDegree+1 < U.natDegree)
    (ψ : F →+* RatFunc (secondField K)) (f : F[X]) (hψ : f.map ψ = generic U V) :
    MulAction.IsMultiplyPretransitive f.Gal (f.rootSet f.SplittingField) 2 := by
  let B := secondField K
  let L := RatFunc (RatFunc K)
  let b : B := AdjoinSimple.gen K (second K)
  let t := first K
  let i := algebraMap K B
  let j := algebraMap B (RatFunc B)
  let B₀ := V.map i
  let A₀ := U.map i + C b*(X*B₀)
  have hv : B₀ ≠ 0 := map_ne_zero hV
  have hd' : A₀.natDegree = U.natDegree := by
    dsimp only [A₀]
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_map]
    apply (natDegree_C_mul_le ..).trans_lt
    change (X * V.map i).natDegree < (U.map i).natDegree
    rw [natDegree_mul X_ne_zero hv, natDegree_X, natDegree_map, natDegree_map]
    omega
  have hc' : IsCoprime A₀ B₀ := by
    obtain ⟨s,u,he⟩ := hc.map (mapRingHom i)
    change s*(U.map i) + u*B₀ = 1 at he
    exact ⟨s,u-s*C b*X,by change s*(U.map i+C b*(X*B₀))+(u-s*C b*X)*B₀ = 1; linear_combination he⟩
  have hdeg : B₀.natDegree < A₀.natDegree := by rw [hd']; simpa only [B₀,natDegree_map] using (by omega : V.natDegree < U.natDegree)
  have hi : Irreducible (generic U V) := irreducible_linearPencil_ratFunc A₀ B₀ hc' hv
    (lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) hdeg) (le_max_left ..))
  obtain ⟨φ,hφ,hX⟩ := exists_constant_parameter A₀ B₀ hv hdeg t (transcendental_first K)
  let A := RatFunc K
  let a : A := RatFunc.X
  let α := algebraMap K A
  let β := algebraMap A L
  have ha : (V.map α).eval a ≠ 0 := by
    rw [eval_map]
    change aeval a V ≠ 0
    rw [RatFunc.aeval_X_left_eq_algebraMap]
    exact RatFunc.algebraMap_ne_zero hV
  have hac : IsCoprime (U.map α) (V.map α) := hc.map (mapRingHom α)
  have had : (V.map α).natDegree+1 < (U.map α).natDegree := by simpa only [natDegree_map] using hd
  have hr := (residual_irreducible (U.map α) (V.map α) a ha hac had).1
  have hmap : (generic U V).map φ = sectionPolynomial (U.map α) (V.map α) a := by
    have hcomp : (algebraMap B L).comp i = β.comp α := by
      rw [← IsScalarTower.algebraMap_eq K B L, ← IsScalarTower.algebraMap_eq K A L]
    have hbt : algebraMap B L b = RatFunc.X := rfl
    have hu : aeval t (U.map i) = β ((U.map α).eval a) := by
      rw [aeval_map_algebraMap, eval_map]
      change aeval (β a) U = β (aeval a U)
      rw [aeval_algebraMap_apply]
    have hv' : aeval t B₀ = β ((V.map α).eval a) := by
      dsimp only [B₀]
      rw [aeval_map_algebraMap, eval_map]
      change aeval (β a) V = β (aeval a V)
      rw [aeval_algebraMap_apply]
    change (A₀.map j + C RatFunc.X * B₀.map j).map φ = _
    rw [Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_map, Polynomial.map_map,
      show φ.comp j = algebraMap B L from hφ, hX]
    simp only [A₀, map_add, map_mul, aeval_C, aeval_X, hbt, hu, hv',
      Polynomial.map_add, Polynomial.map_mul, map_C, map_X, B₀, Polynomial.map_map, hcomp,
      sectionPolynomial, fixedValue, map_div₀, map_neg]
    have hv'' : β ((V.map α).eval a) ≠ 0 := (map_ne_zero_iff β β.injective).mpr ha
    have heq : -(β ((U.map α).eval a)+RatFunc.X*(t*β ((V.map α).eval a))) /
        β ((V.map α).eval a) = -(β ((U.map α).eval a))/β ((V.map α).eval a) - RatFunc.X*t := by
      apply (div_eq_iff hv'').mpr
      rw [sub_mul, div_mul_cancel₀ _ hv'']
      ring
    change U.map (β.comp α) + C RatFunc.X * (X * V.map (β.comp α)) +
      C (-(β ((U.map α).eval a) + RatFunc.X * (t * β ((V.map α).eval a))) /
        β ((V.map α).eval a)) * V.map (β.comp α) =
      U.map (β.comp α) + V.map (β.comp α) * (C (-β ((U.map α).eval a) /
        β ((V.map α).eval a)) + C RatFunc.X * (X-C t))
    rw [heq, map_sub, map_mul]
    ring
  have hf : Irreducible f := by
    rw [← hψ] at hi
    refine ⟨fun hu => hi.not_isUnit (hu.map (mapRingHom ψ)), ?_⟩
    intro g h he
    exact (hi.isUnit_or_isUnit (by rw [he, Polynomial.map_mul])).imp
      (Polynomial.isUnit_map ψ).mp (Polynomial.isUnit_map ψ).mp
  apply MixedRootPairsAction.isMultiplyPretransitive_of_eval₂ (φ.comp ψ) hf (x := t)
  · rw [← eval_map, ← Polynomial.map_map, hψ, hmap, factored_section _ _ _ ha]
    simp [t,first,a]
  · rw [← Polynomial.map_map, hψ, hmap, ← divByMonic_eq_div _ (monic_X_sub_C t)]
    exact hr

theorem generic_isMultiplyPretransitive (U V : K[X]) (hc : IsCoprime U V) (hV : V ≠ 0)
    (hd : V.natDegree+1 < U.natDegree) :
    MulAction.IsMultiplyPretransitive (generic U V).Gal
      ((generic U V).rootSet (generic U V).SplittingField) 2 :=
  isMultiplyPretransitive_of_map_generic U V hc hV hd (RingHom.id _) _ Polynomial.map_id


open MixedSpecialization OrdinaryPresentation

/-- The constant and linear coefficients are independent parameters. The top
coefficients may themselves be transcendental over the original constants. -/
def genericCubic (c₂ c₃ : K) : (RatFunc (secondField K))[X] :=
  let B := secondField K
  let ι := (algebraMap B (RatFunc B)).comp (algebraMap K B)
  MixedOrdinary.cubic RatFunc.X (algebraMap B _ (AdjoinSimple.gen K (second K))) (ι c₂) (ι c₃)

open Classical in
/-- Descend double transitivity to any coefficient field whose tagged section
becomes the two-parameter generic cubic under a field embedding. -/
theorem tagged_isMultiplyPretransitive_of_map_generic {ι F : Type*} [Fintype ι] [Field F]
    (e w : K) (h : ι → K) (slot : ι → ℕ) {m n : ℕ} (hm : 0 < m) (hn : 6 < n)
    (hs : ∀ j, slot j < n) (c₂ c₃ : K) (θ : F →+* RatFunc (secondField K)) (f : F[X])
    (hf : f.map θ = ((taggedGraph e w h slot m n).map
      (mapRingHom ((algebraMap (secondField K) (RatFunc (secondField K))).comp
        (algebraMap K (secondField K))))).eval (genericCubic c₂ c₃)) :
    MulAction.IsMultiplyPretransitive f.Gal (f.rootSet f.SplittingField) 2 := by
  classical
  let U := taggedFibre e w h slot 0 0 c₂ c₃ m n
  let V : K[X] := if e = 0 then 1 else X^m
  let B := secondField K
  let ψ := (algebraMap B (RatFunc B)).comp (algebraMap K B)
  have hV : V ≠ 0 := by by_cases he : e = 0 <;> simp [V,he]
  have hU := (taggedFibre_isMonicOfDegree (m := m) e w h slot 0 0 c₂ c₃ hn hs).natDegree_eq
  have hd : V.natDegree + 1 < U.natDegree := by
    dsimp only [U]
    rw [hU]
    by_cases he : e = 0 <;> simp [V,he] <;> omega
  have hc : IsCoprime U V := by
    by_cases he : e = 0
    · simpa only [V,ite_eq_left he] using (isCoprime_one_right (x := U))
    · apply IsCoprime.symm
      change IsCoprime (if e = 0 then 1 else X^m) U
      rw [ite_eq_right he]
      apply IsCoprime.pow_left
      apply irreducible_X.coprime_iff_not_dvd.mpr
      rw [X_dvd_iff,coeff_zero_eq_eval_zero]
      simp [U,taggedFibre,he,ratioEliminant,hm.ne']
  have hP : ((taggedGraph e w h slot m n).map (mapRingHom ψ)).eval (genericCubic c₂ c₃) =
      generic U V := by
    unfold genericCubic
    rw [taggedGraph_eval_affine]
    change U.map ψ + _ * V.map ψ = _
    simp only [generic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, map_C,
      Polynomial.map_map]
    ring
  exact isMultiplyPretransitive_of_map_generic U V hc hV hd θ f (hf.trans hP)

open Classical in
/-- Double transitivity on the literal splitting-field roots of the tagged
graph evaluated at the generic cubic, on both endpoint charts. -/
theorem tagged_generic_isMultiplyPretransitive {ι : Type*} [Fintype ι]
    (e w : K) (h : ι → K) (slot : ι → ℕ) {m n : ℕ} (hm : 0 < m) (hn : 6 < n)
    (hs : ∀ j, slot j < n) (c₂ c₃ : K) :
    let B := secondField K
    let ψ := (algebraMap B (RatFunc B)).comp (algebraMap K B)
    let G := (taggedGraph e w h slot m n).map (mapRingHom ψ)
    let P := G.eval (genericCubic c₂ c₃)
    MulAction.IsMultiplyPretransitive P.Gal (P.rootSet P.SplittingField) 2 := by
  exact tagged_isMultiplyPretransitive_of_map_generic e w h slot hm hn hs c₂ c₃
    (RingHom.id _) _ Polynomial.map_id


end
end HereditaryAtomicity.PrimeCounterexample.MixedGenericRootAction

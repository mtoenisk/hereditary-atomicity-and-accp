import HereditaryAtomicity.PrimeCounterexample.MixedCoefficientBound

/-! # Replacing the endpoint in a finite mixed projection

For a valuation containing the transverse functions and the new endpoint,
the transverse maximum is one. A pole of the old endpoint would force the
new endpoint to have a pole as well. Integrality of the old projection and
of the affine extension then puts the entire next stage in the valuation ring.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedProjection

variable {k A B K : Type*} [Field k] [CommRing A] [CommRing B] [Field K]
  [Algebra k A] [Algebra k B] [Algebra k K]

theorem mem_valuation_of_integral_map (i : A →+* B) (f : B →+* K) (hi : i.IsIntegral)
    (W : ValuationSubring K) (hW : ∀ a, f (i a) ∈ W) (z : B) : f z ∈ W := by
  let g := (f.comp i).codRestrict W.toSubring hW
  have hx : W.subtype.IsIntegralElem (f z) :=
    RingHom.IsIntegralElem.of_comp (f := g) ((hi z).map f)
  obtain ⟨a,ha⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := W)).mp hx
  exact ha ▸ a.property

/-- A faithful realization in an overfield converts the arbitrary-rank
valuation test for a collection of functions into integrality over them. -/
theorem integral_over_coordinates_of_detection (f : B →ₐ[k] K) (hf : Function.Injective f)
    (G : Set B) (h : ∀ W : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ W) →
      (∀ a ∈ G, f a ∈ W) → ∀ z : B, f z ∈ W) : Algebra.IsIntegral (Algebra.adjoin k G) B := by
  let C := Algebra.adjoin k G
  let : Algebra C K := (f.toRingHom.comp C.val.toRingHom).toAlgebra
  let g : B →ₐ[C] K := { f.toRingHom with commutes' := fun _ => rfl }
  constructor
  intro z
  apply (isIntegral_algHom_iff g hf).mp
  change f z ∈ integralClosure C K
  by_contra hz
  obtain ⟨W,hW,hn⟩ := (integralClosure C K).toSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn hz
  have hC (c : C) : f (c : B) ∈ W := hW ((integralClosure C K).algebraMap_mem c)
  have hk (c : k) : algebraMap k K c ∈ W := (f.commutes c) ▸ hC (algebraMap k C c)
  exact hn (h W hk (fun a ha => hC ⟨a,Algebra.subset_adjoin ha⟩) z)

omit [Algebra k B] in
/-- A stage integral over coordinate functions stays integral over their
images in the union. The target coefficient field may contain additional
constants which do not belong to the original stage. -/
theorem integral_over_mapped_coordinates {l : Type*} [Field l] [Algebra l B]
    (i : A →+* B) (hi : i.IsIntegral) (G : Set A)
    (hA : Algebra.IsIntegral (Algebra.adjoin k G) A) (T : Subalgebra l B)
    (hk : ∀ c : k, i (algebraMap k A c) ∈ T) (hG : ∀ z ∈ G, i z ∈ T) :
    Algebra.IsIntegral T B := by
  let C := Algebra.adjoin k G
  have hm {a : A} (ha : a ∈ C) : i a ∈ T := by
    induction ha using Algebra.adjoin_induction with
    | mem z hz => exact hG z hz
    | algebraMap c => exact hk c
    | add a b _ _ ha hb => rw [map_add]; exact T.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact T.mul_mem ha hb
  let j := (i.comp C.val.toRingHom).codRestrict T.toSubring (fun z => hm z.property)
  apply algebraMap_isIntegral_iff.mp
  apply RingHom.IsIntegral.tower_top j (algebraMap T B)
  change (i.comp (algebraMap C A)).IsIntegral
  exact RingHom.IsIntegral.trans _ _ (algebraMap_isIntegral_iff.mpr hA) hi

/-- Finiteness over the new endpoint and the same transverse coordinates,
in the very same affine ring, including the case of no transverse coordinates. -/
theorem finite_over_next_endpoint [Algebra.FiniteType k B] (i : A →ₐ[k] B)
    (f : B →ₐ[k] K) (hf : Function.Injective f) (hi : i.toRingHom.IsIntegral) {s : ℕ}
    (u : Fin s → A) (e : A) (x y : B) {l : Type*} [Field l] (g : l →+* K) (θ : l)
    (hconst : ∀ (W : ValuationSubring K) (c : l), W.valuation (g c) ≤ 1) {N m : ℕ}
    (hold : Algebra.IsIntegral (Algebra.adjoin k (insert e (Set.range u))) A)
    (step : ∀ W : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ W) →
      OrdinaryValueStep W.valuation (f (i e)) (f x) (f y)
        (transverseForm g θ (fun j => f (i (u j))))
        (transverseMaximum W.valuation (fun j => f (i (u j)))) N m) :
    Module.Finite (Algebra.adjoin k (insert x (Set.range (fun j => i (u j))))) B := by
  apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
  refine ⟨integral_over_coordinates_of_detection f hf _ ?_,
    Algebra.FiniteType.of_restrictScalars_finiteType k _ B⟩
  intro W hk hG z
  let v := W.valuation
  have hx : v (f x) ≤ 1 := (W.valuation_le_one_iff _).mpr (hG x (Set.mem_insert _ _))
  have hu j : v (f (i (u j))) ≤ 1 := (W.valuation_le_one_iff _).mpr
    (hG _ (Set.mem_insert_of_mem _ (Set.mem_range_self j)))
  have hU : transverseMaximum v (fun j => f (i (u j))) = 1 :=
    max_eq_left (Finset.sup_le fun j _ => hu j)
  have he : v (f (i e)) ≤ 1 := by
    by_contra! h
    have t := step W hk
    have htail : v (transverseForm g θ (fun j => f (i (u j)))) ≤ 1 :=
      transverseForm_le _ v (hconst W) _ _ 1 hu
    have hxy : 1 < v (f x * f y) := t.endpoint ▸ h
    have hc (j) (hj : j ∈ t.slots) : v (t.coeff j) ≤ max (v (f x * f y)) 1 ^ t.coefficientDegree := by
      exact (t.coefficient_bound j hj).trans_eq (congrArg (· ^ t.coefficientDegree)
        (congrArg₂ max (congrArg v t.endpoint) hU))
    have hh := ordinary_cone v t.slots t.coeff id (U := 1) le_rfl htail t.coefficientDegree_lt.le
      t.coefficientDegree_le t.slot_bound t.slotMax_lt t.ratioDegree_le hc t.equation hxy
      (by simpa only [one_pow] using (one_le_pow₀ hxy.le : 1 ≤ v (f x * f y) ^ m))
    exact hxy.not_ge (hh.2.2.trans (pow_le_one₀ zero_le hx))
  apply mem_valuation_of_integral_map i.toRingHom f.toRingHom hi W _ z
  intro a
  obtain ⟨d,hd⟩ := exists_degree_of_integral_coordinates (f.comp i) _ (hold.isIntegral a)
  apply (W.valuation_le_one_iff _).mp
  have hcoord : ∀ a ∈ insert e (Set.range u), v ((f.comp i) a) ≤ 1 := by
    rintro a (rfl | ⟨j,rfl⟩)
    · exact he
    · exact hu j
  change W.valuation ((f.comp i) a) ≤ 1
  simpa only [one_pow] using hd W 1 le_rfl hk hcoord

end HereditaryAtomicity.PrimeCounterexample.MixedProjection

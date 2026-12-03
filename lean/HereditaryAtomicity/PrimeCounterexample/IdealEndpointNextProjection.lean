import HereditaryAtomicity.PrimeCounterexample.IdealEndpointProjection
import HereditaryAtomicity.PrimeCounterexample.MixedReverseProjection
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedValue

/-! # The next finite projection for the actual marked ordinary equation

Integrality over the old generator H and transverse parameters gives a
single bound for all tagged coefficients and all valuations. Cubic
coefficients require only bounded constants. The new power generator
H′, together with the same transverse coordinates, again gives a finite
projection of the whole new affine stage.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointProjection

open MixedProjection TwoEndpointProjection
open scoped Polynomial

variable {k A B K : Type*} [Field k] [CommRing A] [CommRing B] [Field K]
  [Algebra k A] [Algebra k B] [Algebra k K]

/-- The degree is fixed before selecting the cubic, the exponents, or the
constant extension. The normalized endpoint is measured using its ℓth power. -/
theorem exists_marked_tag_degree (f : A →ₐ[k] K) {s ℓ : ℕ} (hℓ : 0 < ℓ)
    (H : A) (u : Fin s → A) (I : Finset ℕ) (a : ℕ → A)
    (hold : Algebra.IsIntegral (Algebra.adjoin k (insert H (Set.range u))) A) :
    ∃ d : ℕ, ∀ (W : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ W) →
      ∀ j ∈ I, (W.valuation (f (a j)))^ℓ ≤
        max (W.valuation (f H)) ((transverseMaximum W.valuation (f ∘ u))^ℓ) ^ d := by
  classical
  obtain ⟨b,hb⟩ := exists_degree_for_finite_coefficients f _ (I.image a)
    (fun z _ => hold.isIntegral z)
  refine ⟨b*ℓ,fun W hk j hj => ?_⟩
  let U := transverseMaximum W.valuation (f ∘ u)
  have hU : 1 ≤ U := le_max_left _ _
  have hU' : U ≤ U^ℓ := le_self_pow₀ hU hℓ.ne'
  let T := max (W.valuation (f H)) (U^ℓ)
  have h := hb W T ((hU.trans hU').trans (le_max_right _ _)) hk (by
    rintro z (rfl | ⟨i,rfl⟩)
    · exact le_max_left _ _
    · exact ((le_transverseMaximum W.valuation (f ∘ u) i).trans hU').trans (le_max_right _ _))
    (a j) (Finset.mem_image_of_mem a hj)
  exact (pow_mul T b ℓ) ▸ pow_le_pow_left₀ zero_le h ℓ

section Tagged
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

private theorem max_endpoint_pow (v : Valuation K Γ) {U : Γ} {x y H' : K} {ℓ : ℕ}
    (hx : x^ℓ=H') : max (v (x*y)) U ^ ℓ = max (v (H'*y^ℓ)) (U^ℓ) := by
  have he : (v (x*y))^ℓ = v (H'*y^ℓ) := by rw [←map_pow,mul_pow,hx]
  rw [← he]
  rcases le_total (v (x*y)) U with h | h
  · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ zero_le h ℓ)]
  · rw [max_eq_left h,max_eq_left (pow_le_pow_left₀ zero_le h ℓ)]

/-- The literal marked equation with tagged high slots and arbitrary constant
cubic defines the value step used by every following block-projection test. -/
def markedStep_of_tagged [IsAlgClosed K] {l : Type*} [Field l] (f : l →+* K)
    (hk : ∀ c, v (f c) ≤ 1) (I : Finset ℕ) (a : ℕ → K) (c₀ c₁ c₂ c₃ : l)
    {d h N m n ℓ q : ℕ} {H' y form : K} {U : Γ} (hU : 1 ≤ U)
    (hℓ : 0 < ℓ) (hm : m=ℓ*q)
    (heq : H'^q+y^n+(oldTagged I a ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map f)).eval y = form^N)
    (ha : ∀ j ∈ I, (v (a j))^ℓ ≤ max (v (H'*y^ℓ)) (U^ℓ)^d)
    (hI : ∀ j ∈ I, 6 < j ∧ j ≤ h) (hh : 6 ≤ h) (hd : d<N) (hdm : 4*d≤m)
    (hhm : 2*h<m) (hNm : N≤m) (hmn : m≤n) : MarkedStep v H' y form U ℓ N m := by
  let x := Classical.choose (IsAlgClosed.exists_pow_nat_eq H' hℓ)
  have hx : x^ℓ=H' := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq H' hℓ)
  have hxm : x^m=H'^q := by rw [hm,pow_mul,hx]
  let t := ordinaryValueStep_of_tagged v f hk I a c₀ c₁ c₂ c₃ hU (rfl : x*y = x*y)
    (hxm ▸ heq) (fun j hj => (pow_le_pow_iff_left₀ zero_le zero_le hℓ.ne').mp
      (by rw [pow_right_comm,max_endpoint_pow v hx]; exact ha j hj)) hI hh hd hdm hhm hNm hmn
  refine ⟨t.n,q,hm,t.coefficientDegree,t.slotMax,t.slots,t.coeff,?_,?_,t.slot_bound,
    t.coefficientDegree_lt,t.coefficientDegree_le,t.slotMax_lt,t.transverseDegree_le,t.ratioDegree_le⟩
  · exact hxm ▸ t.equation
  · intro j hj
    have h := pow_le_pow_left₀ zero_le (t.coefficient_bound j hj) ℓ
    rwa [pow_right_comm _ t.coefficientDegree ℓ,max_endpoint_pow v hx] at h

end Tagged

/-- Every valuation containing H′ and the transverse parameters contains
H, hence the entire old stage and its integral ordinary successor. -/
theorem finite_over_next_marked_endpoint [Algebra.FiniteType k B] [IsAlgClosed K]
    (i : A →ₐ[k] B) (f : B →ₐ[k] K) (hf : Function.Injective f) (hi : i.toRingHom.IsIntegral)
    {s : ℕ} (u : Fin s → A) (H : A) (H' y : B) {ℓ m N : ℕ} (hℓ : 0<ℓ)
    (hrec : i H=H'*y^ℓ) {l : Type*} [Field l] (g : l →+* K) (θ : l)
    (hconst : ∀ (W : ValuationSubring K) (c : l), W.valuation (g c)≤1)
    (hold : Algebra.IsIntegral (Algebra.adjoin k (insert H (Set.range u))) A)
    (step : ∀ (W : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ W) →
      MarkedStep W.valuation (f H') (f y) (transverseForm g θ (fun j => f (i (u j))))
        (transverseMaximum W.valuation (fun j => f (i (u j)))) ℓ N m) :
    Module.Finite (Algebra.adjoin k (insert H' (Set.range (fun j => i (u j))))) B := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (f H') hℓ
  have heq : (x*f y)^ℓ = f (i H) := by rw [mul_pow,hx,hrec,map_mul,map_pow]
  apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
  refine ⟨integral_over_coordinates_of_detection f hf _ ?_,Algebra.FiniteType.of_restrictScalars_finiteType k _ B⟩
  intro W hk hG z
  let v := W.valuation
  let u' (j : Fin s) := f (i (u j))
  have hx₀ : v x ≤ 1 := by
    have h : v (x^ℓ) ≤ 1 := hx ▸ (W.valuation_le_one_iff _).mpr (hG H' (Set.mem_insert _ _))
    rw [v.map_pow, ← one_pow ℓ] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le hℓ.ne').mp h
  have hu j : v (u' j) ≤ 1 := (W.valuation_le_one_iff _).mpr
    (hG _ (Set.mem_insert_of_mem _ (Set.mem_range_self j)))
  have hU : transverseMaximum v u'=1 := max_eq_left (Finset.sup_le fun j _ => hu j)
  have he : v (f (i H))≤1 := by
    by_contra! h
    have hxy : 1 < v (x*f y) := by
      by_contra! hxy
      rw [←heq,map_pow] at h
      exact h.not_ge (pow_le_one₀ zero_le hxy)
    let t := (step W hk).ordinary hℓ hx (rfl : x*f y=x*f y)
    have htail := transverseForm_le g v (hconst W) θ u' 1 hu
    have hc (j) (hj : j ∈ t.slots) : v (t.coeff j) ≤ max (v (x*f y)) 1 ^ t.coefficientDegree := by
      exact (t.coefficient_bound j hj).trans_eq (congrArg (fun a => max (v (x*f y)) a ^ t.coefficientDegree) hU)
    have hh := ordinary_cone v t.slots t.coeff id (U := 1) le_rfl htail t.coefficientDegree_lt.le
      t.coefficientDegree_le t.slot_bound t.slotMax_lt t.ratioDegree_le hc t.equation hxy
      (by simpa only [one_pow] using (one_le_pow₀ hxy.le : 1 ≤ v (x*f y)^m))
    exact hxy.not_ge (hh.2.2.trans (pow_le_one₀ zero_le hx₀))
  apply mem_valuation_of_integral_map i.toRingHom f.toRingHom hi W _ z
  intro a
  obtain ⟨d,hd⟩ := exists_degree_of_integral_coordinates (f.comp i) _ (hold.isIntegral a)
  apply (W.valuation_le_one_iff _).mp
  have hcoord : ∀ a ∈ insert H (Set.range u), v ((f.comp i) a) ≤ 1 := by
    rintro a (rfl | ⟨j,rfl⟩)
    · exact he
    · exact hu j
  change v ((f.comp i) a) ≤ 1
  simpa only [one_pow] using hd W 1 le_rfl hk hcoord

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointProjection

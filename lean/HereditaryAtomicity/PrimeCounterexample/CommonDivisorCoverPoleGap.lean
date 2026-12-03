import HereditaryAtomicity.PrimeCounterexample.OrdinaryBasisSize
import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverModel
import HereditaryAtomicity.CharTwoCounterexample.EndpointFibres
import Mathlib.Algebra.Polynomial.Roots

/-! # Detection of poles in the signed basis of a common-divisor cover

After clearing the largest coefficient pole, reduction on the two axes or
on the punctured hyperbola recovers every residue in a bounded signed sum.
The bounds on the number of sheets depend only on the width of that sum.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial
open scoped BigOperators Polynomial

variable {k : Type*} [Field k]

private theorem coefficients_zero_of_evaluations {ι : Type*} [Fintype ι]
    (e : ι → ℕ) (he : Function.Injective e) (c : ι → k) (s : Finset k)
    {D : ℕ} (hd : ∀ i, e i ≤ D) (hs : D < s.card)
    (hzero : ∀ x ∈ s, ∑ i, c i * x ^ e i = 0) : ∀ i, c i = 0 := by
  classical
  let P : k[X] := ∑ i, monomial (e i) (c i)
  have hP : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P s
    · intro x hx
      simpa [P,eval_finsetSum] using hzero x hx
    · exact (natDegree_sum_le_of_forall_le _ _ (fun i _ =>
        (natDegree_monomial_le (c i)).trans (hd i))).trans_lt hs
  intro i
  have h := congrArg (fun p : k[X] => p.coeff (e i)) hP
  simpa [P,finsetSum_coeff,coeff_monomial,he.eq_iff] using h

/-- The constant and both signs of powers up to width `J` are detected by
more than `J` distinct sheets on each component of the fibre `XY=0`.
The negative side starts in degree one. -/
theorem signed_residues_zero_on_axes {J : ℕ} (a : Fin (J+1) → k) (b : Fin J → k)
    (s t : Finset k) (hs : J < s.card) (ht : J < t.card)
    (hx : ∀ x ∈ s, ∑ i, a i * x ^ (i : ℕ) = 0)
    (hy : ∀ y ∈ t, a 0 + ∑ j, b j * y ^ ((j : ℕ)+1) = 0) :
    (∀ i, a i = 0) ∧ ∀ j, b j = 0 := by
  have ha := coefficients_zero_of_evaluations Fin.val Fin.val_injective a s
    (fun i => by have := i.isLt; omega) hs hx
  refine ⟨ha,coefficients_zero_of_evaluations (fun j : Fin J => j.val+1)
    (fun i j h => Fin.ext (Nat.succ.inj h)) b t (fun j => j.isLt) ht ?_⟩
  intro y hy'
  simpa [ha] using hy y hy'

/-- On `XY=T≠0`, more than `2J` distinct sheets detect every signed
coefficient. Clearing `X^J` gives exponents in the disjoint intervals
`[J,2J]` and `[0,J)`. -/
theorem signed_residues_zero_on_hyperbola {J : ℕ} (T : k) (hT : T ≠ 0)
    (a : Fin (J+1) → k) (b : Fin J → k) (s : Finset k) (hs : 2*J < s.card)
    (hx₀ : ∀ x ∈ s, x ≠ 0)
    (hzero : ∀ x ∈ s,
      (∑ i, a i * x ^ (i : ℕ)) + ∑ j, b j * (T/x)^((j : ℕ)+1) = 0) :
    (∀ i, a i = 0) ∧ ∀ j, b j = 0 := by
  classical
  let e : Fin (J+1) ⊕ Fin J → ℕ := Sum.elim (fun i => J+i.val) (fun j => J-(j.val+1))
  let c : Fin (J+1) ⊕ Fin J → k := Sum.elim a (fun j => b j * T^(j.val+1))
  have he : Function.Injective e := by
    rintro (i|i) (j|j) h <;> simp only [e,Sum.elim_inl,Sum.elim_inr] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · have := j.isLt; omega
    · have := i.isLt; omega
    · exact congrArg Sum.inr (Fin.ext (by have := i.isLt; have := j.isLt; omega))
  have hd : ∀ i, e i ≤ 2*J := by
    rintro (i|i) <;> dsimp [e] <;> have := i.isLt <;> omega
  have hc := coefficients_zero_of_evaluations e he c s hd hs (by
    intro x hx
    have hz := congrArg (fun v : k => v * x^J) (hzero x hx)
    rw [zero_mul,add_mul,Finset.sum_mul,Finset.sum_mul] at hz
    rw [Fintype.sum_sum_type]
    change (∑ i : Fin (J+1), a i * x^(J+i.val)) +
      (∑ j : Fin J, b j * T^(j.val+1) * x^(J-(j.val+1))) = 0
    convert hz using 1
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
      ring
    · apply Finset.sum_congr rfl
      intro j _
      have hpow : x^J = x^(j.val+1) * x^(J-(j.val+1)) := by
        rw [← pow_add, Nat.add_sub_of_le j.isLt]
      rw [hpow,div_pow]
      field_simp [hx₀ x hx])
  refine ⟨fun i => hc (.inl i), fun j => ?_⟩
  exact (mul_eq_zero.mp (hc (.inr j))).resolve_right (pow_ne_zero _ hT)

private theorem root_count [DecidableEq k] [IsAlgClosed k] (f : k[X]) (hf : f.Separable) :
    f.roots.toFinset.card = f.natDegree := by
  classical
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hf), ← (IsAlgClosed.splits f).natDegree_eq_card_roots]

/-- On the marked fibre the actual common-divisor equations detect every
coefficient of a sufficiently short signed sum. This includes the fibre with
inseparable multiplicities on the Y axis. -/
theorem signed_residues_zero_of_cover [IsAlgClosed k] (T H : k)
    {m n N Q J : ℕ} (hm : J < m) (hN : J < N) (hL : 2*J < n+m)
    (hm' : (m : k) ≠ 0) (hN' : (N : k) ≠ 0) (hn' : (n : k) = 0)
    (hL' : ((n+m : ℕ) : k) ≠ 0) (hn : 0 < n) (hnQ : n = Q*N)
    (hH : T = 0 → H = 1) (a : Fin (J+1) → k) (b : Fin J → k)
    (hv : ∀ x y : k, x*y = T → x^m+y^n=H →
      (∑ i, a i * x^(i : ℕ)) + ∑ j, b j * y^((j : ℕ)+1) = 0) :
    (∀ i, a i = 0) ∧ ∀ j, b j = 0 := by
  classical
  by_cases hT : T = 0
  · let roots (d : ℕ) := ((X^d-C (1 : k)).roots.toFinset)
    have count {d : ℕ} (hd : (d : k) ≠ 0) : (roots d).card = d := by
      exact (root_count _ (separable_X_pow_sub_C 1 hd one_ne_zero)).trans natDegree_X_pow_sub_C
    have unity {d : ℕ} {x : k} (hx : x ∈ roots d) : x^d = 1 := by
      have he := (mem_roots'.1 (Multiset.mem_toFinset.mp hx)).2
      simpa [IsRoot.def,sub_eq_zero] using he
    subst T
    obtain rfl := hH rfl
    refine signed_residues_zero_on_axes a b (roots m) (roots N) (by rwa [count hm'])
      (by rwa [count hN']) ?_ ?_
    · intro x hx
      simpa [hn.ne'] using hv x 0 (mul_zero _) (by simp [unity hx,hn.ne'])
    · intro y hy
      have hyn : y^n = 1 := by rw [hnQ,Nat.mul_comm,pow_mul,unity hy,one_pow]
      simpa [Finset.sum_ite_eq',zero_pow_eq] using hv 0 y (zero_mul _)
        (by simp [show m ≠ 0 by omega,hyn])
  · let P := OrdinaryPresentation.ratioEliminant T H 0 n m
    have hdeg := OrdinaryPresentation.isMonicOfDegree_ratioEliminant T H 0 (m := n)
      (show (0 : k[X]).natDegree < m by simp; omega)
    have hsep : P.Separable := by
      rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k]
      intro x
      by_cases hx : x = 0
      · subst x
        exact Or.inl (by simp [P,OrdinaryPresentation.ratioEliminant,hn.ne',hT])
      · right
        simp [P,OrdinaryPresentation.ratioEliminant,derivative_mul,derivative_X_pow,hn',-Nat.cast_add]
        rw [← map_pow,derivative_C,eval_zero,add_zero]
        exact mul_ne_zero hL' (pow_ne_zero _ hx)
    let s := P.roots.toFinset
    have hroot {x : k} (hx : x ∈ s) :
        x^(n+m) + x^n*(0-H) + T^n = 0 := by
      have he := (mem_roots'.1 (Multiset.mem_toFinset.mp hx)).2
      simpa only [IsRoot.def,P,OrdinaryPresentation.ratioEliminant,eval_add,eval_mul,
        eval_pow,eval_sub,eval_X,eval_C,eval_zero] using he
    have hunit (x : k) (hx : x ∈ s) : x ≠ 0 := by
      rintro rfl
      have := hroot hx
      simp [hn.ne',hT] at this
    apply signed_residues_zero_on_hyperbola T hT a b s
      (by rw [show s.card = n+m from (root_count P hsep).trans hdeg.natDegree_eq]; exact hL)
      hunit
    intro x hx
    have hxn := hunit _ hx
    apply hv x (T/x) (by field_simp)
    rw [div_pow]
    field_simp
    have he := hroot hx
    rw [pow_add] at he
    linear_combination he

/-- A pole among a finite family of coefficients gives a nonzero relation
in the residue field: divide by the coefficient of largest valuation and
reduce the integral element in every geometric lift. -/
theorem coefficients_regular_of_residue_detection {ι K E : Type*} [Fintype ι]
    [Field K] [Field E] [Algebra K E] (V : ValuationSubring K) [Algebra V k]
    [IsLocalHom (algebraMap V k)] [Algebra V E] [IsScalarTower V K E]
    (B : Subalgebra V E) (u : ι → B) (c : ι → K) (w : B)
    (hw : (w : E) = ∑ i, algebraMap K E (c i) * u i)
    (hres : ∀ a : ι → k, (∀ φ : B →ₐ[V] k, ∑ i, a i * φ (u i) = 0) → ∀ i, a i = 0) :
    ∀ i, c i ∈ V := by
  classical
  intro i
  by_contra hnot
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun o => V.valuation (c o))
    ⟨i,Finset.mem_univ i⟩
  have hlarge : 1 < V.valuation (c j) :=
    (lt_of_not_ge (fun h => hnot (V.mem_of_valuation_le_one _ h))).trans_le (hj i (Finset.mem_univ _))
  have hpos := zero_lt_one.trans hlarge
  have hne : c j ≠ 0 := by rintro h; simp [h] at hlarge
  let d : V := ⟨(c j)⁻¹,V.mem_of_valuation_le_one _ (by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ hlarge).le)⟩
  let c' (o : ι) : V := ⟨(c j)⁻¹*c o,V.mem_of_valuation_le_one _ (by
    rw [map_mul,map_inv₀,inv_mul_le_one₀ hpos]; exact hj _ (Finset.mem_univ _))⟩
  have hd : algebraMap V k d = 0 := by
    by_contra hd'
    have hu := (isUnit_map_iff (algebraMap V k) d).mp (isUnit_iff_ne_zero.mpr hd')
    have hm : d ∈ IsLocalRing.maximalIdeal V := (V.valuation_lt_one_iff _).mpr (by
      change V.valuation (c j)⁻¹ < 1
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlarge)
    exact hm hu
  have hcleared : algebraMap V B d * w = ∑ o, algebraMap V B (c' o) * u o := by
    apply Subtype.ext
    change algebraMap V E d * (w : E) = B.val (∑ o, algebraMap V B (c' o) * u o)
    rw [hw,Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro o _
    rw [map_mul,B.val.commutes,← mul_assoc,IsScalarTower.algebraMap_apply V K E d,
      IsScalarTower.algebraMap_apply V K E (c' o),← map_mul]
    rfl
  have hc := hres (fun o => algebraMap V k (c' o)) (by
    intro φ
    have h := congrArg φ hcleared
    simpa only [map_mul,AlgHom.commutes,hd,zero_mul,map_sum] using h.symm) j
  have hj' : c' j = 1 := Subtype.ext (inv_mul_cancel₀ hne)
  simp [hj'] at hc

/-- Every solution of the reduced affine equations lifts to the integral
overorder, including normalized points over critical sheets. -/
theorem exists_lift_of_presentation [IsAlgClosed k] {V S : Type*} [CommRing V]
    [CommRing S] [Algebra V S] [Algebra V k] (T H : V) {m n : ℕ}
    (f : OrdinaryPresentation.Ring T H 0 m n →ₐ[V] S)
    (hf : Function.Injective f) (hint : f.toRingHom.IsIntegral)
    (x y : k) (hxy : x*y=algebraMap V k T) (hrel : x^m+y^n=algebraMap V k H) :
    ∃ φ : S →ₐ[V] k, φ (f (OrdinaryPresentation.endpoint T H 0 m n)) = x ∧
      φ (f (OrdinaryPresentation.ratio T H 0 m n)) = y := by
  let g := OrdinaryPresentation.lift T H 0 m n x y hxy (by simpa using hrel)
  obtain ⟨φ,hφ⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral
    f.toRingHom hf hint g.toRingHom
  have he (r) : φ (f r) = g r := DFunLike.congr_fun hφ r
  let ψ : S →ₐ[V] k := ⟨φ, fun v => by
    change φ (algebraMap V S v) = algebraMap V k v
    rw [← f.commutes,he,g.commutes]⟩
  exact ⟨ψ,(he _).trans (OrdinaryPresentation.lift_endpoint ..),
    (he _).trans (OrdinaryPresentation.lift_ratio ..)⟩

/-- In an integral overorder of the actual cover, a short signed expansion
has no coefficient pole at the old point. The residue hypotheses permit
critical points of the second parameter. -/
theorem regular_coefficients_at_cover_point [IsAlgClosed k] {K E : Type*}
    [Field K] [Field E] [Algebra K E] (V : ValuationSubring K) [Algebra V k]
    [IsLocalHom (algebraMap V k)] [Algebra V E] [IsScalarTower V K E]
    (B : Subalgebra V E) (T H : V) {m n N Q J : ℕ}
    (hm : J < m) (hN : J < N) (hL : 2*J < n+m)
    (hm' : (m : k) ≠ 0) (hN' : (N : k) ≠ 0) (hn' : (n : k) = 0)
    (hL' : ((n+m : ℕ) : k) ≠ 0) (hn : 0 < n) (hnQ : n = Q*N)
    (hH : algebraMap V k T = 0 → algebraMap V k H = 1)
    (f : OrdinaryPresentation.Ring T H 0 m n →ₐ[V] B)
    (hf : Function.Injective f) (hint : f.toRingHom.IsIntegral)
    (a : Fin (J+1) → K) (b : Fin J → K) (w : B)
    (hw : (w : E) =
      (∑ i, algebraMap K E (a i) * (f (OrdinaryPresentation.endpoint T H 0 m n) : E)^i.val) +
        ∑ j, algebraMap K E (b j) * (f (OrdinaryPresentation.ratio T H 0 m n) : E)^(j.val+1)) :
    (∀ i, a i ∈ V) ∧ ∀ j, b j ∈ V := by
  let x := f (OrdinaryPresentation.endpoint T H 0 m n)
  let y := f (OrdinaryPresentation.ratio T H 0 m n)
  let u : Fin (J+1) ⊕ Fin J → B := Sum.elim (fun i => x^i.val) (fun j => y^(j.val+1))
  have hc := coefficients_regular_of_residue_detection (k := k) V B u (Sum.elim a b) w
    (by simpa [Fintype.sum_sum_type,u,x,y] using hw) (by
      intro c hzero
      obtain ⟨h₁,h₂⟩ := signed_residues_zero_of_cover (algebraMap V k T) (algebraMap V k H)
        hm hN hL hm' hN' hn' hL' hn hnQ hH (fun i => c (.inl i)) (fun j => c (.inr j)) (by
          intro s t hst hr
          obtain ⟨φ,hφ,hψ⟩ := exists_lift_of_presentation T H f hf hint s t hst hr
          simpa [Fintype.sum_sum_type,u,x,y,hφ,hψ] using hzero φ)
      rintro (i|j)
      · exact h₁ i
      · exact h₂ j)
  exact ⟨fun i => hc (.inl i),fun j => hc (.inr j)⟩

open scoped IntermediateField

/-- For a generic solution of full degree the residue tests apply to its
actual normalization over the old valuation ring. Only integrality of the
element is needed at the affine point. -/
theorem regular_coefficients_of_integral_root [IsAlgClosed k] {K E : Type*}
    [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (V : ValuationSubring K) [Algebra V k] [IsLocalHom (algebraMap V k)]
    [Algebra V E] [IsScalarTower V K E] (T H : V) (x y : E) {m n N Q J : ℕ}
    (hT : T ≠ 0) (hxy : x*y = algebraMap V E T) (hrel : x^m+y^n=algebraMap V E H)
    (hgen : K⟮x,y⟯ = ⊤) (hdeg : Module.finrank K E = m+n)
    (hm : J < m) (hN : J < N) (hL : 2*J < n+m)
    (hm' : (m : k) ≠ 0) (hN' : (N : k) ≠ 0) (hn' : (n : k) = 0)
    (hL' : ((n+m : ℕ) : k) ≠ 0) (hn : 0 < n) (hnQ : n = Q*N)
    (hH : algebraMap V k T = 0 → algebraMap V k H = 1)
    (a : Fin (J+1) → K) (b : Fin J → K) (w : E) (hint : IsIntegral V w)
    (hw : w = (∑ i, algebraMap K E (a i)*x^i.val) + ∑ j, algebraMap K E (b j)*y^(j.val+1)) :
    (∀ i, a i ∈ V) ∧ ∀ j, b j ∈ V := by
  let S := Algebra.adjoin V ({x,y} : Set E)
  obtain ⟨e,hex,hey⟩ := exists_raw_presentation T H x y hT (by omega) hn hxy hrel hgen hdeg
  let : Module.Finite V S := Module.Finite.of_basis
    ((OrdinaryPresentation.signedBasis T H 0 hT (by omega) (by simpa using hn)).map e.toLinearEquiv)
  let C := integralClosure V E
  have hle : S ≤ C := fun a ha =>
    (isIntegral_algHom_iff S.val Subtype.val_injective).mpr (IsIntegral.of_finite V (⟨a,ha⟩ : S))
  let f := (Subalgebra.inclusion hle).comp e.toAlgHom
  let : Algebra (OrdinaryPresentation.Ring T H 0 m n) C := f.toRingHom.toAlgebra
  let : IsScalarTower V (OrdinaryPresentation.Ring T H 0 m n) C :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have hi : f.toRingHom.IsIntegral := algebraMap_isIntegral_iff.mpr (Algebra.IsIntegral.tower_top (R := V))
  have hf : Function.Injective f := (Subalgebra.inclusion_injective hle).comp e.injective
  apply regular_coefficients_at_cover_point (k := k) V C T H hm hN hL hm' hN' hn' hL' hn hnQ hH
    f hf hi a b (⟨w,hint⟩ : C)
  change w = (∑ i, algebraMap K E (a i) * (e (OrdinaryPresentation.endpoint T H 0 m n) : E)^i.val) +
    ∑ j, algebraMap K E (b j) * (e (OrdinaryPresentation.ratio T H 0 m n) : E)^(j.val+1)
  simpa only [hex,hey] using hw

/-- The short signed coefficients belong to the actual old affine
normalization. Integrality is tested at all height-one places, with the
geometric fibres taken over their respective algebraically closed residue
fields. -/
theorem regular_coefficients_of_affine_normalization {A K E : Type*}
    [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field E] [Algebra K E] [FiniteDimensional K E] [Algebra A E] [IsScalarTower A K E]
    (p : ℕ) [Fact p.Prime] [CharP A p] (T H : A) (x y : E) {m n N Q J : ℕ}
    (hT : T ≠ 0) (hxy : x*y=algebraMap A E T) (hrel : x^m+y^n=algebraMap A E H)
    (hgen : K⟮x,y⟯ = ⊤) (hdeg : Module.finrank K E = m+n)
    (hm : J < m) (hN : J < N) (hL : 2*J < n+m)
    (hm' : ¬ p ∣ m) (hN' : ¬ p ∣ N) (hn' : p ∣ n) (hL' : ¬ p ∣ n+m)
    (hn : 0 < n) (hnQ : n=Q*N)
    (hH : ∀ v : IsDedekindDomain.HeightOneSpectrum A, T ∈ v.asIdeal → H-1 ∈ v.asIdeal)
    (a : Fin (J+1) → K) (b : Fin J → K) (w : E) (hint : IsIntegral A w)
    (hw : w = (∑ i, algebraMap K E (a i)*x^i.val) + ∑ j, algebraMap K E (b j)*y^(j.val+1)) :
    (∀ i, a i ∈ (algebraMap A K).range) ∧ ∀ j, b j ∈ (algebraMap A K).range := by
  have hloc (v : IsDedekindDomain.HeightOneSpectrum A) :
      (∀ i, v.valuation K (a i) ≤ 1) ∧ ∀ j, v.valuation K (b j) ≤ 1 := by
    let V := v.valuationSubringAtPrime K
    let Ω := AlgebraicClosure (IsLocalRing.ResidueField V)
    let σ := (algebraMap (IsLocalRing.ResidueField V) Ω).comp (IsLocalRing.residue V)
    let : Algebra V Ω := σ.toAlgebra
    let : IsLocalHom (algebraMap V Ω) := inferInstanceAs (IsLocalHom σ)
    let : Algebra V E := ((algebraMap K E).comp V.subtype).toAlgebra
    let : IsScalarTower V K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let : IsScalarTower A V E := IsScalarTower.of_algebraMap_eq fun u =>
      IsScalarTower.algebraMap_apply A K E u
    let : CharP Ω p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      simpa only [map_natCast,map_zero] using congrArg (σ.comp (algebraMap A V)) (CharP.cast_eq_zero A p))
    have hσ (u : A) : algebraMap V Ω (algebraMap A V u) = 0 ↔ u ∈ v.asIdeal := by
      change algebraMap (IsLocalRing.ResidueField V) Ω (IsLocalRing.residue V (algebraMap A V u)) = 0 ↔ _
      rw [map_eq_zero,IsLocalRing.residue_eq_zero_iff,IsLocalization.AtPrime.to_map_mem_maximal_iff V v.asIdeal]
    have hH' : algebraMap V Ω (algebraMap A V T) = 0 → algebraMap V Ω (algebraMap A V H) = 1 := by
      intro h
      have hz := (hσ (H-1)).mpr (hH v ((hσ T).mp h))
      simpa only [map_sub,map_one,sub_eq_zero] using hz
    have hT' : algebraMap A V T ≠ 0 := by
      intro h
      apply hT
      apply IsFractionRing.injective A K
      simpa only [IsScalarTower.algebraMap_apply A V K,map_zero] using congrArg (algebraMap V K) h
    have hq := regular_coefficients_of_integral_root (k := Ω) V (algebraMap A V T) (algebraMap A V H)
      x y hT' (hxy.trans (IsScalarTower.algebraMap_apply A V E _))
      (hrel.trans (IsScalarTower.algebraMap_apply A V E _)) hgen hdeg hm hN hL
      (fun h => hm' ((CharP.cast_eq_zero_iff Ω p m).mp h))
      (fun h => hN' ((CharP.cast_eq_zero_iff Ω p N).mp h))
      ((CharP.cast_eq_zero_iff Ω p n).mpr hn')
      (fun h => hL' ((CharP.cast_eq_zero_iff Ω p (n+m)).mp h)) hn hnQ hH' a b w
      (hint.tower_top (A := V)) hw
    exact ⟨fun i => v.valuationSubringAtPrime_le_valuation (hq.1 i),
      fun j => v.valuationSubringAtPrime_le_valuation (hq.2 j)⟩
  constructor
  · intro i
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    exact fun v => (hloc v).1 i
  · intro j
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    exact fun v => (hloc v).2 j

open scoped WithZero
open OrdinaryPresentation OrdinaryBasisSize

/-- The absolute exponent of an entry of the ordinary signed basis. -/
def signedIndex {m n : ℕ} : Fin (n+1) ⊕ Fin (m-1) → ℕ :=
  Sum.elim Fin.val (fun j => j.val+1)

/-- Clearing the denominator and bounding the total pole leaves a bounded
signed support. All quantities are in the same discrete pole scale, so a
common ramification multiplier cancels from the resulting inequality. -/
theorem signed_support_bound {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (v : Valuation B ℤᵐ⁰) (x y : B) {m n : ℕ} (hm : 0 < m)
    (hv : PoleClasses (A := A) v x y m n) (c : Fin (n+1) ⊕ Fin (m-1) → A)
    (lower den top : ℤ) (hx : lower ≤ (v x).log) (hy : lower ≤ (v y).log)
    (hden : ∀ i, c i ≠ 0 → -den ≤ (v (algebraMap A B (c i))).log)
    (hsum : (v (∑ i, algebraMap A B (c i) * signedPowers x y m n i)).log ≤ top)
    {i} (hi : c i ≠ 0) : (signedIndex i : ℤ)*lower ≤ top+den := by
  have h := (term_pole_le_signed_sum hm hv c hi).trans hsum
  have hl := hden _ hi
  have hpower : (signedIndex i : ℤ)*lower ≤ (v (signedPowers x y m n i)).log := by
    rcases i with a|b
    · simpa only [signedIndex,Sum.elim_inl,signedPowers,map_pow,WithZero.log_pow,Int.nsmul_eq_mul]
        using mul_le_mul_of_nonneg_left hy (Int.natCast_nonneg a.val)
    · simpa only [signedIndex,Sum.elim_inr,signedPowers,map_pow,WithZero.log_pow,Int.nsmul_eq_mul]
        using mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg (b.val+1))
  omega

/-- A conductor for the actual cover gives signed-basis coefficients with a
common denominator. The numerator of every coefficient belongs to the old
affine order. -/
theorem exists_signed_expansion_of_conductor {A K E : Type*} [CommRing A] [IsDomain A]
    [Field K] [Field E] [Algebra A K] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    (T H : A) {m n : ℕ} (hT : T ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (f : Ring T H 0 m n →ₐ[A] E) (z : K) (hz : z ≠ 0) (b : ℕ) (w : E)
    (hclear : algebraMap K E (z^b)*w ∈ Set.range f) :
    ∃ c : Fin (n+1) ⊕ Fin (m-1) → A,
      w = ∑ i, algebraMap K E (algebraMap A K (c i) / z^b) *
        signedPowers (f (endpoint T H 0 m n)) (f (ratio T H 0 m n)) m n i := by
  classical
  let basis := signedBasis T H 0 hT hm (by simpa using hn)
  obtain ⟨g,hg⟩ := hclear
  have hbas (i) : f (basis i) =
      signedPowers (f (endpoint T H 0 m n)) (f (ratio T H 0 m n)) m n i := by
    cases i <;> simp [basis,signedBasis,signedPowers]
  refine ⟨fun i => basis.repr g i,?_⟩
  calc
    w = (algebraMap K E (z^b))⁻¹*f g := by rw [hg,← mul_assoc,inv_mul_cancel₀ (by simpa using pow_ne_zero b hz),one_mul]
    _ = _ := by
      conv_lhs => rw [← basis.sum_repr g,map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,hbas,Algebra.smul_def,map_div₀,IsScalarTower.algebraMap_apply A K E]
      ring

/-- The pole cutoff obtained from a fixed integral conductor. The right side
contains only the pole of the seed, the conductor exponent and the size
bound for the element. -/
theorem exists_bounded_support_of_conductor {A K E : Type*} [CommRing A] [IsDomain A]
    [Field K] [Field E] [Algebra A K] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    (T H : A) {m n : ℕ} (hT : T ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (f : Ring T H 0 m n →ₐ[A] E) (z : K) (hz : z ≠ 0) (b : ℕ) (w : E)
    (hclear : algebraMap K E (z^b)*w ∈ Set.range f)
    (v : Valuation E ℤᵐ⁰) (hv : PoleClasses (A := K) v (f (endpoint T H 0 m n))
      (f (ratio T H 0 m n)) m n)
    (hreg : ∀ a : A, algebraMap A K a ≠ 0 → 0 ≤ (v (algebraMap A E a)).log)
    (lower top : ℤ) (hx : lower ≤ (v (f (endpoint T H 0 m n))).log)
    (hy : lower ≤ (v (f (ratio T H 0 m n))).log) (hw : (v w).log ≤ top) :
    ∃ c : Fin (n+1) ⊕ Fin (m-1) → K,
      w = ∑ i, algebraMap K E (c i) *
        signedPowers (f (endpoint T H 0 m n)) (f (ratio T H 0 m n)) m n i ∧
      ∀ i, c i ≠ 0 → (signedIndex i : ℤ)*lower ≤ top+(b : ℤ)*(v (algebraMap K E z)).log := by
  obtain ⟨d,hd⟩ := exists_signed_expansion_of_conductor T H hT hm hn f z hz b w hclear
  let c i := algebraMap A K (d i) / z^b
  refine ⟨c,hd,?_⟩
  intro i hci
  apply signed_support_bound v _ _ hm hv c lower _ top hx hy _ (hd ▸ hw) hci
  intro j hj
  have hnz : algebraMap A K (d j) ≠ 0 := by
    intro h
    exact hj (by simp [c,h])
  have hreg' := hreg (d j) hnz
  rw [IsScalarTower.algebraMap_apply A K E] at hreg'
  dsimp only [c]
  rw [map_div₀,map_pow,map_div₀,map_pow,WithZero.log_div (hv.old_ne _ hnz)
    (pow_ne_zero _ (hv.old_ne _ hz)),WithZero.log_pow,Int.nsmul_eq_mul]
  omega

private theorem sum_castLE_of_vanishing {U : Type*} [AddCommMonoid U] {s t : ℕ}
    (hst : s ≤ t) (f : Fin t → U) (hv : ∀ j, s ≤ j.val → f j = 0) :
    ∑ j : Fin t, f j = ∑ i : Fin s, f (Fin.castLE hst i) := by
  classical
  let I := Finset.univ.map (Fin.castLEEmb hst)
  have h : ∑ j ∈ I, f j = ∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ I)
    intro j _ hj
    apply hv
    by_contra! h
    exact hj (Finset.mem_map.mpr ⟨⟨j.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩)
  simpa [I] using h.symm

/-- Express the full signed sum as the two truncated polynomials used by
the geometric residue test. A slot outside the conductor width vanishes. -/
theorem truncate_signed_sum {U : Type*} [CommRing U] (x y : U) {m n J : ℕ}
    (hm : J < m) (hn : J ≤ n) (c : Fin (n+1) ⊕ Fin (m-1) → U)
    (hzero : ∀ i, J < signedIndex i → c i = 0) :
    let a : Fin (J+1) → U := Fin.cases (c (.inl 0))
      (fun j => c (.inr (Fin.castLE (by omega : J ≤ m-1) j)))
    let b (j : Fin J) := c (.inl (Fin.castLE hn j).succ)
    ∑ i, c i * signedPowers x y m n i =
      (∑ i, a i * x^i.val) + ∑ j, b j * y^(j.val+1) := by
  dsimp only
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin (n+1), c (.inl i)*y^i.val) +
    (∑ j : Fin (m-1), c (.inr j)*x^(j.val+1)) = _
  rw [Fin.sum_univ_succ (fun i : Fin (n+1) => c (.inl i)*y^i.val),
    Fin.sum_univ_succ (fun i : Fin (J+1) => _*x^i.val)]
  rw [sum_castLE_of_vanishing hn (fun j : Fin n => c (.inl j.succ)*y^j.succ.val)
    (fun j hj => by rw [hzero (.inl j.succ) (by simpa [signedIndex] using hj),zero_mul])]
  rw [sum_castLE_of_vanishing (by omega : J ≤ m-1) (fun j : Fin (m-1) => c (.inr j)*x^(j.val+1))
    (fun j hj => by rw [hzero (.inr j) (by simpa [signedIndex] using hj),zero_mul])]
  simp only [Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Fin.val_succ,Fin.val_castLE,pow_zero,mul_one]
  abel

/-- Once reduction has excluded affine coefficient poles, a sum of pole at
most `top` is its constant term when both coordinates have larger pole. -/
theorem signed_sum_eq_constant_of_regular_coefficients
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (v : Valuation B ℤᵐ⁰) (x y : B) {m n : ℕ} (hm : 0 < m)
    (hv : PoleClasses (A := A) v x y m n) (c : Fin (n+1) ⊕ Fin (m-1) → A)
    {top : ℤ} (ht : 0 ≤ top) (hx : top < (v x).log) (hy : top < (v y).log)
    (hc : ∀ i, c i ≠ 0 → 0 ≤ (v (algebraMap A B (c i))).log)
    (hsum : (v (∑ i, algebraMap A B (c i) * signedPowers x y m n i)).log ≤ top) :
    ∑ i, algebraMap A B (c i) * signedPowers x y m n i = algebraMap A B (c (.inl 0)) := by
  classical
  rw [Finset.sum_eq_single (.inl 0)]
  · simp [signedPowers]
  · intro i _ hi
    suffices hz : c i = 0 by simp [hz]
    by_contra hn
    have h := signed_support_bound v x y hm hv c (top+1) 0 top (by omega) (by omega)
      (fun j hj => by simpa using hc j hj) hsum hn
    have hpos : (1 : ℤ) ≤ signedIndex i := by
      rcases i with a|b
      · have ha : a ≠ 0 := fun h => hi (congrArg Sum.inl h)
        have ha' : a.val ≠ 0 := fun h => ha (Fin.ext h)
        simp only [signedIndex,Sum.elim_inl]
        omega
      · simp [signedIndex]
    have hbig := mul_le_mul_of_nonneg_right hpos (by omega : 0 ≤ top+1)
    omega
  · simp

/-- The pole gap for a genuine finite affine cover. The bound is in the
new discrete scale. A conductor clears the input into the actual signed
presentation; regularity of coefficients is proved on every old affine
place. The output is an element of the preceding affine normalization. -/
theorem old_function_of_small_pole {A K E : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [Algebra A E] [IsScalarTower A K E] (p : ℕ) [Fact p.Prime] [CharP A p]
    (T H : A) {m n N Q J : ℕ} (hT : T ≠ 0)
    (hm : J < m) (hN : J < N) (hL : 2*J < n+m) (hJn : J ≤ n)
    (hm' : ¬p ∣ m) (hN' : ¬p ∣ N) (hn' : p ∣ n) (hL' : ¬p ∣ n+m)
    (hn : 0 < n) (hnQ : n=Q*N)
    (hH : ∀ v : IsDedekindDomain.HeightOneSpectrum A, T ∈ v.asIdeal → H-1 ∈ v.asIdeal)
    (f : Ring T H 0 m n →ₐ[A] E)
    (x y : E) (hex : f (endpoint T H 0 m n) = x) (hey : f (ratio T H 0 m n) = y)
    (hgen : K⟮x,y⟯=⊤) (hdeg : Module.finrank K E = m+n)
    (v : Valuation E ℤᵐ⁰) (hv : PoleClasses (A := K) v x y m n)
    (hreg : ∀ a : A, algebraMap A K a ≠ 0 → 0 ≤ (v (algebraMap A E a)).log)
    (z : K) (hz : z ≠ 0) (b : ℕ)
    (lower top : ℤ) (ht : 0 ≤ top) (htl : top < lower)
    (hx : lower ≤ (v x).log) (hy : lower ≤ (v y).log)
    (hwidth : ∀ j : ℕ, (j : ℤ)*lower ≤ top+(b : ℤ)*(v (algebraMap K E z)).log → j ≤ J)
    (w : E) (hint : IsIntegral A w) (hclear : algebraMap K E (z^b)*w ∈ Set.range f)
    (hw : (v w).log ≤ top) : w ∈ (algebraMap A E).range := by
  classical
  subst x
  subst y
  let x := f (endpoint T H 0 m n)
  let y := f (ratio T H 0 m n)
  obtain ⟨c,hs,hb⟩ := exists_bounded_support_of_conductor T H hT (by omega) hn f z hz b w hclear
    v hv hreg lower top hx hy hw
  have hzero (i) (h : J < signedIndex i) : c i = 0 := by
    by_contra h'
    exact h.not_ge (hwidth _ (hb i h'))
  let a : Fin (J+1) → K := Fin.cases (c (.inl 0))
    (fun j => c (.inr (Fin.castLE (by omega : J ≤ m-1) j)))
  let d (j : Fin J) := c (.inl (Fin.castLE hJn j).succ)
  have htrunc := truncate_signed_sum x y hm hJn (fun i => algebraMap K E (c i))
    (fun i hi => by rw [hzero i hi,map_zero])
  have had (i : Fin (J+1)) : algebraMap K E (a i) =
      Fin.cases (algebraMap K E (c (.inl 0)))
        (fun j => algebraMap K E (c (.inr (Fin.castLE (by omega : J ≤ m-1) j)))) i := by
    cases i using Fin.cases <;> rfl
  have he : w = (∑ i, algebraMap K E (a i)*x^i.val) + ∑ j, algebraMap K E (d j)*y^(j.val+1) := by
    simp only [had]
    exact hs.trans htrunc
  have hxy : x*y=algebraMap A E T := by
    change f _ * f _ = _
    rw [← map_mul,mul_coordinates,f.commutes]
  have hr : x^m+y^n=algebraMap A E H := by
    have h := congrArg f (coordinate_equation T H (0 : Polynomial A) m n)
    simpa [x,y] using h
  obtain ⟨ha,hd⟩ := regular_coefficients_of_affine_normalization p T H x y hT hxy hr hgen hdeg
    hm hN hL hm' hN' hn' hL' hn hnQ hH a d w hint he
  have hc (i) : c i ∈ (algebraMap A K).range := by
    rcases i with i|j
    · cases i using Fin.cases with
      | zero => exact ha 0
      | succ i =>
        by_cases hi : i.val < J
        · exact hd ⟨i.val,hi⟩
        · rw [hzero (.inl i.succ) (by simp [signedIndex]; omega)]
          exact (algebraMap A K).range.zero_mem
    · by_cases hj : j.val < J
      · exact ha (Fin.succ (⟨j.val,hj⟩ : Fin J))
      · rw [hzero (.inr j) (by simp [signedIndex]; omega)]
        exact (algebraMap A K).range.zero_mem
  have hbound (i) (hi : c i ≠ 0) : 0 ≤ (v (algebraMap K E (c i))).log := by
    obtain ⟨r,hr⟩ := hc i
    simpa only [← hr,← IsScalarTower.algebraMap_apply A K E] using hreg r (hr.trans_ne hi)
  obtain ⟨r,hr⟩ := hc (.inl 0)
  refine ⟨r,?_⟩
  rw [IsScalarTower.algebraMap_apply A K E,hr,hs]
  exact (signed_sum_eq_constant_of_regular_coefficients v _ _ (by omega) hv c ht (htl.trans_le hx)
    (htl.trans_le hy) hbound (hs ▸ hw)).symm

/-- Choose the width from the fixed conductor first, then choose an actual
balanced prime cover beyond both interpolation thresholds. Every occupied
exponent satisfying the term bound fits strictly inside this width. -/
theorem exists_prime_beyond_support_bound {p Q : ℕ} (hp : p.Prime) (hQ : 0 < Q)
    (b cutoff : ℕ) (seedSize rootSize : ℚ) (hT : 6 < rootSize) :
    ∃ J L m n N : ℕ, L.Prime ∧ cutoff < L ∧ p < L ∧ L=m+n ∧ n=Q*N ∧ ¬p ∣ N ∧
      J<m ∧ J<N ∧ 2*J<L ∧
      2*L<5*m ∧ 5*m<3*L ∧ 2*L<5*n ∧ 5*n<3*L ∧
      ∀ j : ℕ, (j : ℚ)*(2*rootSize/5) ≤ 1+(b : ℚ)*seedSize → j<J := by
  have ht : 0 < 2*rootSize/5 := by linarith
  obtain ⟨J,hJ⟩ := exists_nat_gt ((1+(b : ℚ)*seedSize)/(2*rootSize/5))
  obtain ⟨L,m,n,N,hL,hbig,hpL,hN,he,hn,hp',hm₁,hm₂,hn₁,hn₂⟩ :=
    exists_cover_exponents hp hQ (cutoff+5*J+1)
  refine ⟨J,L,m,n,N,hL,by omega,hpL,he,hn,hp',by omega,by omega,by omega,
    hm₁,hm₂,hn₁,hn₂,?_⟩
  intro j hj
  exact_mod_cast ((le_div_iff₀ ht).mpr hj).trans_lt hJ

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

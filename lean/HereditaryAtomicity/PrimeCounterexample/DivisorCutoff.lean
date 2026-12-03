import HereditaryAtomicity.CharTwoCounterexample.SmallDivisorDescent
import HereditaryAtomicity.CharTwoCounterexample.EndpointFibres
import HereditaryAtomicity.PrimeCounterexample.DivisorFloor

/-!
# Small divisors at a cutoff and a surviving endpoint

Ordinary steps contribute bounded powers of their ratio. Balanced steps retain
every element of size below one. A point where the dividend survives rules out
all ordinary ratios at and after that point, placing each small divisor back in
one explicit affine stage. The pole lattice of that stage supplies the floor.
-/

namespace HereditaryAtomicity.PrimeCounterexample.DivisorCutoff

open CharTwoCounterexample SmallDivisorDescent StageUnion

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]
variable {A : ℕ →o Subalgebra k K}

/-- A single cutoff after the first protected round, for a fixed top size and
a uniform bound on its protected multiplicities. -/
noncomputable def ordinaryDivisorCutoff (first R : ℕ) (topSize : ℝ) : ℕ :=
  max first (max R ⌈2 * topSize⌉₊)

theorem ordinaryDivisorCutoff_spec {first R i m M : ℕ} {topSize endpointSize : ℝ}
    (hi : ordinaryDivisorCutoff first R topSize < i)
    (hm : i ≤ m) (hM : 2 ^ (i + 3) * m < M) (he : 1 ≤ endpointSize) :
    first < i ∧ 2 * m * R ≤ M ∧ 2 * topSize < m * endpointSize := by
  unfold ordinaryDivisorCutoff at hi
  obtain ⟨hfirst, hrest⟩ := max_lt_iff.mp hi
  obtain ⟨hR, hceil⟩ := max_lt_iff.mp hrest
  have hRpow : R ≤ 2^i := hR.le.trans (show i < 2^i from Nat.lt_two_pow_self).le
  have h2R : 2 * R ≤ 2 ^ (i + 3) := calc
    _ ≤ (2 ^ 3) * (2 ^ i) := Nat.mul_le_mul (by decide) hRpow
    _ = _ := by rw [pow_add, Nat.mul_comm]
  have hs : 2 * topSize < (i : ℝ) := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hceil)
  refine ⟨hfirst, ?_, ?_⟩
  · calc
      2 * m * R = (2 * R) * m := by ac_rfl
      _ ≤ 2 ^ (i + 3) * m := Nat.mul_le_mul_right m h2R
      _ ≤ M := hM.le
  · exact (hs.trans_le (Nat.cast_le.mpr hm)).trans_le
      (le_mul_of_one_le_right (Nat.cast_nonneg m) he)

/-- Successor integrality suffices for every finite transition. -/
theorem isIntegral_stage_inclusion (A : ℕ →o Subalgebra k K)
    (hint : ∀ i, (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom.IsIntegral)
    {i j : ℕ} (hij : i ≤ j) : (Subalgebra.inclusion (A.monotone hij)).toRingHom.IsIntegral := by
  induction j, hij using Nat.le_induction with
  | base => exact RingHom.isIntegral_of_surjective _ (fun a => ⟨a, rfl⟩)
  | succ j hij ih =>
    exact RingHom.IsIntegral.trans (Subalgebra.inclusion (A.monotone hij)).toRingHom
      (Subalgebra.inclusion (A.monotone (Nat.le_succ j))).toRingHom ih (hint j)

/-- A normal stage reflects divisibility from the integral union. Only this
stage need be integrally closed. A cofactor in the union appears at a
finite stage, and transitivity supplies the integral finite transition. -/
theorem stage_dvd_iff_dvd_in_union (A : ℕ →o Subalgebra k K)
    (hint : ∀ i, (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom.IsIntegral)
    (j : ℕ) [IsIntegrallyClosed (A j)] (g f : A j) :
    g ∣ f ↔ inclusion A j g ∣ inclusion A j f := by
  refine ⟨map_dvd (inclusion A j), ?_⟩
  rintro ⟨d, hd⟩
  obtain ⟨i, hi⟩ := (mem_ring A).mp d.property
  let h := A.monotone (Nat.le_max_left j i)
  let d' : A (max j i) := ⟨(d : K), A.monotone (Nat.le_max_right j i) hi⟩
  exact dvd_of_integral_inclusion h (isIntegral_stage_inclusion A hint (Nat.le_max_left j i))
    ⟨d', Subtype.ext (congrArg (fun x : ring A => (x : K)) hd)⟩

/-- Relative-index form of finite-stage descent at a cutoff. The assumption
on the divisor is taken in the original union. Every support index is less
than the known stage of the divisor, even if the given cofactor occurs later. -/
theorem stage_divisor_form_of_union_dvd (A : ℕ →o Subalgebra k K) (c n : ℕ)
    (f : A c) (hf : f ≠ 0) (ordinary : ℕ → Prop)
    (t : ∀ i, A (i+1)) (size : K → ℝ) (R : ℕ)
    (steps : InterleavedDivisorSteps (afterCutoff A c) f (fun i => ordinary (c+i))
      (fun i => t (c+i)) size R)
    (hint : ∀ i, (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom.IsIntegral)
    [IsIntegrallyClosed (A (c+n))]
    (g : A (c+n)) (hg : inclusion A (c+n) g ∣ inclusion A c f) (hsmall : size g < 1) :
    ∃ (b : A c) (s : Finset ℕ) (a : ℕ → ℕ), b ∣ f ∧ size b ≤ size g ∧
      (∀ i ∈ s, i < n ∧ ordinary (c+i) ∧ 0 < a i ∧ a i ≤ R) ∧
      (g : K) = b * ∏ i ∈ s, (t (c+i) : K) ^ a i := by
  let f' : A (c+n) := Subalgebra.inclusion (A.monotone (Nat.le_add_right c n)) f
  have hdiv : g ∣ f' := (stage_dvd_iff_dvd_in_union A hint _ g f').mpr hg
  exact steps.stage_divisor_form hf n g hdiv hsmall

/-- Reindex a finite product of positive-weight ratios after a cutoff.
The client chooses the property of the absolute index and the weight,
for example the ordinary-step condition and a further upper bound. -/
theorem shift_ratio_product {B : Type*} [CommMonoid B]
    (c : ℕ) (s : Finset ℕ) (a : ℕ → ℕ) (t : ℕ → B) (P : ℕ → ℕ → Prop)
    (hs : ∀ i ∈ s, P (c+i) (a i)) :
    ∃ (support : Finset ℕ) (weight : ℕ → ℕ),
      (∀ i ∈ support, c ≤ i ∧ P i (weight i)) ∧ (∀ i ∉ support, weight i = 0) ∧
      (∏ i ∈ s, t (c+i) ^ a i) = ∏ i ∈ support, t i ^ weight i := by
  classical
  let shift : ℕ ↪ ℕ := ⟨fun i => c+i, fun _ _ => Nat.add_left_cancel⟩
  let support := s.map shift
  let weight (i : ℕ) := if i ∈ support then a (i-c) else 0
  have hw (i) (hi : i ∈ s) : weight (shift i) = a i := by
    have hmem : shift i ∈ support := Finset.mem_map.mpr ⟨i, hi, rfl⟩
    simp only [weight, hmem, ↓reduceIte]
    change a (c + i - c) = a i
    rw [Nat.add_sub_cancel_left]
  refine ⟨support, weight, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨Nat.le_add_right c i, (hw i hi).symm ▸ hs i hi⟩
  · intro i hi
    simp only [weight, hi, ↓reduceIte]
  · rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i hi => by rw [hw i hi]; rfl

/-- A small divisor already in stage j uses ratios from steps whose source
lies in the interval [c,j), even for a divisibility witness from the union. -/
theorem small_stage_divisor_form_after_cutoff (A : ℕ →o Subalgebra k K) {c j : ℕ}
    (hcj : c ≤ j) (f : A c) (hf : f ≠ 0)
    (ordinary : ℕ → Prop) (t : ∀ i, A (i+1)) (size : K → ℝ) (R : ℕ)
    (steps : InterleavedDivisorSteps (afterCutoff A c) f (fun i => ordinary (c+i))
      (fun i => t (c+i)) size R)
    (hint : ∀ i, (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom.IsIntegral)
    [IsIntegrallyClosed (A j)] (g : A j)
    (hg : inclusion A j g ∣ inclusion A c f) (hsmall : size g < 1) :
    ∃ (b : A c) (s : Finset ℕ) (a : ℕ → ℕ), b ∣ f ∧ size b ≤ size g ∧
      (∀ i ∈ s, c ≤ i ∧ i < j ∧ ordinary i ∧ 0 < a i ∧ a i ≤ R) ∧
      (∀ i ∉ s, a i = 0) ∧ (g : K) = b * ∏ i ∈ s, (t i : K) ^ a i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hcj
  obtain ⟨b, s, a, hb, hsize, hs, hprod⟩ :=
    stage_divisor_form_of_union_dvd A c n f hf ordinary t size R steps hint g hg hsmall
  obtain ⟨s', a', hs', hz, hprod'⟩ := shift_ratio_product c s a (fun i => (t i : K))
    (fun i u => i < c+n ∧ ordinary i ∧ 0 < u ∧ u ≤ R)
    (fun i hi => ⟨Nat.add_lt_add_left (hs i hi).1 c, (hs i hi).2⟩)
  exact ⟨b, s', a', hb, hsize, hs', hz, hprod.trans (congrArg (fun x : K => b*x) hprod')⟩

/-- Translate the cutoff tower normal form to the original stage indices.
An index records the *source* of a step, so `i = c` labels the first possible
ratio after stage `c`. The coefficient and its divisibility live in `A c`. -/
theorem small_divisor_form_after_cutoff {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    (A : ℕ →o Subalgebra k K) (c : ℕ) (f : A c) (hf : f ≠ 0)
    (ordinary : ℕ → Prop) (t : ∀ i, A (i + 1)) (size : K → ℝ) (R : ℕ)
    (steps : InterleavedDivisorSteps (afterCutoff A c) f (fun i => ordinary (c + i))
      (fun i => t (c + i)) size R)
    (g : StageUnion.ring A) (hg : g ∣ StageUnion.inclusion A c f) (hsmall : size g < 1) :
    ∃ (b : A c) (s : Finset ℕ) (a : ℕ → ℕ), b ∣ f ∧ size b ≤ size g ∧
      (∀ i ∈ s, c ≤ i ∧ ordinary i ∧ 0 < a i ∧ a i ≤ R) ∧
      (∀ i ∉ s, a i = 0) ∧ (g : K) = b * ∏ i ∈ s, (t i : K) ^ a i := by
  classical
  obtain ⟨j, u, v, hu, huv⟩ := StageUnion.exists_stage_of_dvd A hg
  let lift : A j →ₐ[k] A (c + j) := Subalgebra.inclusion (A.monotone (Nat.le_add_left j c))
  have hgu : (g : K) = (lift u : K) := (congrArg (fun z : StageUnion.ring A => (z : K)) hu).symm
  have hdiv : lift u ∣ cutoffInStage (afterCutoff A c) f j :=
    ⟨lift v, Subtype.ext (congrArg (fun z : StageUnion.ring A => (z : K)) huv).symm⟩
  obtain ⟨b, s, a, hb, hbsize, hsup, hprod⟩ := steps.stage_divisor_form hf j (lift u) hdiv
    (show size (lift u) < 1 from hgu ▸ hsmall)
  obtain ⟨s', a', hs', hz, hprod'⟩ := shift_ratio_product c s a (fun i => (t i : K))
    (fun i u => ordinary i ∧ 0 < u ∧ u ≤ R) (fun i hi => (hsup i hi).2)
  exact ⟨b, s', a', hb, hbsize.trans_eq (congrArg size hgu.symm), hs', hz,
    hgu.trans (hprod.trans (congrArg (fun x : K => (b : K)*x) hprod'))⟩

/-- The one-step geometry needed for iteration. A balanced step contributes
only its gap. Old divisibility is reflected by normality and integrality. -/
theorem interleaved_of_normal_integral_steps (B : ℕ →o Subalgebra k K) (f : B 0)
    (ordinary : ℕ → Prop) (t : ∀ i, B (i + 1)) (size : K → ℝ) (R : ℕ)
    (hnormal : ∀ i, IsIntegrallyClosed (B i))
    (hint : ∀ i, (Subalgebra.inclusion (B.monotone (Nat.le_succ i))).toRingHom.IsIntegral)
    (hadd : ∀ i (x y : B i), x ≠ 0 → y ≠ 0 → size ((x : K) * y) = size x + size y)
    (hnonneg : ∀ i (x : B i), x ≠ 0 → 0 ≤ size x)
    (hordinary : ∀ i, ordinary i → ∀ g : B (i+1),
      g ∣ cutoffInStage B f (i+1) → size g < 1 → ∃ (b : B i) (a : ℕ),
        b ∣ cutoffInStage B f i ∧ a ≤ R ∧ (g : K) = b * (t i : K) ^ a)
    (hgap : ∀ i, ¬ ordinary i → ∀ g : B (i+1), (g : K) ∉ B i → 1 ≤ size g) :
    InterleavedDivisorSteps B f ordinary t size R where
  size_le_of_dvd := size_le_of_stage_dvd B size hadd hnonneg
  ordinary_descends := hordinary
  repair_mem i hi g hs := by_contra fun h => (hs.not_ge (hgap i hi g h)).elim
  repair_reflects i _ _ hd := by
    let := hnormal i
    exact dvd_of_integral_inclusion (B.monotone (Nat.le_succ i)) (hint i) hd

/-- For a divisor in cutoff normal form, excluding the ordinary ratios from
stage `j` onward places the whole divisor in the single stage `max c j`. -/
theorem divisor_mem_max_stage {c j : ℕ} {t : ∀ i, A (i + 1)} {ordinary : ℕ → Prop}
    {g f : ring A} (hg : g ∣ f) (b : A c) (s : Finset ℕ) (a : ℕ → ℕ)
    (hs : ∀ i ∈ s, ordinary i ∧ 0 < a i)
    (hform : (g : K) = b * ∏ i ∈ s, (t i : K) ^ a i)
    (havoid : ∀ i ≥ j, ordinary i → ¬ inclusion A (i+1) (t i) ∣ f) :
    (g : K) ∈ A (max c j) := by
  classical
  let y (i : ℕ) : ring A := inclusion A (i+1) (t i)
  have hD : g = inclusion A c b * ∏ i ∈ s, y i ^ a i := by
    apply Subtype.ext
    change (ring A).val g = (ring A).val (inclusion A c b * ∏ i ∈ s, y i ^ a i)
    simp only [map_mul, map_prod, map_pow]
    exact hform
  rw [hform]
  apply mul_mem (A.monotone (Nat.le_max_left c j) b.property)
  apply prod_mem
  intro i hi
  have hdiv : y i ∣ g := by
    rw [hD]
    exact ((dvd_pow_self (y i) (hs i hi).2.ne').trans
      (Finset.dvd_prod_of_mem (fun l => y l ^ a l) hi)).mul_left _
  have hlt : i < j := lt_of_not_ge fun h => havoid i h (hs i hi).1 (hdiv.trans hg)
  exact pow_mem (A.monotone (hlt.trans_le (Nat.le_max_right c j)) (t i).property) _

/-- A positive element of one discrete stage has size at least that stage's
quantum. The zero element may have an arbitrary assigned size. -/
theorem stage_quantum_le (L : NonnegativeAdditiveLength (ring A)) {n : ℕ}
    {δ : ℝ} (hδ : 0 < δ)
    (hlattice : ∀ x : A n, x ≠ 0 → ∃ m : ℤ, L.degree (inclusion A n x) = δ * m)
    {g : ring A} (hg : g ≠ 0) (hpos : 0 < L.degree g) (hmem : (g : K) ∈ A n) :
    δ ≤ L.degree g := by
  let x : A n := ⟨g, hmem⟩
  have hx : x ≠ 0 := fun h => hg (Subtype.ext (congrArg (fun z : A n => (z : K)) h))
  obtain ⟨m, hm⟩ := hlattice x hx
  change L.degree g = δ * (m : ℝ) at hm
  have hmpos : 0 < (m : ℝ) := (mul_pos_iff_of_pos_left hδ).mp (hm ▸ hpos)
  have hmnat : 1 ≤ m := by
    have h : (0 : ℤ) < m := by exact_mod_cast hmpos
    omega
  rw [hm]
  exact le_mul_of_one_le_right hδ.le (by exact_mod_cast hmnat)

/-- For the normalization with seed size eight, the pole order of the seed
gives an explicit quantum on a fixed stage. -/
theorem stage_quantum_eq_eight_div (L : NonnegativeAdditiveLength (ring A)) {i : ℕ}
    (pole : A i → ℤ) (z : A i) (hz : 0 < pole z)
    (hsize : ∀ x : A i, x ≠ 0 → L.degree (inclusion A i x) = 8 * (pole x : ℝ) / pole z) :
    0 < 8 / (pole z : ℝ) ∧ ∀ x : A i, x ≠ 0 →
      ∃ m : ℤ, L.degree (inclusion A i x) = (8 / (pole z : ℝ)) * m := by
  have h : (0 : ℝ) < pole z := by exact_mod_cast hz
  refine ⟨by positivity, fun x hx => ⟨pole x, ?_⟩⟩
  rw [hsize x hx]
  ring

/-- Nondivisibility by a radical endpoint gives a geometric point where the
endpoint vanishes and the chosen affine function survives. The constant field
here may differ from the ring over which a tower is presented. -/
theorem exists_surviving_point_of_not_dvd {k' B F : Type*} [Field k'] [CommRing B]
    [IsDomain B] [Field F] [IsAlgClosed F] [Algebra k' B] [Algebra k' F]
    [Algebra.FiniteType k' B] {e x : B} (he : IsRadical e) (hx : ¬ e ∣ x) :
    ∃ P : B →+* F, P e = 0 ∧ P x ≠ 0 := by
  by_contra! h
  exact hx ((dvd_iff_vanishes_on_geometric_fibre (k := k') (Ω := F) he).mpr
    (fun P hP => h P.toRingHom hP))

/-- A balanced step retains the old endpoint. Any geometric lift across the
integral inclusion therefore stays on its zero fibre. -/
theorem exists_endpoint_lift_of_integral {F : Type*} [Field F] [IsAlgClosed F]
    {U V : Subalgebra k K} (h : U ≤ V) (hint : (Subalgebra.inclusion h).toRingHom.IsIntegral)
    (e : U) (P : U →+* F) (he : P e = 0) :
    ∃ Q : V →+* F, Q.comp (Subalgebra.inclusion h).toRingHom = P ∧
      Q (Subalgebra.inclusion h e) = 0 := by
  obtain ⟨Q, hQ⟩ := exists_extend_geometric_point_of_isIntegral
    (Subalgebra.inclusion h).toRingHom (Subalgebra.inclusion_injective _) hint P
  exact ⟨Q, hQ, (DFunLike.congr_fun hQ e).trans he⟩

/-- A ratio zero at a continuation of a surviving endpoint excludes divisibility
in the union. Relative integrality of successive steps suffices even when the
base of the tower is the constant field. -/
theorem not_dvd_pow_of_surviving_point {F : Type*} [Field F] [IsAlgClosed F]
    (endpoint : ∀ i, A i)
    (hint : ∀ i, (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom.IsIntegral)
    (hactive : ∀ i (P : A i →+* F), P (endpoint i) = 0 → ∃ Q : A (i+1) →+* F,
      Q.comp (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom = P ∧
      Q (endpoint (i+1)) = 0)
    {j i : ℕ} (hji : j ≤ i) (P : A j →+* F) (hP : P (endpoint j) = 0)
    (x : A j) (hx : P x ≠ 0) (t : A (i+1))
    (hzero : ∀ Q : A i →+* F, Q (endpoint i) = 0 → ∃ T : A (i+1) →+* F,
      T.comp (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom = Q ∧ T t = 0)
    (n : ℕ) : ¬ inclusion A (i+1) t ∣ (inclusion A j x) ^ n := by
  let hmono : Monotone (fun l => (A l).toSubring) := fun _ _ h => A.monotone h
  obtain ⟨T, hT, ht⟩ := exists_zero_ratio_point hmono endpoint hactive hji P hP t hzero
  rintro ⟨u, hu⟩
  obtain ⟨l, hl⟩ := (mem_ring A).mp u.property
  let m := max (i+1) l
  have him : i+1 ≤ m := Nat.le_max_left _ _
  have hlm : l ≤ m := Nat.le_max_right _ _
  have hjm := hji.trans ((Nat.le_succ i).trans him)
  obtain ⟨U, hU, _⟩ := exists_point_over_of_step hmono (fun _ _ => True) (fun s Q _ => by
    obtain ⟨V, hV⟩ := exists_extend_geometric_point_of_isIntegral
      (Subalgebra.inclusion (A.monotone (Nat.le_succ s))).toRingHom
      (Subalgebra.inclusion_injective _) (hint s) Q
    exact ⟨V, hV, trivial⟩) him T trivial
  have hrel : (Subalgebra.inclusion (A.monotone hjm) x) ^ n =
      Subalgebra.inclusion (A.monotone him) t * (⟨u, A.monotone hlm hl⟩ : A m) :=
    Subtype.ext (congrArg (fun z : ring A => (z : K)) hu)
  have hUt : U (Subalgebra.inclusion (A.monotone him) t) = 0 :=
    (DFunLike.congr_fun hU t).trans ht
  have hUx : U (Subalgebra.inclusion (A.monotone hjm) x) = P x :=
    (DFunLike.congr_fun hU (Subalgebra.inclusion (A.monotone (hji.trans (Nat.le_succ i))) x)).trans
      (DFunLike.congr_fun hT x)
  have h := congrArg U hrel
  rw [map_pow, map_mul, hUt, zero_mul, hUx] at h
  exact pow_ne_zero n hx h

section Floor

variable {c j R : ℕ} {ordinary : ℕ → Prop} {t : ∀ i, A (i+1)} {size : K → ℝ}
variable (L : NonnegativeAdditiveLength (ring A))
    (hsize : ∀ g : ring A, L.degree g = size g)
    {f : A c}
    (steps : InterleavedDivisorSteps (afterCutoff A c) f (fun i => ordinary (c+i))
      (fun i => t (c+i)) size R)

include hsize steps

/-- The explicit lower bound on every small positive divisor is the pole
quantum of stage `max c j`. The cutoff and its protected multiplicity bound
belong to this particular dividend. -/
theorem cutoff_quantum_le_of_avoids_late_ratios (hf : f ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hlattice : ∀ x : A (max c j), x ≠ 0 →
      ∃ m : ℤ, L.degree (inclusion A (max c j) x) = δ * m)
    (havoid : ∀ i ≥ j, ordinary i → ¬ inclusion A (i+1) (t i) ∣ inclusion A c f)
    {g : ring A} (hg : g ∣ inclusion A c f) (hpos : 0 < L.degree g)
    (hsmall : L.degree g < 1) : δ ≤ L.degree g := by
  obtain ⟨b, s, a, _, _, hs, _, hform⟩ :=
    small_divisor_form_after_cutoff A c f hf ordinary t size R steps g hg (hsize g ▸ hsmall)
  have hmem := divisor_mem_max_stage hg b s a (fun i hi => ⟨(hs i hi).2.1, (hs i hi).2.2.1⟩)
    hform havoid
  apply stage_quantum_le L hδ hlattice _ hpos hmem
  exact ne_zero_of_dvd_ne_zero (fun h => hf (Subtype.ext (congrArg
    (fun v : ring A => (v : K)) h))) hg

/-- If the endpoint vanishes and `x` survives at a geometric point, every
power of `x` has a divisor floor whenever the tail descent for that power
starts. Each power may use its own cutoff. -/
theorem surviving_power_hasDivisorFloor {F : Type*} [Field F] [IsAlgClosed F]
    (endpoint : ∀ i, A i)
    (hint : ∀ i, (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom.IsIntegral)
    (hactive : ∀ i (P : A i →+* F), P (endpoint i) = 0 → ∃ Q : A (i+1) →+* F,
      Q.comp (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom = P ∧
      Q (endpoint (i+1)) = 0)
    (hzero : ∀ i, ordinary i → ∀ P : A i →+* F, P (endpoint i) = 0 →
      ∃ Q : A (i+1) →+* F,
        Q.comp (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom = P ∧ Q (t i) = 0)
    (x : A j) (P : A j →+* F) (hP : P (endpoint j) = 0) (hx : P x ≠ 0)
    (n : ℕ) (hrep : inclusion A c f = (inclusion A j x) ^ n)
    {δ : ℝ} (hδ : 0 < δ)
    (hlattice : ∀ v : A (max c j), v ≠ 0 →
      ∃ m : ℤ, L.degree (inclusion A (max c j) v) = δ * m) :
    HasDivisorFloor L ((inclusion A j x) ^ n) := by
  have hx0 : x ≠ 0 := fun h => hx (by rw [h, map_zero])
  have hpow : (inclusion A j x) ^ n ≠ 0 := pow_ne_zero _ (fun h =>
    hx0 (Subtype.ext (congrArg (fun v : ring A => (v : K)) h)))
  have hf : f ≠ 0 := fun h => hpow (by rw [← hrep, h, map_zero])
  rw [← hrep]
  refine ⟨δ, hδ, fun g hg hpos hsmall =>
    cutoff_quantum_le_of_avoids_late_ratios L hsize steps hf hδ hlattice ?_ hg hpos hsmall⟩
  intro i hji ho
  rw [hrep]
  exact not_dvd_pow_of_surviving_point endpoint hint hactive hji P hP x hx (t i) (hzero i ho) n

end Floor

end HereditaryAtomicity.PrimeCounterexample.DivisorCutoff

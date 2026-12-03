import HereditaryAtomicity.PrimeCounterexample.MixedOrbitSeparation
import HereditaryAtomicity.CharTwoCounterexample.InertiaFibres
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Simple tangent cubics for the geometric mixed label graphs

Fixing a double contact at a point leaves a two-parameter family of
cubics. After removing the prescribed square, each component belongs
to a linear pencil. Its possible new multiple roots lie in the zeros
of a Wronskian depending on the slope. This construction uses no
division by two and gives exact order two in characteristic two as well.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedSimpleTangency

open Polynomial
open scoped Polynomial

noncomputable section

variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

private theorem exists_eval_ne (f : K[X]) (h : f ≠ 0) : ∃ x, f.eval x ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := f.roots.toFinset.finite_toSet.exists_notMem
  exact ⟨x, fun he => hx (Multiset.mem_toFinset.mpr ((mem_roots h).mpr he))⟩

/-- A common slope and intercept make all the primitive linear pencils
separable and disjoint from a prescribed finite set of coordinates. -/
theorem exists_separable_pencils [IsAlgClosed K] (A B : I → K[X]) (hB : ∀ i, B i ≠ 0)
    (hprim : ∀ i t, (B i).eval t = 0 → (A i).eval t ≠ 0) (T : Finset K) :
    ∃ b s : K, b ≠ 0 ∧ ∀ i,
      let P := A i + B i * (C s + C b * X)
      P.Separable ∧ ∀ t ∈ T, P.eval t ≠ 0 := by
  classical
  choose z hz using fun i => exists_eval_ne (B i) (hB i)
  let W (i : I) := (A i).derivative * B i - A i * (B i).derivative
  let badSlope (i : I) := -(W i).eval (z i) / (B i).eval (z i)^2
  obtain ⟨b, hb⟩ := (insert 0 (Finset.univ.image badSlope)).finite_toSet.exists_notMem
  have hb0 : b ≠ 0 := fun he => hb (by simp [he])
  let D (i : I) := W i + C b * B i ^ 2
  have hD (i) : D i ≠ 0 := by
    intro he
    have hval := congrArg (eval (z i)) he
    simp only [D, eval_add, eval_mul, eval_C, eval_pow, eval_zero] at hval
    apply hb
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, (eq_div_iff (pow_ne_zero 2 (hz i))).mpr ?_ |>.symm⟩
    linear_combination hval
  let E (i : I) := T ∪ (D i).roots.toFinset
  let badIntercept (i : I) (t : K) := -(A i).eval t / (B i).eval t - b*t
  obtain ⟨s, hs⟩ := (Finset.univ.biUnion fun i => (E i).image (badIntercept i)).finite_toSet.exists_notMem
  let P (i : I) := A i + B i * (C s + C b * X)
  have hgood (i t) (ht : t ∈ E i) : (P i).eval t ≠ 0 := by
    intro he
    simp only [P, eval_add, eval_mul, eval_C, eval_X] at he
    by_cases hzB : (B i).eval t = 0
    · exact hprim i t hzB (by simpa [hzB] using he)
    apply hs
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨t, ht, ?_⟩⟩
    unfold badIntercept
    field_simp
    linear_combination -he
  refine ⟨b, s, hb0, fun i => ⟨?_, fun t ht => hgood i t (Finset.mem_union_left _ ht)⟩⟩
  change (P i).Separable
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K _ _]
  intro t
  simp only [coe_aeval_eq_eval]
  by_contra! he
  have hid : (P i).derivative * B i - P i * (B i).derivative = D i := by
    simp only [P, D, W, derivative_add, derivative_mul, derivative_C, derivative_X, zero_mul,
      mul_one, zero_add]
    ring
  have hr : (D i).eval t = 0 := by rw [← hid]; simp [he.1, he.2]
  exact hgood i t (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots (hD i)).mpr hr))) he.1

open MixedSpecialization

omit [Infinite K] in
/-- The second Hasse derivative detects exact quadratic contact even in
characteristic two. Removing the square gives its value without a factorial. -/
theorem second_jet (a : K) (R : K[X]) :
    (hasseDeriv 2 ((X-C a)^2 * R)).eval a = R.eval a := by
  rw [← taylor_coeff, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
    coeff_X_pow_mul, taylor_coeff_zero]

omit [Infinite K] in
/-- Given a coordinate at which the slope coefficient is invertible, the
affine linear function matching the prescribed tangent gives a square factor. -/
private theorem tangent_line (U V : K[X]) (a : K) (ha : V.eval a ≠ 0) :
    ∃ u v : K, ∃ B : K[X],
      U + V * (C u + C v * (X-C a)) = (X-C a)^2 * B := by
  let u := -U.eval a / V.eval a
  let v := -(U.derivative.eval a + V.derivative.eval a * u) / V.eval a
  let P := U + V * (C u + C v * (X-C a))
  have hz : P.eval a = 0 := by simp [P, u]; field_simp; ring
  have hd : P.derivative.eval a = 0 := by
    simp [P, v, derivative_mul]
    field_simp
    ring
  obtain ⟨H, hH⟩ := dvd_iff_isRoot.mpr hz
  have h := congrArg (fun f : K[X] => f.derivative.eval a) hH
  change P.derivative.eval a = _ at h
  rw [hd] at h
  have hh : H.eval a = 0 := by simpa [derivative_mul] using h.symm
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hh
  exact ⟨u, v, R, by change P = _; rw [hH,hR]; ring⟩

open Classical in
/-- A single genuine cubic has one double point on any chosen graph and
simple, mutually disjoint residual fibres on all geometric components.
The determinant hypothesis says that the rational graphs are distinct. -/
theorem exists_isolated_tangency [IsAlgClosed K] (U V : I → K[X]) (i₀ : I)
    (hv : ∀ i, V i ≠ 0) (hprim : ∀ i t, (V i).eval t = 0 → (U i).eval t ≠ 0)
    (hdist : Pairwise fun i j => U i * V j - U j * V i ≠ 0) :
    ∃ (c : Parameters K) (a : K) (R : I → K[X]), c.2.2.2 ≠ 0 ∧
      (∀ i, U i + V i * polynomial c = (if i = i₀ then (X-C a)^2 else 1) * R i) ∧
      (∀ i, (R i).Separable ∧ (R i).eval a ≠ 0) ∧
      Pairwise (fun i j => IsCoprime (R i) (R j)) := by
  classical
  let det (i j : I) := U i * V j - U j * V i
  let Z := Finset.univ.biUnion fun i => (V i).roots.toFinset ∪
    Finset.univ.biUnion fun j => (det i j).roots.toFinset
  have hZ (i j : I) {t : K} (hij : i ≠ j) (ht : (det i j).eval t = 0) : t ∈ Z := by
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ <|
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Multiset.mem_toFinset.mpr
        ((mem_roots (hdist hij)).mpr ht)⟩⟩
  obtain ⟨a, ha⟩ := Z.finite_toSet.exists_notMem
  have hv₀ : (V i₀).eval a ≠ 0 := fun he => ha <| Finset.mem_biUnion.mpr
    ⟨i₀, Finset.mem_univ _, Finset.mem_union_left _ <| Multiset.mem_toFinset.mpr
      ((mem_roots (hv i₀)).mpr he)⟩
  obtain ⟨u,v,H,hH⟩ := tangent_line (U i₀) (V i₀) a hv₀
  let L := C u + C v * (X-C a)
  let M := (X-C a : K[X])^2
  let P (i : I) := U i + V i * L
  have h0 : P i₀ = M * H := hH
  have hvan : (P i₀).eval a = 0 := by rw [h0]; simp [M]
  let A (i : I) := if i = i₀ then H else P i
  let B (i : I) := if i = i₀ then V i else V i * M
  have hB (i) : B i ≠ 0 := by
    by_cases hi : i = i₀
    · simpa only [B, ite_eq_left hi] using hv i
    · simpa [B, hi, M] using And.intro (hv i) (X_sub_C_ne_zero a)
  have hcross (i j : I) (t : K) (c : K[X]) (hi : (U i + V i*c).eval t = 0)
      (hj : (U j + V j*c).eval t = 0) : (det i j).eval t = 0 := by
    simp only [eval_add, eval_mul] at hi hj
    simp only [det, eval_sub, eval_mul]
    linear_combination (V j).eval t * hi - (V i).eval t * hj
  have hAB (i t) (ht : (B i).eval t = 0) : (A i).eval t ≠ 0 := by
    by_cases hi : i = i₀
    · subst i
      simp only [B, A, ite_true] at ht ⊢
      intro he
      have hh := congrArg (eval t) h0
      exact hprim i₀ t ht (by simpa [P, ht, he] using hh)
    · simp only [A, B, ite_eq_right hi, eval_mul, mul_eq_zero] at ht ⊢
      intro he
      rcases ht with hv' | hM
      · exact hprim i t hv' (by simpa [P, hv'] using he)
      · have heq : t = a := by simpa [M, sub_eq_zero] using hM
        subst t
        exact ha (hZ i i₀ hi (hcross i i₀ a L he hvan))
  obtain ⟨b,s,hb,hgood⟩ := exists_separable_pencils A B hB hAB (insert a Z)
  let c : Parameters K := (u-v*a+s*a^2, v-2*a*s+b*a^2, s-2*a*b, b)
  have hpoly : polynomial c = L + M*(C s + C b*X) := by
    simp only [c, polynomial, MixedOrdinary.cubic, L, M, map_sub, map_add, map_mul, map_pow,
      map_ofNat]
    ring
  let R (i : I) := A i + B i*(C s + C b*X)
  have hfact (i) : U i + V i * polynomial c = (if i = i₀ then M else 1) * R i := by
    rw [hpoly, mul_add, ← add_assoc]
    change P i + _ = _
    by_cases hi : i = i₀
    · subst i
      simp only [A,B,R,ite_true,h0]
      ring
    · simp only [A,B,R,ite_eq_right hi,one_mul]
      ring
  refine ⟨c,a,R,hb,hfact,fun i => ⟨(hgood i).1, (hgood i).2 a (Finset.mem_insert_self ..)⟩, ?_⟩
  intro i j hij
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K _ _]
  intro t
  simp only [coe_aeval_eq_eval]
  by_contra! he
  have hroot (l : I) (hl : (R l).eval t = 0) : (U l + V l*polynomial c).eval t = 0 := by
    rw [hfact,eval_mul,hl,mul_zero]
  exact (hgood i).2 t (Finset.mem_insert_of_mem (hZ i j hij (hcross i j t _ (hroot i he.1) (hroot j he.2)))) he.1


open OrdinaryPresentation

open Classical in
private noncomputable def graphSlope (e : K) (m : ℕ) : K[X] :=
  if e = 0 then 1 else X ^ m

omit [Infinite K] in
private theorem graph_linear (e w : K) (T : K[X]) (m n : ℕ) :
    graph e w T m n = C (graphSlope e m) * X + C ((graph e w T m n).eval 0) := by
  classical
  by_cases he : e = 0 <;> simp [graph, graphSlope, he]

omit [Infinite K] in
private theorem graph_primitive (e w : K) (T : K[X]) {m n : ℕ} (hm : 0 < m) (t : K)
    (hv : (graphSlope e m).eval t = 0) : ((graph e w T m n).eval 0).eval t ≠ 0 := by
  classical
  by_cases he : e = 0
  · simp [graphSlope, he] at hv
  · have ht : t = 0 := by simpa [graphSlope, he, hm.ne'] using hv
    simp [graph, he, ht, ratioEliminant, hm.ne']

open Classical in
/-- Every geometric tagged component admits a cubic tangent to it alone.
The second Hasse derivative at the double point is nonzero, the other roots
are simple, and distinct components have disjoint specializations. -/
theorem exists_simple_tangent_tagged [IsAlgClosed K] {J : Type*} [Fintype J]
    (e w : I → K) (h : I → J → K) (htags : Function.Injective h) (slot : J → ℕ)
    (hslot : Function.Injective slot) {m n : ℕ} (hm : 0 < m) (hn : 6 < n)
    (hs : ∀ j, 6 < slot j ∧ slot j < n) (i₀ : I) :
    ∃ (c : Parameters K) (a : K) (R : I → K[X]), c.2.2.2 ≠ 0 ∧
      (∀ i, (taggedGraph (e i) (w i) (h i) slot m n).eval (polynomial c) =
        (if i = i₀ then (X-C a)^2 else 1) * R i) ∧
      (∀ i, (R i).Separable ∧ (R i).eval a ≠ 0) ∧
      Pairwise (fun i j => IsCoprime (R i) (R j)) ∧
      (hasseDeriv 2 ((taggedGraph (e i₀) (w i₀) (h i₀) slot m n).eval (polynomial c))).eval a ≠ 0 := by
  classical
  let G (i : I) := taggedGraph (e i) (w i) (h i) slot m n
  let U (i : I) := (G i).eval 0
  let V (i : I) := graphSlope (e i) m
  have hg (i) : G i = C (V i) * X + C (U i) := graph_linear ..
  have hV (i) : V i ≠ 0 := by by_cases he : e i = 0 <;> simp [V, graphSlope, he]
  have hp (i t) (hz : (V i).eval t = 0) : (U i).eval t ≠ 0 := graph_primitive _ _ _ hm t hz
  have hd : Pairwise fun i j => U i * V j - U j * V i ≠ 0 := by
    intro i j hij he
    have neq := not_associated_taggedGraphs (e i) (w i) (e j) (w j) _ _ (htags.ne hij) slot hslot hm hn hs
    have eq := sub_eq_zero.mp he
    by_cases hv : V i = V j
    · rw [hv] at eq
      apply neq
      change Associated (G i) (G j)
      rw [hg i, hg j, hv, mul_right_cancel₀ (hV j) eq]
    · have hc := congrArg (eval 0) eq
      simp only [eval_mul] at hc
      by_cases hi : e i = 0 <;> by_cases hj : e j = 0
      · exact hv (by simp [V, graphSlope, hi, hj])
      · have h0 : (V j).eval 0 = 0 := by simp [V,graphSlope,hj,hm.ne']
        exact hp j 0 h0 (by simpa [V,graphSlope,hi,hj,hm.ne'] using hc.symm)
      · have h0 : (V i).eval 0 = 0 := by simp [V,graphSlope,hi,hm.ne']
        exact hp i 0 h0 (by simpa [V,graphSlope,hi,hj,hm.ne'] using hc)
      · exact hv (by simp [V,graphSlope,hi,hj])
  obtain ⟨c,a,R,hc,he,hr,hpair⟩ := exists_isolated_tangency U V i₀ hV hp hd
  have hfac (i) : (G i).eval (polynomial c) = (if i = i₀ then (X-C a)^2 else 1)*R i := by
    rw [hg, eval_add, eval_mul, eval_C, eval_X, eval_C, add_comm]
    exact he i
  refine ⟨c,a,R,hc,hfac,hr,hpair,?_⟩
  change (hasseDeriv 2 ((G i₀).eval (polynomial c))).eval a ≠ 0
  rw [hfac, ite_eq_left rfl, second_jet]
  exact (hr i₀).2


omit [Infinite K] in
/-- The reduction multiplicities used in the inertia criterion: the marked
root has multiplicity two and every other root has multiplicity at most one. -/
theorem simple_tangent_multiplicities (a : K) {R : K[X]} (hR : R.Separable) (ha : R.eval a ≠ 0) :
    ((X-C a)^2*R).rootMultiplicity a = 2 ∧
      ∀ x ≠ a, ((X-C a)^2*R).rootMultiplicity x ≤ 1 := by
  have h0 : R ≠ 0 := fun h => ha (by simp [h])
  refine ⟨?_, fun x hx => ?_⟩
  · rw [mul_comm, rootMultiplicity_mul_X_sub_C_pow h0, rootMultiplicity_eq_zero ha, zero_add]
  · rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero a)) h0),
      rootMultiplicity_eq_zero (p := (X-C a)^2) (by simp [IsRoot, sub_ne_zero.mpr hx]), zero_add]
    exact rootMultiplicity_le_one_of_separable hR x

omit [Infinite K] in
/-- The constant-translation line through a simple tangent has ramification
index exactly two in the geometric graph. The parameter maps to g/V, where
g is the tangent specialization, and V is a unit at the point of contact.
The lifted coefficient field distinguishes the parameter line from the
coordinate line in the two algebra structures on the local ring. -/
theorem constant_line_ramification {S : Type*} [CommRing S] [IsDedekindDomain S] [IsLocalRing S]
    [Algebra K[X] S] (a : K) [qprime : (Ideal.span {X-C a} : Ideal K[X]).IsPrime]
    [IsLocalization.AtPrime S (Ideal.span {X-C a} : Ideal K[X])]
    (V H : K[X]) (hV : V.eval a ≠ 0) (hH : H.eval a ≠ 0) :
    ∃ f : (ULift.{0} K)[X] →+* S,
      f X * algebraMap K[X] S V = algebraMap K[X] S ((X-C a)^2*H) ∧
      letI := f.toAlgebra
      (IsLocalRing.maximalIdeal S).ramificationIdx (ULift.{0} K)[X] = 2 := by
  let q : Ideal K[X] := Ideal.span {X-C a}
  let d := algebraMap K[X] S V
  let g := (X-C a)^2 * H
  have hd : IsUnit d := (IsLocalization.AtPrime.isUnit_to_map_iff S q V).mpr (by
    change V ∉ Ideal.span {X-C a}
    rw [Ideal.mem_span_singleton, dvd_iff_isRoot]; exact hV)
  have hH' : H ≠ 0 := fun h => hH (by simp [h])
  have hg : g ≠ 0 := mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero a)) hH'
  have horder : g.rootMultiplicity a = 2 := by
    rw [show g = H*(X-C a)^2 by exact mul_comm _ _, rootMultiplicity_mul_X_sub_C_pow hH',
      rootMultiplicity_eq_zero hH, zero_add]
  let t := algebraMap K[X] S g * (↑(hd.unit⁻¹) : S)
  have ht : t*d = algebraMap K[X] S g := by
    dsimp only [t]
    have hunit : (↑hd.unit⁻¹ : S)*d = 1 := by simpa only [hd.unit_spec] using hd.unit.inv_mul
    rw [mul_assoc, hunit, mul_one]
  let coeffs := ((algebraMap K[X] S).comp C).comp (ULift.ringEquiv.toRingHom : ULift.{0} K →+* K)
  let f : (ULift.{0} K)[X] →+* S := eval₂RingHom coeffs t
  refine ⟨f, ?_, ?_⟩
  · change f X*d = algebraMap K[X] S g
    change (X : (ULift.{0} K)[X]).eval₂ coeffs t * d = _
    simpa only [eval₂_X] using ht
  let := f.toAlgebra
  let M := IsLocalRing.maximalIdeal S
  have hgm : algebraMap K[X] S g ∈ M := by
    change g ∈ M.under K[X]
    rw [IsLocalization.AtPrime.under_maximalIdeal S q]
    change g ∈ Ideal.span {X-C a}
    rw [Ideal.mem_span_singleton, dvd_iff_isRoot]
    simp [IsRoot, g]
  have htm : t ∈ M := (Ideal.mul_unit_mem_iff_mem M hd).mp (by rwa [ht])
  let : M.LiesOver (Ideal.span {X} : Ideal (ULift.{0} K)[X]) := by
    constructor
    apply (PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X (R := ULift.{0} K))).eq_of_le
      (Ideal.IsPrime.ne_top (inferInstance : (M.under (ULift.{0} K)[X]).IsPrime))
    rw [Ideal.span_singleton_le_iff_mem]
    change f X ∈ M
    simpa [f] using htm
  exact (CharTwoCounterexample.OrdinaryCover.ramificationIdx_local_fraction a
    (X : (ULift.{0} K)[X]) d g hg hd (by change f X*d = _; simpa [f] using ht)).trans horder


omit [Infinite K] in
private theorem pointPrime (a : K) : (Ideal.span {X-C a} : Ideal K[X]).IsPrime := by
  rw [← ker_evalRingHom]
  exact RingHom.ker_isPrime _

attribute [local instance] pointPrime

/-- The coordinate DVR at a geometric parameter of the mixed graph. -/
abbrev PointLocal (a : K) := Localization.AtPrime (Ideal.span {X-C a} : Ideal K[X])

open Classical in
/-- An actual constant-translation line of the tagged family has a place
of index two, with precisely the multiplicities needed to isolate the
inertia transposition on the designated component. -/
theorem exists_ramified_tagged_section [IsAlgClosed K] {J : Type*} [Fintype J]
    (e w : I → K) (h : I → J → K) (htags : Function.Injective h) (slot : J → ℕ)
    (hslot : Function.Injective slot) {m n : ℕ} (hm : 0 < m) (hn : 6 < n)
    (hs : ∀ j, 6 < slot j ∧ slot j < n) (i₀ : I) :
    ∃ (c : Parameters K) (a : K), c.2.2.2 ≠ 0 ∧
      let F (i : I) := (taggedGraph (e i) (w i) (h i) slot m n).eval (polynomial c)
      (F i₀).rootMultiplicity a = 2 ∧ (∀ x ≠ a, (F i₀).rootMultiplicity x ≤ 1) ∧
      (∀ i ≠ i₀, (F i).Separable) ∧
      ∃ f : (ULift.{0} K)[X] →+* PointLocal a,
        f X * algebraMap K[X] (PointLocal a) (if e i₀ = 0 then 1 else X^m) =
          algebraMap K[X] (PointLocal a) (F i₀) ∧
        letI := f.toAlgebra
        (IsLocalRing.maximalIdeal (PointLocal a)).ramificationIdx (ULift.{0} K)[X] = 2 := by
  obtain ⟨c,a,R,hc,hfac,hr,_,_⟩ := exists_simple_tangent_tagged e w h htags slot hslot hm hn hs i₀
  let G := taggedGraph (e i₀) (w i₀) (h i₀) slot m n
  let V := graphSlope (e i₀) m
  have hz : G.eval (polynomial c) = (X-C a)^2*R i₀ := by
    simpa [G] using hfac i₀
  have hV : V.eval a ≠ 0 := by
    intro hv
    have hprim : (G.eval 0).eval a ≠ 0 := graph_primitive _ _ _ hm a hv
    have hlin : G = C V*X + C (G.eval 0) := graph_linear ..
    have he := congrArg (fun J : K[X][X] => (J.eval (polynomial c)).eval a) hlin
    have hz' : (G.eval (polynomial c)).eval a = 0 := by rw [hz]; simp
    change (G.eval (polynomial c)).eval a = _ at he
    rw [hz'] at he
    exact hprim (by simpa [hv] using he.symm)
  obtain ⟨f,hf,hram⟩ := constant_line_ramification (S := PointLocal a) a V (R i₀) hV (hr i₀).2
  obtain ⟨hdouble,hsingle⟩ := simple_tangent_multiplicities a (hr i₀).1 (hr i₀).2
  refine ⟨c,a,hc,?_,?_,?_,f,?_,hram⟩
  · change (G.eval (polynomial c)).rootMultiplicity a = 2
    rwa [hz]
  · change ∀ x ≠ a, (G.eval (polynomial c)).rootMultiplicity x ≤ 1
    rwa [hz]
  · intro i hi
    simpa only [hfac i, ite_eq_right hi, one_mul] using (hr i).1
  · change f X * algebraMap _ _ V = algebraMap _ _ (G.eval (polynomial c))
    rw [hz]
    exact hf


end
end HereditaryAtomicity.PrimeCounterexample.MixedSimpleTangency

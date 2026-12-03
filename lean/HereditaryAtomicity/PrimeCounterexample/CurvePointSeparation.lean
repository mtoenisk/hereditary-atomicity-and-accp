import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreChoice
import HereditaryAtomicity.PrimeCounterexample.ChainBlocks
import HereditaryAtomicity.PrimeCounterexample.FibreTwists

/-!
# Separation by weighted ratio blocks on the curve tower

For two points agreeing on a nonzero block, the quotient of the values of
its last ratio has a bounded power in the field of the earlier coordinates.
The protected fibre polynomials forbid such a quotient once the two points
are distinct on the pre-ordinary stage. This also distinguishes two different
embeddings with the same closed kernel.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Filter Polynomial
open scoped Classical
open CharTwoCounterexample (ratioBlock)

variable {D Ω : Type*} [CommRing D] [Field Ω]

/-- Two coordinate ratios cannot both vanish at the same geometric point.
A zero of a later ratio forces the earlier endpoint to vanish. -/
theorem subsingleton_ratio_zeros (e t : ℕ → D) (f : D →+* Ω)
    (hstep : ∀ i, e i = e (i+1) * t i)
    (hseparate : ∀ i, f (t i) = 0 → f (e (i+1)) ≠ 0) :
    Set.Subsingleton {i | f (t i) = 0} := by
  have hdvd {i j : ℕ} (h : i ≤ j) : e j ∣ e i := by
    induction j, h using Nat.le_induction with
    | base => exact dvd_rfl
    | succ l _ ih => exact Dvd.dvd.trans ⟨t l, hstep l⟩ ih
  have noLater {i j : ℕ} (hij : i < j) (hi : f (t i) = 0) (hj : f (t j) = 0) : False := by
    obtain ⟨v, hv⟩ := hdvd (i := i+1) (j := j) hij
    apply hseparate i hi
    rw [hv, hstep j, map_mul, map_mul, hj, mul_zero, zero_mul]
  intro i hi j hj
  exact le_antisymm (le_of_not_gt fun h => noLater h hj hi) (le_of_not_gt fun h => noLater h hi hj)

/-- For any two different whole-tower points there is one stage after which
all restrictions to pre-ordinary rings are different. -/
theorem eventually_ne_restrictions (A : ℕ → Subring D) (hmono : Monotone A)
    (hcover : ∀ x : D, ∃ i, x ∈ A i) {f g : D →+* Ω} (hne : f ≠ g) :
    ∀ᶠ i in atTop, f.comp (A i).subtype ≠ g.comp (A i).subtype := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ g x := by
    by_contra! h
    exact hne (RingHom.ext h)
  obtain ⟨s, hs⟩ := hcover x
  exact eventually_atTop.mpr ⟨s, fun i hi heq =>
    hx (DFunLike.congr_fun heq (⟨x, hmono hi hs⟩ : A i))⟩

/-- Distinct points of a finite stage admit distinct whole-tower extensions,
including when their kernels agree. -/
theorem exists_distinct_extensions_of_integral [IsAlgClosed Ω] (A : Subring D)
    (hint : A.subtype.IsIntegral) (u v : A →+* Ω) (huv : u ≠ v) :
    ∃ f g : D →+* Ω, f.comp A.subtype = u ∧ g.comp A.subtype = v ∧ f ≠ g := by
  obtain ⟨f, hf⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral
    A.subtype Subtype.val_injective hint u
  obtain ⟨g, hg⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral
    A.subtype Subtype.val_injective hint v
  exact ⟨f, g, hf, hg, fun h => huv (hf.symm.trans ((congrArg (·.comp A.subtype) h).trans hg))⟩

/-- Agreement of nonzero products makes the last ratio a forbidden twist if
the other factors have values in the finite coordinate field. -/
theorem last_ratio_mem_twists (K : Subfield Ω) [Fintype K] {i d : ℕ}
    (hd : 0 < d) (hdi : d ≤ i) {a b u v : Ω} (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (huK : u ∈ K) (hvK : v ∈ K)
    (heq : u * a ^ d = v * b ^ d) :
    b / a ∈ Units.val '' (boundedPowerTwists K Ω i : Set Ωˣ) := by
  let z := Units.mk0 (b / a) (div_ne_zero hb ha)
  let c : K := ⟨u / v, K.div_mem huK hvK⟩
  have hc : c ≠ 0 := fun h => div_ne_zero hu hv (congrArg Subtype.val h)
  refine ⟨z, mem_boundedPowerTwists.mpr ⟨d, hd, hdi, Units.mk0 c hc, ?_⟩, rfl⟩
  change (b / a) ^ d = u / v
  rw [div_pow, div_eq_div_iff (pow_ne_zero _ ha) hv]
  simpa only [mul_comm] using heq.symm

/-- A finite family of closed points of an affine algebra over the prime
field has one finite coordinate field containing the images for all residue
embeddings at each point. -/
theorem exists_finite_coordinate_field (p : ℕ) [Fact p.Prime] {A ι : Type*} [CommRing A]
    [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A] [Fintype ι]
    (I : ι → Ideal A) (hmax : ∀ j, (I j).IsMaximal) :
    ∃ K : Subfield (AlgebraicClosure (ZMod p)), Finite K ∧
      ∀ j (f : A →+* AlgebraicClosure (ZMod p)), RingHom.ker f = I j → ∀ a, f a ∈ K := by
  classical
  let Ω := AlgebraicClosure (ZMod p)
  let (j : ι) : (I j).IsMaximal := hmax j
  let (j : ι) : Field (A ⧸ I j) := Ideal.Quotient.field (I j)
  let (j : ι) : Module.Finite (ZMod p) (A ⧸ I j) :=
    finite_of_finite_type_of_isJacobsonRing (ZMod p) _
  let (j : ι) : Finite (A ⧸ I j) := Module.finite_of_finite (ZMod p)
  let (j : ι) : Fintype (A ⧸ I j) := Fintype.ofFinite _
  let q (j : ι) := Fintype.card (A ⧸ I j)
  let poly (j : ι) : Polynomial Ω := X ^ q j - X
  let s : Finset Ω := Finset.univ.biUnion fun j => (poly j).roots.toFinset
  let K := IntermediateField.adjoin (ZMod p) (s : Set Ω)
  let : FiniteDimensional (ZMod p) K := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  have hK : Finite K := Module.finite_of_finite (ZMod p)
  refine ⟨K.toSubfield, hK, ?_⟩
  intro j f h a
  apply IntermediateField.subset_adjoin
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_univ _, Multiset.mem_toFinset.mpr ?_⟩
  have hp : poly j ≠ 0 := by
    intro he
    have he' : (X : Polynomial Ω) ^ q j = X := sub_eq_zero.mp he
    have hc : q j = 1 := by simpa using congrArg natDegree he'
    exact Fintype.one_lt_card.ne' hc
  apply (mem_roots hp).mpr
  change (X ^ q j - X : Polynomial Ω).eval (f a) = 0
  simp only [eval_sub, eval_pow, eval_X, sub_eq_zero]
  exact (map_pow (pointResidueHom f h) _ _).symm.trans
    (congrArg (pointResidueHom f h) (FiniteField.pow_card (Ideal.Quotient.mk (I j) a)))

/-- The bounded seed-degree policy of a round supplies eventual protection
for each whole-tower point, independently of the degrees of its later residue
field extensions. -/
theorem eventually_protected_of_seed_degree (p : ℕ) [Fact p.Prime]
    (A : ℕ → Subring D) [∀ i, Algebra (ZMod p) (A i)]
    (z : D) (hz : ∀ i, z ∈ A i) {ι : ℕ → Type*} (I : (i : ℕ) → ι i → Ideal (A i))
    (hprotect : ∀ i (J : Ideal (A i)), J.IsMaximal →
      (minpoly (ZMod p) (Ideal.Quotient.mk J (⟨z, hz i⟩ : A i))).natDegree ≤ i →
      ∃ j, J = I i j) (f : D →+* AlgebraicClosure (ZMod p)) :
    ∀ᶠ i in atTop, ∃ j, RingHom.ker (f.comp (A i).subtype) = I i j := by
  filter_upwards [eventually_ge_atTop ((minpoly (ZMod p) (f z)).natDegree)] with i hi
  let u := f.comp (A i).subtype
  let J := RingHom.ker u
  have hm : J.IsMaximal := by
    let := u.toAlgebra
    let : IsScalarTower (ZMod p) (A i) (AlgebraicClosure (ZMod p)) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    let := Algebra.IsIntegral.tower_top (S := A i) (T := AlgebraicClosure (ZMod p)) (ZMod p)
    exact Algebra.ker_algebraMap_isMaximal_of_isIntegral (A i) (AlgebraicClosure (ZMod p))
  apply hprotect i J hm
  let v : ((A i) ⧸ J) →ₐ[ZMod p] AlgebraicClosure (ZMod p) :=
    ⟨pointResidueHom u rfl, fun r => DFunLike.congr_fun
      (Subsingleton.elim ((pointResidueHom u rfl).comp (algebraMap (ZMod p) _))
        (algebraMap (ZMod p) _)) r⟩
  rw [← minpoly.algHom_eq v (pointResidueHom_injective u rfl)]
  exact hi

/-- A ratio zero has a nonzero new endpoint when the constant correction
term is nonzero. In the fixed-field construction this term is one. -/
theorem ordinary_endpoint_ne_zero_at_ratio_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (F : Polynomial Ω) (hF : F.coeff 0 ≠ 0) {x y : Ω}
    (hrel : x ^ m + y ^ n + F.eval y = 0) (hy : y = 0) : x ≠ 0 := by
  intro hx
  apply hF
  simpa only [hx, hy, zero_pow hm.ne', zero_pow hn.ne', zero_add, coeff_zero_eq_eval_zero] using hrel

/-- At any point where the new ratio is nonzero, the two ordinary equations
make it a root of the corresponding interpolated polynomial on the old
closed fibre. This works on both branches of the old endpoint. -/
theorem ordinary_nonzero_ratio_isRoot {A : Type*} [CommRing A]
    (e : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (φ : A →+* Ω) (x y : Ω)
    (hxy : x * y = φ e) (hrel : x ^ m + y ^ n + (F.map φ).eval y = 0)
    (hy : y ≠ 0) (I : Ideal A) (hk : RingHom.ker φ = I) :
    ((ordinarySpecialization (Ideal.Quotient.mk I e) (F.map (Ideal.Quotient.mk I)) m n).map
      (pointResidueHom φ hk)).IsRoot y := by
  classical
  by_cases he : Ideal.Quotient.mk I e = 0
  · have hyx : x = 0 := (mul_eq_zero.mp (hxy.trans (by
      change pointResidueHom φ hk (Ideal.Quotient.mk I e) = 0
      rw [he, map_zero]))).resolve_right hy
    simp only [ordinarySpecialization, ite_eq_left he, Polynomial.map_add, Polynomial.map_pow, map_X,
      map_pointResidueHom_map_quotient, IsRoot.def, eval_add, eval_pow, eval_X]
    simpa only [hyx, zero_pow hm.ne', zero_add] using hrel
  · simp only [ordinarySpecialization, ite_eq_right he, OrdinaryPresentation.ratioEliminant,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, map_X, _root_.map_pow,
      Polynomial.map_C, map_zero, pointResidueHom_mk, map_pointResidueHom_map_quotient,
      IsRoot.def, eval_add, eval_pow, eval_mul, eval_C, eval_X, sub_zero]
    rw [← hxy, mul_pow, pow_add]
    linear_combination y ^ m * hrel

/-- Agreement on a disjoint family forces agreement of geometric points if at
every sufficiently late comparison the earlier coordinates lie in a finite
field and the two last-coordinate values avoid its bounded-power twists. -/
theorem disjoint_blocks_separate_of_late_comparison (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) D]
    (t : ℕ → D) (K : ℕ → Subfield Ω) [∀ i, Fintype (K i)]
    (hcompare : ∀ f g : D →+* Ω, f ≠ g → ∀ᶠ i in atTop,
      (∀ j < i, f (t j) ∈ K i ∧ g (t j) ∈ K i) ∧
      (f (t i) ≠ 0 → g (t i) ≠ 0 →
        g (t i) / f (t i) ∉ Units.val '' (boundedPowerTwists (K i) Ω i : Set Ωˣ)))
    (hzeros : ∀ f : D →+* Ω, {i | f (t i) = 0}.Finite)
    {R : ℕ} (B : ℕ → BoundedRatioBlock (ZMod p) R)
    (hdisj : Pairwise fun j l => Disjoint (B j).support (B l).support)
    (f g : D →+* Ω) (hagree : ∀ n, f ((B n).value t) = g ((B n).value t)) : f = g := by
  classical
  by_contra hne
  have hlate := (hcompare f g hne).and (eventually_ge_atTop R)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlate
  let low (j : ℕ) := (B j).support.min' (B j).nonempty
  have low_mem (j : ℕ) : low j ∈ (B j).support := Finset.min'_mem ..
  have low_inj : Function.Injective low := by
    intro j l h
    by_contra hne'
    exact (Finset.disjoint_left.mp (hdisj hne')) (low_mem j) (by simpa only [h] using low_mem l)
  have hz : ∀ᶠ i in atTop, f (t i) ≠ 0 := by
    rw [← Nat.cofinite_eq_atTop]
    exact (hzeros f).compl_mem_cofinite
  obtain ⟨M, hM⟩ := eventually_atTop.mp hz
  obtain ⟨n, hn⟩ := (low_inj.nat_tendsto_atTop.eventually (eventually_ge_atTop (max N M))).exists
  let b := B n
  let i := b.support.max' b.nonempty
  have hi : i ∈ b.support := Finset.max'_mem ..
  have hlo {l} (hl : l ∈ b.support) : max N M ≤ l := hn.trans (Finset.min'_le _ _ hl)
  have hnz l (hl : l ∈ b.support) : f (t l) ≠ 0 := hM l ((le_max_right N M).trans (hlo hl))
  obtain ⟨⟨hprior, hexcl⟩, hRi⟩ := hN i ((le_max_left N M).trans (hlo hi))
  let d := b.exponent i
  let ρ := ∏ j ∈ b.support.erase i, t j ^ b.exponent j
  have hρ (u : D →+* Ω) (hu : ∀ j < i, u (t j) ∈ K i) : u ρ ∈ K i := by
    dsimp only [ρ]
    rw [map_prod]
    apply Subfield.prod_mem
    intro j hj
    rw [map_pow]
    have hj' := Finset.mem_erase.mp hj
    exact (K i).pow_mem (hu j (lt_of_le_of_ne (Finset.le_max' _ _ hj'.2) hj'.1)) _
  have hrepr : b.value t = algebraMap (ZMod p) D b.scalar * (ρ * t i ^ d) := by
    rw [BoundedRatioBlock.value, ratioBlock, ← Finset.prod_erase_mul _ _ hi]
  have hc : f (algebraMap (ZMod p) D b.scalar) = g (algebraMap (ZMod p) D b.scalar) :=
    DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap (ZMod p) D))
      (g.comp (algebraMap (ZMod p) D))) b.scalar
  have hc0 : f (algebraMap (ZMod p) D b.scalar) ≠ 0 :=
    (map_ne_zero (f.comp (algebraMap (ZMod p) D))).mpr b.scalar_ne
  have hcomp := hagree n
  change f (b.value t) = g (b.value t) at hcomp
  simp only [hrepr, map_mul, map_pow] at hcomp
  rw [← hc] at hcomp
  have ha := mul_left_cancel₀ hc0 hcomp
  have hfr : f ρ ≠ 0 := by
    dsimp only [ρ]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj => by
      rw [map_pow]
      exact pow_ne_zero _ (hnz _ (Finset.mem_erase.mp hj).2)
  have hgr : g ρ ≠ 0 ∧ g (t i) ^ d ≠ 0 :=
    mul_ne_zero_iff.mp (ha ▸ mul_ne_zero hfr (pow_ne_zero _ (hnz _ hi)))
  have hd := b.bounded i hi
  have hgti : g (t i) ≠ 0 := fun h => hgr.2 (by rw [h, zero_pow hd.1.ne'])
  exact hexcl (hnz _ hi) hgti
    (last_ratio_mem_twists (K i) hd.1 (hd.2.trans hRi) (hnz _ hi) hgti hfr hgr.1
      (hρ f fun j h => (hprior j h).1) (hρ g fun j h => (hprior j h).2) ha)

/-- The roots and their exclusion are stated on the actual residue polynomials
at the protected closed ideals of each pre-ordinary stage. The field of earlier
coordinates and the lists of ideals may change each round. -/
theorem disjoint_blocks_separate_curve_points (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) D]
    (A : ℕ → Subring D) (hmono : Monotone A) (hcover : ∀ x : D, ∃ i, x ∈ A i)
    (t : ℕ → D) (hprior : ∀ j i, j < i → t j ∈ A i)
    (K : ℕ → Subfield Ω) [∀ i, Fintype (K i)]
    {ι : ℕ → Type*} (I : (i : ℕ) → ι i → Ideal (A i))
    (P : (i : ℕ) → (j : ι i) → ((A i) ⧸ I i j)[X])
    (hclosed : ∀ f : D →+* Ω, ∀ᶠ i in atTop, ∃ j, RingHom.ker (f.comp (A i).subtype) = I i j)
    (hfield : ∀ i j (f : A i →+* Ω), RingHom.ker f = I i j → ∀ u, f u ∈ K i)
    (hroot : ∀ i j (f : D →+* Ω) (h : RingHom.ker (f.comp (A i).subtype) = I i j),
      f (t i) ≠ 0 → ((P i j).map (pointResidueHom (f.comp (A i).subtype) h)).IsRoot (f (t i)))
    (hFR : ∀ i j l (u v : A i →+* Ω) (hj : RingHom.ker u = I i j)
      (hl : RingHom.ker v = I i l), u ≠ v → ∀ a b : Ω,
      ((P i j).map (pointResidueHom u hj)).IsRoot a →
      ((P i l).map (pointResidueHom v hl)).IsRoot b →
      b / a ∉ Units.val '' (boundedPowerTwists (K i) Ω i : Set Ωˣ))
    (hzeros : ∀ f : D →+* Ω, {i | f (t i) = 0}.Finite)
    {R : ℕ} (B : ℕ → BoundedRatioBlock (ZMod p) R)
    (hdisj : Pairwise fun j l => Disjoint (B j).support (B l).support)
    (f g : D →+* Ω) (hagree : ∀ n, f ((B n).value t) = g ((B n).value t)) : f = g := by
  apply disjoint_blocks_separate_of_late_comparison p t K _ hzeros B hdisj f g hagree
  intro u v huv
  filter_upwards [eventually_ne_restrictions A hmono hcover huv, hclosed u, hclosed v] with
    i hne ⟨j, hj⟩ ⟨l, hl⟩
  refine ⟨fun j' hj' => ⟨hfield i j _ hj ⟨_, hprior j' i hj'⟩,
    hfield i l _ hl ⟨_, hprior j' i hj'⟩⟩, ?_⟩
  intro hu hv
  exact hFR i j l _ _ hj hl hne _ _ (hroot i j u hj hu) (hroot i l v hl hv)

section Curve

variable (p : ℕ) [Fact p.Prime]
local notation "Ωₚ" => AlgebraicClosure (ZMod p)

/-- Section 9 for the fixed prime field. The schedule contains all bounded
seed-degree kernels, chooses a field containing their images, and protects
its interpolated fibre polynomials against the power twists. The ordinary
equations give all other geometric conditions for the weighted block test
used in `elementwise_return_of_ordered_blocks`. -/
theorem ordered_blocks_separate_of_ordinary_rounds [Algebra (ZMod p) D]
    (A : ℕ → Subring D) [∀ i, Algebra (ZMod p) (A i)]
    (hmono : Monotone A) (hcover : ∀ x : D, ∃ i, x ∈ A i)
    (z : D) (hz : ∀ i, z ∈ A i) (e t : ℕ → D) (he : ∀ i, e i ∈ A i)
    (hprior : ∀ j i, j < i → t j ∈ A i)
    (m n : ℕ → ℕ) (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    (F : (i : ℕ) → (A i)[X]) (hF : ∀ i, (F i).coeff 0 = 1)
    (hstep : ∀ i, e i = e (i+1) * t i)
    (hrel : ∀ i, e (i+1) ^ m i + t i ^ n i + (F i).eval₂ (A i).subtype (t i) = 0)
    {ι : ℕ → Type*} (I : (i : ℕ) → ι i → Ideal (A i))
    (hprotect : ∀ i (J : Ideal (A i)), J.IsMaximal →
      (minpoly (ZMod p) (Ideal.Quotient.mk J (⟨z, hz i⟩ : A i))).natDegree ≤ i →
      ∃ j, J = I i j)
    (K : ℕ → Subfield Ωₚ) [∀ i, Fintype (K i)]
    (hfield : ∀ i j (f : A i →+* Ωₚ), RingHom.ker f = I i j → ∀ a, f a ∈ K i)
    (P : (i : ℕ) → (j : ι i) → ((A i) ⧸ I i j)[X])
    (hP : ∀ i j, P i j = ordinarySpecialization (Ideal.Quotient.mk (I i j) ⟨e i, he i⟩)
      ((F i).map (Ideal.Quotient.mk (I i j))) (m i) (n i))
    (hFR : ∀ i j l (u v : A i →+* Ωₚ) (hj : RingHom.ker u = I i j)
      (hl : RingHom.ker v = I i l), u ≠ v → ∀ a b : Ωₚ,
      ((P i j).map (pointResidueHom u hj)).IsRoot a →
      ((P i l).map (pointResidueHom v hl)).IsRoot b →
      b / a ∉ Units.val '' (boundedPowerTwists (K i) Ωₚ i : Set Ωₚˣ))
    {R : ℕ} (B : ℕ → BoundedRatioBlock (ZMod p) R) (ho : BoundedRatioBlock.Ordered B)
    (f g : D →+* Ωₚ) (hagree : ∀ l, f ((B l).value t) = g ((B l).value t)) : f = g := by
  have hmap (i : ℕ) (u : D →+* Ωₚ) :
      u (e (i+1)) ^ m i + u (t i) ^ n i + ((F i).map (u.comp (A i).subtype)).eval (u (t i)) = 0 := by
    simpa only [map_add, map_pow, map_zero, hom_eval₂, eval_map] using congrArg u (hrel i)
  refine disjoint_blocks_separate_curve_points p A hmono hcover t hprior K I P
    (eventually_protected_of_seed_degree p A z hz I hprotect) hfield ?_ hFR ?_ B
    (fun _ _ hij => ho.disjoint hij) f g hagree
  · intro i j u hj hy
    rw [hP]
    apply ordinary_nonzero_ratio_isRoot _ _ (hm i) (u.comp (A i).subtype) (u (e (i+1))) _
      _ (hmap i u) hy _ hj
    exact (u.map_mul _ _).symm.trans (congrArg u (hstep i).symm)
  · intro u
    apply (subsingleton_ratio_zeros e t u hstep ?_).finite
    intro i hy
    apply ordinary_endpoint_ne_zero_at_ratio_zero (hm i) (hn i) _ _ (hmap i u) hy
    rw [coeff_map, hF, map_one]
    exact one_ne_zero

end Curve

end HereditaryAtomicity.PrimeCounterexample

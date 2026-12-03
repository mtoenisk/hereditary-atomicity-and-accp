import HereditaryAtomicity.PrimeCounterexample.IdealEndpointUnion
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreRamification

/-! # Reduced fibres in an invertible-ideal chart

The coefficient of the negative coordinate is a unit on the chart.
Over an algebraic closure an mth root of that coefficient rescales the
negative coordinate and converts both relations to the ordinary presentation.
The quotient by any additional specialized relations stays reduced because
the ordinary presentation is then a reduced Artinian algebra.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibre

open Polynomial OrdinaryPresentation
open scoped Polynomial TensorProduct

variable {k : Type*} [Field k]

/-- Eliminating the negative coordinate in the weighted chart inserts the
unit coefficient into the constant term of the ratio polynomial. -/
noncomputable def weightedEliminant (v e w : k) (F : k[X]) (m n : ℕ) : k[X] :=
  X ^ (m+n) + X ^ m * (F - C w) + C (v * e^m)

/-- When the old generator is zero, the sheet with vanishing new ratio has
a monic polynomial with the chart coefficient in the denominator. -/
noncomputable def zeroRatioSheet (v w : k) (F : k[X]) (m : ℕ) : k[X] :=
  X^m - C ((w-F.coeff 0)/v)

/-- The two branches at a zero of the ideal generator have n and m distinct
geometric points over that residue field, including in imperfect characteristic. -/
theorem zero_sheet_root_counts (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K]
    (v w : k) (F : k[X]) {m n : ℕ} (hv : v ≠ 0) (hF : F.natDegree < n)
    (hc : w-F.coeff 0 ≠ 0) (hm : (m:k) ≠ 0) (hsep : (endpointZeroPolynomial w F n).Separable) :
    Fintype.card ((endpointZeroPolynomial w F n).rootSet K) = n ∧
      Fintype.card ((zeroRatioSheet v w F m).rootSet K) = m := by
  have hp : 0 < m := Nat.pos_of_ne_zero (fun h => hm (h ▸ Nat.cast_zero))
  let c := (w-F.coeff 0)/v
  have he : zeroRatioSheet v w F m = ratioZeroPolynomial c 0 m := by
    simp [zeroRatioSheet, ratioZeroPolynomial, c]
  have hs := ratioZeroPolynomial_separable c 0 hm (by simpa [c] using div_ne_zero hc hv)
  rw [he]
  exact ⟨(card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)).trans
    (endpointZeroPolynomial_isMonicOfDegree w F hF).natDegree_eq,
    (card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)).trans
      (ratioZeroPolynomial_isMonicOfDegree c 0 hp).natDegree_eq⟩

/-- Geometric solutions of both chart equations lie on exactly the two
coordinate axes when the old generator vanishes. -/
theorem solutions_at_zero (v w : k) (F : k[X]) {m n : ℕ} (x y : k)
    (hv : v ≠ 0) (hm : 0 < m) (hn : 0 < n) :
    (x*y = 0 ∧ v*x^m + y^n + F.eval y = w) ↔
      (x=0 ∧ (endpointZeroPolynomial w F n).IsRoot y) ∨
        (y=0 ∧ (zeroRatioSheet v w F m).IsRoot x) := by
  have hX : (zeroRatioSheet v w F m).IsRoot x ↔ v*x^m + F.coeff 0 = w := by
    simp only [zeroRatioSheet, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero,
      eq_div_iff hv]
    constructor <;> intro h <;> linear_combination (norm := ring) h
  have hY : (endpointZeroPolynomial w F n).IsRoot y ↔ y^n + F.eval y = w := by
    simp only [endpointZeroPolynomial, IsRoot, eval_add, eval_pow, eval_X, eval_sub, eval_C]
    constructor <;> intro h <;> linear_combination (norm := ring) h
  rw [hX, hY]
  constructor
  · rintro ⟨h, he⟩
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl ⟨h, by simpa [h, zero_pow hm.ne'] using he⟩
    · exact Or.inr ⟨h, by simpa [h, zero_pow hn.ne', ← coeff_zero_eq_eval_zero] using he⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · simp [zero_pow hm.ne', h]
    · simp [zero_pow hn.ne', ← coeff_zero_eq_eval_zero, h]

private theorem reduced_quotient_of_artinian {A B : Type*} [CommRing A] [CommRing B]
    [IsArtinianRing A] [IsReduced A] (f : A →+* B) (hf : Function.Surjective f) : IsReduced B := by
  apply IdealEndpointUnion.isReduced_of_artinian_residue_fibres f
  intro P
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective f hf P.isMaximal with h | h
  · rw [h]
    exact le_top
  · exact h.isPrime.isRadical

private theorem reduced_with_unit_root {B : Type*} [CommRing B] [Algebra k B]
    (v e w a : k) (F : k[X]) {m n : ℕ} (x y : B) (ha : a ≠ 0) (hav : a^m = v)
    (hm : 0 < m) (hF : F.natDegree < n)
    (hgen : Algebra.adjoin k ({x,y} : Set B) = ⊤)
    (hxy : x*y = algebraMap k B e)
    (hrel : algebraMap k B v*x^m + y^n + F.aeval y = algebraMap k B w)
    (hzero : e=0 → w-F.coeff 0 ≠ 0 ∧ (m:k) ≠ 0 ∧ (endpointZeroPolynomial w F n).Separable)
    (hnz : e≠0 → (weightedEliminant v e w F m n).Separable) : IsReduced B := by
  let O := Ring (a*e) w F m n
  have hpair : (algebraMap k B a * x) * y = algebraMap k B (a*e) := by
    rw [mul_assoc, hxy, map_mul]
  have heq : (algebraMap k B a * x)^m + y^n + F.aeval y = algebraMap k B w := by
    rwa [mul_pow, ← map_pow, hav]
  let f : O →ₐ[k] B := lift (a*e) w F m n _ y hpair heq
  have hx : f (endpoint (a*e) w F m n) = algebraMap k B a * x := lift_endpoint ..
  have hy : f (ratio (a*e) w F m n) = y := lift_ratio ..
  have hsurj : Function.Surjective f := by
    have hle : Algebra.adjoin k ({x,y} : Set B) ≤ f.range := by
      apply Algebra.adjoin_le
      rintro z (rfl | hz)
      · refine ⟨algebraMap k O a⁻¹ * endpoint (a*e) w F m n, ?_⟩
        change f (algebraMap k O a⁻¹ * endpoint (a*e) w F m n) = _
        rw [map_mul, f.commutes, hx, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
      · exact ⟨ratio (a*e) w F m n, hy.trans (Set.mem_singleton_iff.mp hz).symm⟩
    rw [hgen] at hle
    exact fun z => hle (Algebra.mem_top : z ∈ (⊤ : Subalgebra k B))
  let := finite (a*e) w F hm hF
  let := IsArtinianRing.of_finite k O
  have hred : IsReduced O := by
    by_cases he : e = 0
    · obtain ⟨hc, hp, hs⟩ := hzero he
      change IsReduced (Ring (a*e) w F m n)
      rw [he, mul_zero]
      exact endpointFibre_isReduced w F hF hc hp hs
    · let u := nonzeroEndpointFibreEquiv (a*e) w F (mul_ne_zero ha he) hm hF
      have hs : (ratioEliminant (a*e) w F m n).Separable := by
        simpa only [ratioEliminant, weightedEliminant, mul_pow, hav] using hnz he
      let : IsReduced (AdjoinRoot (ratioEliminant (a*e) w F m n)) := (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_iff_span_singleton.mp hs.squarefree.isRadical)
      exact isReduced_of_injective u u.injective
  exact reduced_quotient_of_artinian f.toRingHom hsurj

/-- The two ordinary separability tests prove reducedness on the actual
weighted chart. The residue field need not contain an mth root of the
unit coefficient, and can be imperfect. -/
theorem reduced_weighted_coordinates {B : Type*} [CommRing B] [Algebra k B]
    (v e w : k) (F : k[X]) {m n : ℕ} (x y : B) (hv : v ≠ 0) (hm : 0 < m)
    (hF : F.natDegree < n) (hgen : Algebra.adjoin k ({x,y} : Set B) = ⊤)
    (hxy : x*y = algebraMap k B e)
    (hrel : algebraMap k B v*x^m + y^n + F.aeval y = algebraMap k B w)
    (hzero : e=0 → w-F.coeff 0 ≠ 0 ∧ (m:k) ≠ 0 ∧ (endpointZeroPolynomial w F n).Separable)
    (hnz : e≠0 → (weightedEliminant v e w F m n).Separable) : IsReduced B := by
  classical
  let L := AlgebraicClosure k
  let T := L ⊗[k] B
  let i := algebraMap k L
  let f : B →ₐ[k] T := Algebra.TensorProduct.includeRight
  have hinj : Function.Injective i := i.injective
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (i v) hm
  have ha0 : a ≠ 0 := by
    intro h
    apply (map_ne_zero_iff i hinj).mpr hv
    rw [← ha, h, zero_pow hm.ne']
  have hbase (c : k) : f (algebraMap k B c) = algebraMap L T (i c) :=
    (f.commutes c).trans (IsScalarTower.algebraMap_apply k L T c)
  have hpoly : f (F.aeval y) = (F.map i).aeval (f y) :=
    Polynomial.map_aeval_eq_aeval_map (RingHom.ext fun c => (hbase c).symm) F y
  have hgenT : Algebra.adjoin L ({f x,f y} : Set T) = ⊤ := by
    change Algebra.adjoin L ({(1:L) ⊗ₜ[k] x, (1:L) ⊗ₜ[k] y} : Set (L ⊗[k] B)) = ⊤
    have h := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := L) ({x,y} : Set B) hgen
    simpa only [Set.image_insert_eq, Set.image_singleton] using h
  have hxyT : f x * f y = algebraMap L T (i e) := by
    simpa only [map_mul, hbase] using congrArg f hxy
  have hrelT : algebraMap L T (i v)*(f x)^m + (f y)^n + (F.map i).aeval (f y) =
      algebraMap L T (i w) := by simpa only [map_add, map_mul, map_pow, hbase, hpoly] using congrArg f hrel
  have hred : IsReduced T := by
    apply reduced_with_unit_root (i v) (i e) (i w) a (F.map i) (f x) (f y) ha0 ha hm
      (natDegree_map_le.trans_lt hF) hgenT hxyT hrelT
    · intro he
      obtain ⟨hc, hp, hs⟩ := hzero ((map_eq_zero_iff i hinj).mp he)
      refine ⟨?_, ?_, ?_⟩
      · simpa only [coeff_map, ← map_sub] using (map_ne_zero_iff i hinj).mpr hc
      · simpa only [map_natCast] using (map_ne_zero_iff i hinj).mpr hp
      · simpa only [endpointZeroPolynomial, Polynomial.map_add, Polynomial.map_pow,
          map_X, Polynomial.map_sub, map_C] using (hs.map (f := i))
    · intro he
      have hs := hnz (fun h => he (h ▸ map_zero i))
      simpa only [weightedEliminant, Polynomial.map_add, Polynomial.map_pow, map_X,
        Polynomial.map_mul, Polynomial.map_sub, map_C, map_mul, map_pow] using (hs.map (f := i))
  exact isReduced_of_injective f (Algebra.TensorProduct.includeRight_injective hinj)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibre

import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import HereditaryAtomicity.PrimeCounterexample.MixedOrdinary
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibres
import HereditaryAtomicity.CharTwoCounterexample.ResidueCycles
import HereditaryAtomicity.CharTwoCounterexample.Specialization
import HereditaryAtomicity.CharTwoCounterexample.FutureConstants

/-!
# Cubic specialization over growing finite fields

At an endpoint zero we retain only the nonzero-ratio sheet. At every other
point its equation is the full mixed eliminant. In both cases the four free
coefficients enter through substitution of one cubic into a primitive
polynomial linear in the second variable.

Entin (arXiv:1805.05454v3, Proposition 6.1(i)) applies to the **products over
Frobenius orbits** of these geometric graphs. For fixed orbit data of total
degree D the number of cubics making all orbit products irreducible is
Q⁴ times the product of the inverse geometric degrees, with relative error
O_D(Q⁻¹ᐟ²). This estimate is a separate counting input. Below we prove
the graph calculation, the passage from an orbit product to a label field,
the parameter exclusions, and the reservation of degrees through future
constant extensions.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedSpecialization

open Polynomial Module IntermediateField
open scoped Polynomial IntermediateField
open OrdinaryPresentation
open HereditaryAtomicity.CharTwoCounterexample

section Graph

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

/-- In the outer variable this polynomial is the graph of the prescribed
rational function on the nonzero-ratio locus. -/
def graph (e w : k) (T : k[X]) (m n : ℕ) : k[X][X] := by
  classical
  exact if e = 0 then X + C (endpointZeroPolynomial w T n)
    else C ((X : k[X]) ^ m) * X + C (ratioEliminant e w T m n)

/-- The specialization at the four coefficients of the **same** cubic,
using the mixed presentation's tagged tail. -/
def taggedFibre (e w : k) (h : ι → k) (slot : ι → ℕ) (c₀ c₁ c₂ c₃ : k)
    (m n : ℕ) : k[X] := by
  classical
  let F := MixedOrdinary.taggedTail h slot c₀ c₁ c₂ c₃
  exact if e = 0 then endpointZeroPolynomial w F n else ratioEliminant e w F m n

theorem eval_graph_cubic (e w : k) (h : ι → k) (slot : ι → ℕ) (c₀ c₁ c₂ c₃ : k)
    (m n : ℕ) :
    (graph e w (X^5 + X^6 + ∑ j, C (h j) * X ^ slot j) m n).eval
      (MixedOrdinary.cubic c₀ c₁ c₂ c₃) = taggedFibre e w h slot c₀ c₁ c₂ c₃ m n := by
  classical
  by_cases he : e = 0 <;>
    simp [graph, taggedFibre, he, endpointZeroPolynomial, ratioEliminant, MixedOrdinary.taggedTail, eval_finsetSum] <;>
    ring

/-- This proof works over every field, in particular after applying a label
and then extending to the algebraic closure. -/
theorem irreducible_graph (e w : k) (T : k[X]) {m n : ℕ} (hm : 0 < m) :
    Irreducible (graph e w T m n) := by
  classical
  by_cases he : e = 0
  · rw [graph, ite_eq_left he]
    simpa using (irreducible_C_mul_X_add_C (a := (1 : k[X])) (b := endpointZeroPolynomial w T n)
      one_ne_zero isRelPrime_one_left)
  · rw [graph, ite_eq_right he]
    apply irreducible_C_mul_X_add_C (pow_ne_zero _ X_ne_zero)
    apply IsCoprime.isRelPrime
    apply IsCoprime.pow_left
    apply irreducible_X.coprime_iff_not_dvd.mpr
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp [ratioEliminant, hm.ne', he]

/-- The geometric mixed graph is separable in the cubic parameter variable. -/
theorem derivative_graph_ne_zero (e w : k) (T : k[X]) (m n : ℕ) :
    (graph e w T m n).derivative ≠ 0 := by
  classical
  by_cases he : e = 0
  · simp [graph, he]
  · rw [graph, ite_eq_right he, derivative_add, derivative_mul, derivative_C, zero_mul,
      derivative_X, mul_one, derivative_C, add_zero, zero_add]
    exact C_ne_zero.mpr (pow_ne_zero _ X_ne_zero)

/-- Substitution commutes with forming an orbit product. -/
theorem orbitProduct_eval {j : Type*} (S : Finset j) (G : j → k[X][X]) (f : k[X]) :
    (∏ i ∈ S, G i).eval f = ∏ i ∈ S, (G i).eval f := by
  exact eval_prod S G f

open Classical in
/-- For slots below n the monic sheet degrees are the mixed degree M=m+n
away from the endpoint and n over an endpoint zero. -/
theorem taggedFibre_isMonicOfDegree (e w : k) (h : ι → k) (slot : ι → ℕ) (c₀ c₁ c₂ c₃ : k)
    {m n : ℕ} (hn : 6 < n) (hs : ∀ j, slot j < n) :
    (taggedFibre e w h slot c₀ c₁ c₂ c₃ m n).IsMonicOfDegree
      (if e = 0 then n else m + n) := by
  classical
  have ht : (MixedOrdinary.taggedTail h slot c₀ c₁ c₂ c₃).natDegree < n := by
    unfold MixedOrdinary.taggedTail
    apply (natDegree_add_le _ _).trans_lt
    apply max_lt
    · apply (natDegree_add_le _ _).trans_lt
      apply max_lt
      · apply (natDegree_add_le _ _).trans_lt
        simpa using (show max 5 6 < n by omega)
      · have hu : (∑ j, C (h j) * X ^ slot j).natDegree ≤ n-1 :=
          natDegree_sum_le_of_forall_le Finset.univ (fun j => C (h j) * X ^ slot j) (fun j _ => by
              apply natDegree_mul_le.trans
              rw [natDegree_C, zero_add, natDegree_X_pow]
              have := hs j
              omega)
        omega
    · apply natDegree_map_le.trans_lt
      unfold MixedOrdinary.cubic
      calc
        _ ≤ 3 := by compute_degree
        _ < n := by omega
  by_cases he : e = 0
  · simpa only [taggedFibre, ite_eq_left he] using endpointZeroPolynomial_isMonicOfDegree w _ ht
  · simpa only [taggedFibre, ite_eq_right he] using isMonicOfDegree_ratioEliminant e w _ ht

open Classical in
/-- The zero cubic recovers each label coordinate from its own coefficient
slot. This is also the coefficient calculation for distinguishing conjugate
geometric graphs before applying the counting theorem. -/
theorem coeff_tag_of_zero_cubic (e w : k) (h : ι → k) (slot : ι → ℕ)
    (hslot : Function.Injective slot) {m n : ℕ} (j : ι) (hj : 6 < slot j) (hn : slot j < n) :
    let T := X^5 + X^6 + ∑ u, C (h u) * X^slot u
    ((graph e w T m n).eval 0).coeff (slot j + (if e = 0 then 0 else m)) = h j := by
  classical
  let T : k[X] := X^5 + X^6 + ∑ u, C (h u) * X^slot u
  have ht : T.coeff (slot j) = h j := by
    simp [T, coeff_X_pow, show slot j ≠ 5 by omega, show slot j ≠ 6 by omega,
      finsetSum_coeff, hslot.eq_iff]
  have hz : slot j ≠ 0 := by omega
  dsimp only
  change ((graph e w T m n).eval 0).coeff _ = _
  by_cases he : e = 0
  · simp [graph, he, endpointZeroPolynomial, coeff_add, coeff_sub, coeff_C, coeff_X_pow,
      (show slot j ≠ n by omega), ht, hz]
  · simp [graph, he, ratioEliminant, coeff_X_pow_mul, coeff_add, coeff_sub, coeff_C, coeff_X_pow,
      (show slot j + m ≠ m + n by omega), ht, hz]
    rw [← map_pow, coeff_C, ite_eq_right (by omega)]

end Graph

section OrbitDegree

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [FiniteDimensional K L]

/-- A labelled monic factor of the specialized orbit product is the minimal
polynomial of each of its roots over the label field. The product degree is
the orbit length times the geometric sheet degree. -/
theorem minpoly_label_of_orbit {P : K[X]} {Q : L[X]} (hP : P.Monic) (hirr : Irreducible P)
    (hQ : Q.Monic) (hdeg : P.natDegree = finrank K L * Q.natDegree) {r : Ω}
    (hPr : aeval r P = 0) (hQr : aeval r Q = 0) :
    Q = minpoly L r ∧ Irreducible Q := by
  have hrK : IsIntegral K r := ⟨P, hP, hPr⟩
  have hrL : IsIntegral L r := ⟨Q, hQ, hQr⟩
  have hmin : P = minpoly K r := minpoly.eq_of_irreducible_of_monic hirr hPr hP
  have hle : Q.natDegree ≤ (minpoly L r).natDegree := by
    by_contra! hlt
    have hlarge : finrank K L * (minpoly L r).natDegree < (minpoly K r).natDegree := by
      rw [← hmin, hdeg]
      exact Nat.mul_lt_mul_of_pos_left hlt finrank_pos
    exact (Nat.lt_irrefl _) (residueDegree_bound_over_common_field hrK hlarge)
  have heq := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hrL) hQ (minpoly.dvd L r hQr) hle
  exact ⟨heq, heq ▸ minpoly.irreducible hrL⟩

end OrbitDegree

section OrbitProduct

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]

private def conjugateGraph (σ : L ≃ₐ[k] L) (G : L[X][X]) : L[X][X] :=
  G.map (mapRingHom σ.toRingHom)

/-- The product of all conjugates of a graph polynomial has coefficients in
the new constants. A label field of degree s gives exactly s factors. -/
theorem exists_orbit_product (G : L[X][X]) :
    ∃ O : k[X][X], O.map (mapRingHom (algebraMap k L)) =
      ∏ σ : L ≃ₐ[k] L, G.map (mapRingHom σ.toRingHom) := by
  classical
  let U := ∏ σ : L ≃ₐ[k] L, conjugateGraph σ G
  have hfix (σ : L ≃ₐ[k] L) : conjugateGraph σ U = U := by
    unfold U
    simp only [conjugateGraph]
    rw [Polynomial.map_prod]
    have hm (τ : L ≃ₐ[k] L) : ((G.map (mapRingHom τ.toRingHom)).map (mapRingHom σ.toRingHom)) =
        G.map (mapRingHom (σ*τ).toRingHom) := by
      rw [Polynomial.map_map, mapRingHom_comp]
      rfl
    simp_rw [hm]
    exact Equiv.prod_comp (Equiv.mulLeft σ) (fun τ : L ≃ₐ[k] L => G.map (mapRingHom τ.toRingHom))
  apply (mem_lifts _).mp
  apply (lifts_iff_coeff_lifts _).mpr
  intro i
  change ∃ p : k[X], p.map (algebraMap k L) = U.coeff i
  apply (mem_lifts _).mp
  apply (lifts_iff_coeff_lifts _).mpr
  intro j
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  have he := congrArg (fun f : L[X][X] => (f.coeff i).coeff j) (hfix σ)
  simpa [conjugateGraph, coeff_map] using he

omit [IsGalois k L] in
/-- After specialization the descended polynomial is exactly the product of
the conjugates of the labelled sheet polynomial. -/
theorem orbit_specialization_map (G : L[X][X]) (O : k[X][X])
    (hO : O.map (mapRingHom (algebraMap k L)) =
      ∏ σ : L ≃ₐ[k] L, G.map (mapRingHom σ.toRingHom)) (f : k[X]) :
    (O.eval f).map (algebraMap k L) =
      ∏ σ : L ≃ₐ[k] L, (G.eval (f.map (algebraMap k L))).map σ.toRingHom := by
  let h := mapRingHom (algebraMap k L)
  change h (O.eval f) = _
  rw [← eval_map_apply h, hO, eval_prod]
  apply Finset.prod_congr rfl
  intro σ _
  have hfix : (mapRingHom σ.toRingHom) (h f) = h f := by
    ext i
    simp [h, coeff_map]
  change _ = (mapRingHom σ.toRingHom) (G.eval (h f))
  rw [← eval_map_apply, hfix]

/-- Irreducibility of the **single descended orbit product** implies
irreducibility and full residue degree for every labelled sheet in that
orbit. -/
theorem irreducible_label_specialization (G : L[X][X]) (O : k[X][X])
    (hO : O.map (mapRingHom (algebraMap k L)) =
      ∏ σ : L ≃ₐ[k] L, G.map (mapRingHom σ.toRingHom)) (f : k[X])
    (hirr : Irreducible (O.eval f)) (hm : (G.eval (f.map (algebraMap k L))).Monic)
    (hp : 0 < (G.eval (f.map (algebraMap k L))).natDegree) :
    Irreducible (G.eval (f.map (algebraMap k L))) := by
  let P := O.eval f
  let Q := G.eval (f.map (algebraMap k L))
  let σQ (σ : L ≃ₐ[k] L) := Q.map σ.toRingHom
  have hmaps : P.map (algebraMap k L) = ∏ σ, σQ σ := orbit_specialization_map G O hO f
  have hmon (σ) : (σQ σ).Monic := hm.map _
  have hPmon : P.Monic := by
    apply (monic_map_iff (f := algebraMap k L)).mp
    rw [hmaps]
    exact monic_prod_of_monic _ _ fun i _ => hmon i
  have hsize : P.natDegree = finrank k L * Q.natDegree := by
    rw [← hPmon.natDegree_map (algebraMap k L), hmaps, natDegree_prod_of_monic _ _ (fun i _ => hmon i)]
    have hσ (i) : (σQ i).natDegree = Q.natDegree := hm.natDegree_map _
    simp only [hσ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank]
    rfl
  have hdiv : Q ∣ P.map (algebraMap k L) := by
    rw [hmaps]
    have h := Finset.dvd_prod_of_mem σQ (Finset.mem_univ (1 : L ≃ₐ[k] L))
    have he : σQ 1 = Q := Polynomial.map_id (p := Q)
    rwa [he] at h
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure L) Q
    (degree_ne_of_natDegree_ne hp.ne')
  have hz : aeval r P = 0 := by
    rw [← aeval_map_algebraMap L]
    have h := _root_.map_dvd (aeval r) hdiv
    rw [hr] at h
    exact eq_zero_of_zero_dvd h
  exact (minpoly_label_of_orbit hPmon hirr hm hsize hz hr).2

/-- Descent of the product indexed by the embeddings of a label field. -/
def orbitPolynomial (k : Type*) [Field k] {L : Type*} [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] (G : L[X][X]) : k[X][X] :=
  Classical.choose (exists_orbit_product (k := k) G)

theorem orbitPolynomial_map (G : L[X][X]) :
    (orbitPolynomial k G).map (mapRingHom (algebraMap k L)) =
      ∏ σ : L ≃ₐ[k] L, G.map (mapRingHom σ.toRingHom) :=
  Classical.choose_spec (exists_orbit_product (k := k) G)

private theorem isUnit_of_isUnit_map {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] (φ : A →+* B) (hinj : Function.Injective φ)
    (hu : ∀ a, IsUnit (φ a) → IsUnit a) {p : A[X]} (hp : IsUnit (p.map φ)) : IsUnit p := by
  have hd := natDegree_eq_zero_of_isUnit hp
  rw [natDegree_map_eq_of_injective hinj] at hd
  rw [eq_C_of_natDegree_eq_zero hd, Polynomial.map_C, isUnit_C] at hp
  rw [eq_C_of_natDegree_eq_zero hd, isUnit_C]
  exact hu _ hp

/-- Transitivity of the conjugates descends geometric irreducibility to the
orbit product over the constants. The pairwise condition excludes repeated
geometric factors, as ensured by distinct labels. -/
theorem irreducible_orbitPolynomial (G : L[X][X]) (hirr : Irreducible G)
    (hp : Pairwise fun σ τ : L ≃ₐ[k] L =>
      IsRelPrime (G.map (mapRingHom σ.toRingHom)) (G.map (mapRingHom τ.toRingHom))) :
    Irreducible (orbitPolynomial k G) := by
  classical
  let φ := algebraMap k L
  let ι := mapRingHom (mapRingHom φ)
  let s (σ : L ≃ₐ[k] L) := G.map (mapRingHom σ.toRingHom)
  let P := orbitPolynomial k G
  have hmap : ι P = ∏ σ, s σ := orbitPolynomial_map G
  have h1 : s 1 = G := by
    change G.map (mapRingHom (RingHom.id L)) = G
    simp
  have hdiv : G ∣ ι P := by rw [hmap, ← h1]; exact Finset.dvd_prod_of_mem s (Finset.mem_univ _)
  have hne : ι P ≠ 0 := by
    rw [hmap]
    apply Finset.prod_ne_zero_iff.mpr
    intro σ _
    exact (Polynomial.map_ne_zero_iff (Polynomial.map_injective σ.toRingHom σ.injective)).2 hirr.ne_zero
  have hreflect (H : k[X][X]) (hu : IsUnit (ι H)) : IsUnit H :=
    isUnit_of_isUnit_map (mapRingHom φ) (Polynomial.map_injective _ φ.injective)
      (fun p hp => isUnit_of_isUnit_map φ φ.injective
        (fun _ hz => ((map_ne_zero_iff φ φ.injective).mp hz.ne_zero).isUnit) hp) hu
  have descend (H : k[X][X]) (h : G ∣ ι H) : ι P ∣ ι H := by
    rw [hmap]
    apply Fintype.prod_dvd_of_isRelPrime hp
    intro σ
    let f := mapRingHom (mapRingHom σ.toRingHom)
    have hf : f (ι H) = ι H := by
      ext i j
      simp [f, ι, φ, coeff_map]
    change f G ∣ ι H
    simpa only [hf] using (_root_.map_dvd f h)
  refine ⟨fun h => hirr.not_isUnit (isUnit_of_dvd_unit hdiv (h.map ι)), ?_⟩
  intro H V heq
  have hf : ι P = ι H * ι V := (congrArg ι heq).trans (map_mul ι H V)
  rcases hirr.prime.dvd_or_dvd (hf ▸ hdiv) with h | h
  · right
    apply hreflect
    exact (mul_dvd_left_iff_isUnit (left_ne_zero_of_mul (hf ▸ hne))).mp (hf ▸ descend H h)
  · left
    apply hreflect
    exact (mul_dvd_right_iff_isUnit (right_ne_zero_of_mul (hf ▸ hne))).mp (hf ▸ descend V h)

/-- Pairwise distinct separable geometric factors make the descended orbit
separable in the parameter variable in every characteristic. -/
theorem derivative_orbitPolynomial_ne_zero (G : L[X][X]) (hirr : Irreducible G)
    (hd : G.derivative ≠ 0) (hp : Pairwise fun σ τ : L ≃ₐ[k] L =>
      IsRelPrime (G.map (mapRingHom σ.toRingHom)) (G.map (mapRingHom τ.toRingHom))) :
    (orbitPolynomial k G).derivative ≠ 0 := by
  classical
  let s (σ : L ≃ₐ[k] L) := G.map (mapRingHom σ.toRingHom)
  let R := ∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[k] L), s σ
  have h1 : s 1 = G := by
    change G.map (mapRingHom (RingHom.id L)) = G
    simp
  have hm : (orbitPolynomial k G).map (mapRingHom (algebraMap k L)) = G * R := by
    rw [orbitPolynomial_map]
    change ∏ σ, s σ = G * R
    exact (Finset.mul_prod_erase _ s (Finset.mem_univ (1 : L ≃ₐ[k] L))).symm.trans
      (congrArg (· * R) h1)
  have hR : ¬G ∣ R := by
    apply hirr.prime.not_dvd_finsetProd
    intro σ hσ
    have hc := hp (i := 1) (j := σ) (Finset.ne_of_mem_erase hσ).symm
    change IsRelPrime (s 1) (s σ) at hc
    rw [h1] at hc
    exact hirr.isRelPrime_iff_not_dvd.mp hc
  intro he
  have hzero : (G * R).derivative = 0 := by rw [← hm, derivative_map, he, Polynomial.map_zero]
  rw [derivative_mul] at hzero
  have hdiv : G ∣ G.derivative * R :=
    (dvd_add_left (dvd_mul_right G R.derivative)).mp (hzero ▸ dvd_zero G)
  exact (hirr.prime.dvd_or_dvd hdiv).elim (fun h => hd (dvd_derivative_iff.mp h)) hR

omit [FiniteDimensional k L] [IsGalois k L] in
/-- Conjugates of a graph whose specialized coefficients generate the label
field are distinct primes. Evaluation at zero witnesses their distinction. -/
theorem pairwise_conjugates_of_generating_coeffs (G : L[X][X]) (hirr : Irreducible G)
    (hm : (G.eval 0).Monic) {ι : Type*} (h : ι → L) (slot : ι → ℕ)
    (hgen : Algebra.adjoin k (Set.range h) = ⊤) (hc : ∀ j, (G.eval 0).coeff (slot j) = h j) :
    Pairwise fun σ τ : L ≃ₐ[k] L =>
      IsRelPrime (G.map (mapRingHom σ.toRingHom)) (G.map (mapRingHom τ.toRingHom)) := by
  intro σ τ hne
  have horb : Irreducible (G.map (mapRingHom σ.toRingHom)) :=
    (MulEquiv.irreducible_iff (f := Polynomial.mapEquiv (Polynomial.mapEquiv σ.toRingEquiv))).mpr hirr
  apply horb.isRelPrime_iff_not_dvd.mpr
  intro hdiv
  have heval (v : L ≃ₐ[k] L) :
      (G.map (mapRingHom v.toRingHom)).eval 0 = (G.eval 0).map v.toRingHom := by
    exact eval_zero_map _ _
  have hd := _root_.map_dvd (evalRingHom (0 : L[X])) hdiv
  change (G.map (mapRingHom σ.toRingHom)).eval 0 ∣ (G.map (mapRingHom τ.toRingHom)).eval 0 at hd
  rw [heval, heval] at hd
  have heq := eq_of_monic_of_dvd_of_natDegree_le (hm.map σ.toRingHom) (hm.map τ.toRingHom) hd
    (by rw [hm.natDegree_map, hm.natDegree_map])
  apply hne
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top hgen
  rintro _ ⟨j, rfl⟩
  have hh := congrArg (fun f : L[X] => f.coeff (slot j)) heq
  simpa [coeff_map, hc] using hh.symm

theorem irreducible_orbit_of_generating_coeffs (G : L[X][X]) (hirr : Irreducible G)
    (hm : (G.eval 0).Monic) {ι : Type*} (h : ι → L) (slot : ι → ℕ)
    (hgen : Algebra.adjoin k (Set.range h) = ⊤) (hc : ∀ j, (G.eval 0).coeff (slot j) = h j) :
    Irreducible (orbitPolynomial k G) :=
  irreducible_orbitPolynomial G hirr (pairwise_conjugates_of_generating_coeffs G hirr hm h slot hgen hc)

/-- The generators in distinct slots make the graph orbit product irreducible
over the constants. This verifies the irreducibility hypothesis on each
input polynomial in Entin's theorem, including the derivative condition. -/
theorem irreducible_separable_tagged_orbit {ι : Type*} [Fintype ι] (e w : L) (h : ι → L)
    (slot : ι → ℕ) (hslot : Function.Injective slot) {m n : ℕ} (hm : 0 < m)
    (hn : 6 < n) (hslots : ∀ j, 6 < slot j ∧ slot j < n)
    (hgen : Algebra.adjoin k (Set.range h) = ⊤) :
    Irreducible (orbitPolynomial k (graph e w (X^5 + X^6 + ∑ j, C (h j) * X^slot j) m n)) ∧
      (orbitPolynomial k (graph e w (X^5 + X^6 + ∑ j, C (h j) * X^slot j) m n)).derivative ≠ 0 := by
  classical
  let T := (X^5 + X^6 + ∑ j, C (h j) * X^slot j : L[X])
  have he := eval_graph_cubic e w h slot 0 0 0 0 m n
  simp only [MixedOrdinary.cubic, map_zero, zero_mul, add_zero] at he
  have hmon : (eval 0 (graph e w T m n)).Monic := by
    change (eval 0 (graph e w (X^5 + X^6 + ∑ j, C (h j) * X^slot j) m n)).Monic
    rw [he]
    exact (taggedFibre_isMonicOfDegree e w h slot 0 0 0 0 hn (fun j => (hslots j).2)).monic
  have hi := irreducible_graph e w T hm (n := n)
  have hp := pairwise_conjugates_of_generating_coeffs (graph e w T m n) hi hmon h
    (fun j => slot j + (if e = 0 then 0 else m)) hgen
    (fun j => coeff_tag_of_zero_cubic e w h slot hslot j (hslots j).1 (hslots j).2)
  exact ⟨irreducible_orbitPolynomial _ hi hp,
    derivative_orbitPolynomial_ne_zero _ hi (derivative_graph_ne_zero e w T m n) hp⟩

end OrbitProduct

section Counting

variable {k : Type*} [Field k]

/-- A point in cubic parameter space, with constant coefficient first. -/
abbrev Parameters (k : Type*) := k × (k × k × k)

def polynomial (c : Parameters k) : k[X] := MixedOrdinary.cubic c.1 c.2.1 c.2.2.1 c.2.2.2

/-- Exactly the cubics counted by Entin for a finite family of orbit products
in the two variables. The leading coefficient is required to be nonzero. -/
def irreducibleCubics [Fintype k] {ι : Type*} [Fintype ι] (O : ι → k[X][X]) :
    Finset (Parameters k) := by
  classical
  exact Finset.univ.filter fun c => c.2.2.2 ≠ 0 ∧ ∀ j, Irreducible ((O j).eval (polynomial c))

theorem mem_irreducibleCubics [Fintype k] {ι : Type*} [Fintype ι]
    {O : ι → k[X][X]} {c : Parameters k} :
    c ∈ irreducibleCubics O ↔ c.2.2.2 ≠ 0 ∧ ∀ j, Irreducible ((O j).eval (polynomial c)) := by
  classical
  simp [irreducibleCubics]

/-- A count over the four-dimensional cubic parameter space supplies a
simultaneous specialization outside a prescribed exceptional locus. In a
prime-degree extension the surviving constant coefficient generates the field. -/
theorem exists_cubic_of_count {L : Type*} [Field L] [Fintype L] [Finite k] [Algebra k L]
    [FiniteDimensional k L] {ι : Type*} [Fintype ι] (O : ι → L[X][X])
    (exceptional : Finset (Parameters L)) (excludedConstants : Finset L)
    (hprime : (finrank k L).Prime)
    (hcount : exceptional.card + (Nat.card L)^3 * (Nat.card k + excludedConstants.card) <
      (irreducibleCubics O).card) :
    ∃ c : Parameters L, c ∉ exceptional ∧ c.1 ∉ excludedConstants ∧
      (minpoly k c.1).natDegree = finrank k L ∧ c.2.2.2 ≠ 0 ∧
      ∀ j, Irreducible ((O j).eval (polynomial c)) := by
  classical
  let S := irreducibleCubics O \ exceptional
  have hfibre (a : L) : (S.filter fun c => c.1 = a).card ≤ (Nat.card L)^3 := by
    let F := S.filter fun c => c.1 = a
    have h : Fintype.card F ≤ Fintype.card (L × L × L) :=
      Fintype.card_le_of_injective (fun c : F => c.val.2) (by
        intro x y he
        apply Subtype.ext
        exact Prod.ext ((Finset.mem_filter.mp x.property).2.trans
          (Finset.mem_filter.mp y.property).2.symm) he)
    simpa only [F, Fintype.card_coe, Fintype.card_prod, Nat.card_eq_fintype_card, pow_succ,
      pow_zero, one_mul, Nat.mul_assoc] using h
  have hs : (Nat.card L)^3 * (Nat.card k + excludedConstants.card) < S.card := by
    have := Finset.card_le_card_sdiff_add_card (s := irreducibleCubics O) (t := exceptional)
    change _ < (irreducibleCubics O \ exceptional).card
    omega
  obtain ⟨c,hc,ha,hd⟩ := exists_full_degree_parameter_of_many_points k hprime S Prod.fst
    excludedConstants _ hfibre hs
  obtain ⟨hg,he⟩ := Finset.mem_sdiff.mp hc
  exact ⟨c, he, ha, hd, mem_irreducibleCubics.mp hg⟩

/-- Coordinates for the closed exceptional locus in the cubic parameter space. -/
def coordinates (c : Parameters k) : Fin 4 → k := ![c.1, c.2.1, c.2.2.1, c.2.2.2]

/-- A fixed exceptional hypersurface removes at most its degree times Q³
cubics, in all characteristics. -/
theorem exceptional_card_le [Fintype k] (bad : Finset (Parameters k))
    {H : MvPolynomial (Fin 4) k} (hH : H ≠ 0)
    (hbad : ∀ c ∈ bad, MvPolynomial.eval (coordinates c) H = 0) :
    bad.card ≤ H.totalDegree * (Nat.card k)^3 := by
  classical
  let Z := Finset.univ.filter fun x : Fin 4 → k => MvPolynomial.eval x H = 0
  have hc : bad.card ≤ Z.card := Finset.card_le_card_of_injOn coordinates
    (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad c hc⟩) (by
      intro a _ b _ hab
      exact Prod.ext (congrFun hab 0) (Prod.ext (congrFun hab 1)
        (Prod.ext (congrFun hab 2) (congrFun hab 3))))
  apply hc.trans
  let Q := Nat.card k
  have hq : (0 : ℚ≥0) < Q := by exact_mod_cast (Nat.card_pos (α := k))
  have h := MvPolynomial.schwartz_zippel_totalDegree hH (Finset.univ : Finset k)
  simp only [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_eq_nat_card] at h
  change (Z.card : ℚ≥0) / Q^4 ≤ H.totalDegree / Q at h
  have hh := (div_le_div_iff₀ (pow_pos hq 4) hq).mp h
  have he : (H.totalDegree : ℚ≥0) * Q^4 = (H.totalDegree * Q^3) * Q := by ring
  rw [he] at hh
  exact_mod_cast (le_of_mul_le_mul_right hh hq)

/-- The half-main-term lower bound from Entin dominates a cubic exceptional
locus and the forbidden constant coefficients when the field is large. -/
theorem count_exceeds_exclusions {Q D B bad good a : ℕ} (hQ : 0 < Q)
    (hhalf : Q ^ 4 ≤ 2 * D * good) (hbad : bad ≤ B * Q^3)
    (hsize : 2 * D * (B + a) < Q) : bad + Q^3*a < good := by
  by_contra! hn
  have h := Nat.mul_le_mul_left (2*D) (hn.trans (Nat.add_le_add_right hbad _))
  have hlt := Nat.mul_lt_mul_of_pos_right hsize (pow_pos hQ 3)
  have he : 2*D*(B*Q^3+Q^3*a) = 2*D*(B+a)*Q^3 := by ring
  have hq : Q^4 = Q*Q^3 := by ring
  omega

section Simultaneous

variable {K : Type*} [Field K] [Fintype K] {I ι : Type*} [Fintype I] [Fintype ι]
    (L : I → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)] [∀ i, IsGalois K (L i)]

/-- Each index represents one Frobenius orbit. Its coordinates and its tag
values live in the label field, and its orbit product lives over K. -/
def labelOrbit (e w : (i : I) → L i) (h : (i : I) → ι → L i) (slot : ι → ℕ)
    (m n : ℕ) (i : I) : K[X][X] :=
  orbitPolynomial K (graph (e i) (w i) (X^5 + X^6 + ∑ j, C (h i j) * X^slot j) m n)

include L in
/-- The numerical Entin input now concerns the actual descended tagged graphs.
One common cubic makes every labelled nonzero-sheet polynomial irreducible,
avoids the geometric exceptional set, and generates the new constants by its
constant coefficient. -/
theorem exists_simultaneous_tagged_cubic [Finite k] [Algebra k K] [FiniteDimensional k K]
    (e w : (i : I) → L i) (h : (i : I) → ι → L i) (slot : ι → ℕ) {m n : ℕ}
    (hn : 6 < n) (hs : ∀ j, slot j < n) (hprime : (finrank k K).Prime)
    (exceptional : Finset (Parameters K)) (excluded : Finset K)
    (hcount : exceptional.card + (Nat.card K)^3 * (Nat.card k + excluded.card) <
      (irreducibleCubics (labelOrbit (K := K) L e w h slot m n)).card) :
    ∃ c : Parameters K, c ∉ exceptional ∧ c.1 ∉ excluded ∧ k⟮c.1⟯ = ⊤ ∧
      c.2.2.2 ≠ 0 ∧ ∀ i, let φ := algebraMap K (L i)
        Irreducible (taggedFibre (e i) (w i) (h i) slot (φ c.1) (φ c.2.1)
          (φ c.2.2.1) (φ c.2.2.2) m n) := by
  obtain ⟨c, he, hx, hd, hc, hi⟩ := exists_cubic_of_count (k := k) _ exceptional excluded hprime hcount
  have hgen : k⟮c.1⟯ = ⊤ := eq_of_le_of_finrank_le le_top (by
    rw [finrank_top', adjoin.finrank (Algebra.IsIntegral.isIntegral (R := k) c.1), hd])
  refine ⟨c, he, hx, hgen, hc, ?_⟩
  intro i
  let φ := algebraMap K (L i)
  let G := graph (e i) (w i) (X^5 + X^6 + ∑ j, C (h i j) * X^slot j) m n
  have heval : G.eval ((polynomial c).map φ) =
      taggedFibre (e i) (w i) (h i) slot (φ c.1) (φ c.2.1) (φ c.2.2.1) (φ c.2.2.2) m n := by
    have heq : (polynomial c).map φ = MixedOrdinary.cubic (φ c.1) (φ c.2.1) (φ c.2.2.1) (φ c.2.2.2) := by
      simp [polynomial, MixedOrdinary.cubic]
    rw [heq]
    exact eval_graph_cubic ..
  have hm := taggedFibre_isMonicOfDegree (m := m) (e i) (w i) (h i) slot (φ c.1) (φ c.2.1)
    (φ c.2.2.1) (φ c.2.2.2) hn hs
  dsimp only
  rw [← heval] at hm ⊢
  apply irreducible_label_specialization G (orbitPolynomial K G) (orbitPolynomial_map _) (polynomial c)
    (hi i) hm.monic
  rw [hm.natDegree_eq]
  split <;> omega

/-- Entin's half-main-term estimate and an equation containing the exceptional
locus suffice for simultaneous specialization. If the geometric sheet degrees
are dᵢ, Entin permits D to be their product for all sufficiently large Q. -/
theorem exists_tagged_cubic_of_entin_bound [Finite k] [Algebra k K] [FiniteDimensional k K]
    (e w : (i : I) → L i) (h : (i : I) → ι → L i) (slot : ι → ℕ) {m n : ℕ}
    (hn : 6 < n) (hs : ∀ j, slot j < n) (hprime : (finrank k K).Prime)
    (bad : Finset (Parameters K)) (excluded : Finset K)
    (H : MvPolynomial (Fin 4) K) (hH : H ≠ 0)
    (hbad : ∀ c ∈ bad, MvPolynomial.eval (coordinates c) H = 0)
    (D : ℕ) (hsize : 2 * D * (H.totalDegree + (Nat.card k + excluded.card)) < Nat.card K)
    (hEntin : (Nat.card K)^4 ≤ 2 * D * (irreducibleCubics (labelOrbit (K := K) L e w h slot m n)).card) :
    ∃ c : Parameters K, c ∉ bad ∧ c.1 ∉ excluded ∧ k⟮c.1⟯ = ⊤ ∧
      c.2.2.2 ≠ 0 ∧ ∀ i, let φ := algebraMap K (L i)
        Irreducible (taggedFibre (e i) (w i) (h i) slot (φ c.1) (φ c.2.1)
          (φ c.2.2.1) (φ c.2.2.2) m n) :=
  exists_simultaneous_tagged_cubic L e w h slot hn hs hprime bad excluded
    (count_exceeds_exclusions Nat.card_pos hEntin (exceptional_card_le bad hH hbad) hsize)

end Simultaneous

/-- One may take arbitrarily large finite subfields of a fixed algebraic closure
while reserving past prime indices and keeping each Frobenius period unchanged. -/
theorem exists_allowed_constants (k : Type*) [Field k] [Finite k] {ι : Type*}
    (σ : Equiv.Perm ι) (period bound : ℕ) (hp : period ≠ 0)
    (hl : ∀ j, Function.minimalPeriod σ j ∣ period) (forbidden : Finset ℕ) :
    ∃ L : IntermediateField k (AlgebraicClosure k), FiniteDimensional k L ∧
      bound < finrank k L ∧ (finrank k L).Prime ∧ finrank k L ∉ forbidden ∧
      bound < Nat.card L ∧ ∀ j, Function.minimalPeriod (σ ^ finrank k L) j = Function.minimalPeriod σ j := by
  obtain ⟨q, hq, hprime, hcong, hf⟩ := exists_prime_degree_avoiding period bound hp forbidden
  obtain ⟨a, ha⟩ := exists_constant_of_degree k q hprime.ne_zero
  let L := k⟮a⟯
  have hint := Algebra.IsIntegral.isIntegral (R := k) a
  let : FiniteDimensional k L := adjoin.finiteDimensional hint
  have hd : finrank k L = q := (adjoin.finrank hint).trans ha
  refine ⟨L, inferInstance, hd ▸ hq, hd ▸ hprime, hd ▸ hf, ?_, ?_⟩
  · rw [Module.natCard_eq_pow_finrank (K := k), hd]
    exact hq.trans (q.lt_two_pow_self.trans_le (Nat.pow_le_pow_left Finite.one_lt_card q))
  · intro j
    rw [hd]
    exact label_period_pow_of_modEq_one σ j hprime.pos hcong (hl j)

end Counting

section Reservation

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

private theorem simple_relative_degree (A : IntermediateField k Ω) (r : Ω) (hr : IsIntegral A r) :
    relativeDegree (show A ≤ A ⊔ k⟮r⟯ from le_sup_left) = (minpoly A r).natDegree := by
  have h : extendScalars (show A ≤ A ⊔ k⟮r⟯ from le_sup_left) = A⟮r⟯ := by
    apply restrictScalars_injective k
    rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup]
  rw [relativeDegree, h, adjoin.finrank hr]

/-- The degree of an individual sheet over its label field is preserved over
the infinite compositum with all future constants. The reserved finite field
contains the label coordinates and the root. -/
theorem minpoly_degree_after_constants (J A : IntermediateField k Ω) [FiniteDimensional k J]
    (hA : A ≤ J) (r : Ω) (hr : r ∈ J) (C : ℕ → IntermediateField k Ω) (hC : Monotone C)
    (hbase : C 0 = ⊥) (hstep : ∀ n, let q := relativeDegree (hC (Nat.le_succ n))
      q.Prime ∧ q ∉ (finrank k J).primeFactors) :
    let K := ⨆ n, C n
    (minpoly (adjoin K (A : Set Ω)) r).natDegree = (minpoly A r).natDegree := by
  let K := ⨆ n, C n
  have hi : IsIntegral k r := by
    let x : J := ⟨r, hr⟩
    exact (Algebra.IsIntegral.isIntegral (R := k) x).map J.val
  have hcop := coprime_of_future_prime_degrees (finrank k J) C hC hbase (fun n => by
    obtain ⟨hp, hf⟩ := hstep n
    exact ⟨hp, fun h => hf (Nat.mem_primeFactors.mpr ⟨hp, h, finrank_pos.ne'⟩)⟩)
  have hRJ : A ⊔ k⟮r⟯ ≤ J := sup_le hA (adjoin_simple_le_iff.mpr hr)
  have hd := relativeDegree_adjoin_future_constants (show A ≤ A ⊔ k⟮r⟯ from le_sup_left)
    hRJ C hC hcop
  have hadj : adjoin K (↑(A ⊔ k⟮r⟯) : Set Ω) = adjoin K (A : Set Ω) ⊔ K⟮r⟯ := by
    have hp : A ⊔ k⟮r⟯ = adjoin k ((A : Set Ω) ∪ {r}) := by rw [adjoin_union, adjoin_self]
    rw [hp, adjoin_adjoin_right, adjoin_union]
  rw [simple_relative_degree A r hi.tower_top] at hd
  dsimp only at hd ⊢
  change (minpoly (adjoin K (A : Set Ω)) r).natDegree = _
  have hiK : IsIntegral K r := hi.tower_top
  rw [← simple_relative_degree _ _ hiK.tower_top]
  convert hd using 1
  congr 1
  exact hadj.symm

/-- Both residue estimates used in the mixed tower survive the same infinite
sequence of allowed extensions. The original sheet polynomial is assumed
irreducible over the label field, not over the bigger common coordinate field. -/
theorem preserve_protected_root (J A E : IntermediateField k Ω) [FiniteDimensional k J]
    (hAE : A ≤ E) (hE : E ≤ J) (r : Ω) (hr : r ∈ J) (P : A[X])
    (hm : P.Monic) (hirr : Irreducible P) (hroot : aeval r P = 0) (cutoff : ℕ)
    (hlarge : relativeDegree hAE * cutoff < P.natDegree)
    (C : ℕ → IntermediateField k Ω) (hC : Monotone C) (hbase : C 0 = ⊥)
    (hstep : ∀ n, let q := relativeDegree (hC (Nat.le_succ n))
      q.Prime ∧ q ∉ (finrank k J).primeFactors) :
    let K := ⨆ n, C n
    (minpoly (adjoin K (A : Set Ω)) r).natDegree = P.natDegree ∧
      cutoff < (minpoly (adjoin K (E : Set Ω)) r).natDegree := by
  dsimp only
  rw [minpoly_degree_after_constants J A (hAE.trans hE) r hr C hC hbase hstep,
    minpoly_degree_after_constants J E hE r hr C hC hbase hstep]
  have hP := minpoly.eq_of_irreducible_of_monic hirr hroot hm
  refine ⟨congrArg natDegree hP.symm, ?_⟩
  let L := extendScalars hAE
  have : FiniteDimensional k E := FiniteDimensional.of_injective
    (inclusion hE).toLinearMap (inclusion hE).injective
  let : FiniteDimensional k L := inferInstanceAs (FiniteDimensional k E)
  have : FiniteDimensional A L := FiniteDimensional.right k A L
  exact residueDegree_bound_over_common_field (L := L) (show IsIntegral A r from ⟨P, hm, hroot⟩)
    (by rwa [← hP])

/-- Passing from an individual label field to the common coordinate field
costs at most the degree of the old common field E, even after adjoining the
new constants. This is the factor used when choosing n > i(m+H)[E:k₀]. -/
theorem compositum_cost_le (K E T : IntermediateField k Ω)
    [FiniteDimensional k K] [FiniteDimensional k E] (hKT : K ≤ T) (hTE : T ≤ K ⊔ E) :
    relativeDegree hTE ≤ finrank k E := by
  have : FiniteDimensional k T := FiniteDimensional.of_injective
    (inclusion hTE).toLinearMap (inclusion hTE).injective
  have ht := finrank_le_of_le_right hKT
  have hmul : finrank k T * relativeDegree hTE = finrank k (K ⊔ E : IntermediateField k Ω) :=
    finrank_mul_finrank k T (extendScalars hTE)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < finrank k K from finrank_pos)
  calc
    _ ≤ finrank k T * relativeDegree hTE := Nat.mul_le_mul_right _ ht
    _ = _ := hmul
    _ ≤ _ := finrank_sup_le K E

/-- Coefficient inclusion of the old label field into its compositum
with a (possibly infinite) field of constants. -/
def labelInclusion (A K : IntermediateField k Ω) : A →+* adjoin K (A : Set Ω) :=
  (inclusion (show A ≤ (adjoin K (A : Set Ω)).restrictScalars k from subset_adjoin K _)).toRingHom

/-- The irreducible labelled polynomial itself stays irreducible after the
infinite constant extension, and becomes the minimal polynomial of the same
geometric root. -/
theorem irreducible_after_constants (J A : IntermediateField k Ω) [FiniteDimensional k J]
    (hA : A ≤ J) {r : Ω} (hr : r ∈ J) {P : A[X]} (hm : P.Monic) (hirr : Irreducible P)
    (hroot : aeval r P = 0) (C : ℕ → IntermediateField k Ω) (hC : Monotone C)
    (hbase : C 0 = ⊥) (hstep : ∀ n, let q := relativeDegree (hC (Nat.le_succ n))
      q.Prime ∧ q ∉ (finrank k J).primeFactors) :
    let K := ⨆ n, C n
    P.map (labelInclusion A K) = minpoly (adjoin K (A : Set Ω)) r ∧
      Irreducible (P.map (labelInclusion A K)) := by
  let K := ⨆ n, C n
  let B := adjoin K (A : Set Ω)
  let φ := labelInclusion A K
  let : Algebra A B := φ.toAlgebra
  let : IsScalarTower A B Ω := .of_algebraMap_eq fun _ => rfl
  have hz : aeval r (P.map φ) = 0 := by
    change aeval r (P.map (algebraMap A B)) = 0
    rwa [aeval_map_algebraMap]
  have hi : IsIntegral B r := ⟨P.map φ, hm.map _, hz⟩
  have hd : (minpoly B r).natDegree = P.natDegree := by
    rw [show (minpoly B r).natDegree = (minpoly A r).natDegree from
      minpoly_degree_after_constants J A hA r hr C hC hbase hstep,
      ← minpoly.eq_of_irreducible_of_monic hirr hroot hm]
  have he := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (hm.map φ)
    (minpoly.dvd B r hz) (by rw [hm.natDegree_map, hd])
  exact ⟨he, he ▸ minpoly.irreducible hi⟩

/-- Take the actual finite field generated by the coordinates and residues
registered at one stage. Its prime divisors are the finite reservation. -/
theorem exists_reservation (S : Finset Ω) (hS : ∀ x ∈ S, IsIntegral k x) :
    ∃ J : IntermediateField k Ω, FiniteDimensional k J ∧ ∀ x ∈ S, x ∈ J :=
  ⟨adjoin k (S : Set Ω), finiteDimensional_adjoin hS, fun _ hx => subset_adjoin k _ hx⟩

/-- A new prime can be chosen at every stage while respecting *all* earlier
finite reservations and the prescribed orbit period of the present stage. -/
theorem exists_prime_schedule (reserved : ℕ → Finset ℕ) (bound period : ℕ → ℕ)
    (hp : ∀ n, period n ≠ 0) :
    ∃ q : ℕ → ℕ, ∀ n, bound n < q n ∧ (q n).Prime ∧
      q n ≡ 1 [MOD period n] ∧ ∀ j ≤ n, q n ∉ reserved j := by
  classical
  have h n := exists_prime_degree_avoiding (period n) (bound n) (hp n)
    ((Finset.range (n+1)).biUnion reserved)
  choose q hq hprime hcong hprotected using h
  refine ⟨q, fun n => ⟨hq n, hprime n, hcong n, ?_⟩⟩
  intro j hj hmem
  exact hprotected n (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hmem⟩)

/-- Realize an arbitrary positive relative degree by an actual extension of a
given constant field, inside one fixed algebraic closure of the prime field. -/
theorem exists_next_constant_field [Finite k] (A : IntermediateField k (AlgebraicClosure k))
    [FiniteDimensional k A] (q : ℕ) (hq : q ≠ 0) :
    ∃ B : IntermediateField k (AlgebraicClosure k), FiniteDimensional k B ∧
      ∃ h : A ≤ B, relativeDegree h = q := by
  let : Finite A := Module.finite_of_finite k
  obtain ⟨a, ha⟩ := exists_constant_of_degree A q hq
  let f : AlgebraicClosure A →ₐ[A] AlgebraicClosure k := IsAlgClosed.lift
  let r := f a
  have hi := Algebra.IsIntegral.isIntegral (R := k) r
  let : FiniteDimensional k k⟮r⟯ := adjoin.finiteDimensional hi
  refine ⟨A ⊔ k⟮r⟯, inferInstance, le_sup_left, ?_⟩
  rw [simple_relative_degree A r hi.tower_top]
  exact (congrArg natDegree (minpoly.algHom_eq f f.injective a)).trans ha

/-- The scheduled indices are realized by an increasing sequence of finite
subfields of one algebraic closure. Every coefficient field after stage j
has an allowed index at that stage. -/
theorem exists_constant_tower [Finite k] (reserved : ℕ → Finset ℕ) (bound period : ℕ → ℕ)
    (hp : ∀ n, period n ≠ 0) :
    ∃ (C : ℕ → IntermediateField k (AlgebraicClosure k)) (hC : Monotone C), C 0 = ⊥ ∧
      (∀ n, FiniteDimensional k (C n)) ∧ ∀ n, let q := relativeDegree (hC (Nat.le_succ n))
        bound n < q ∧ q.Prime ∧ q ≡ 1 [MOD period n] ∧ ∀ j ≤ n, q ∉ reserved j := by
  obtain ⟨q, hq⟩ := exists_prime_schedule reserved bound period hp
  let Stage := {A : IntermediateField k (AlgebraicClosure k) // FiniteDimensional k A}
  have step (n : ℕ) (A : Stage) : ∃ B : Stage, ∃ h : A.val ≤ B.val, relativeDegree h = q n := by
    let : FiniteDimensional k A.val := A.property
    obtain ⟨B, hB, hle, hqB⟩ := exists_next_constant_field A.val _ (hq n).2.1.ne_zero
    exact ⟨⟨B, hB⟩, hle, hqB⟩
  choose nextStage inc deg using step
  let C (n : ℕ) : Stage := Nat.rec (⟨⊥, inferInstance⟩ : Stage) nextStage n
  have hC : Monotone (fun n => (C n).val) := monotone_nat_of_le_succ (fun n => inc n (C n))
  refine ⟨fun n => (C n).val, hC, rfl, fun n => (C n).property, fun n => ?_⟩
  exact deg n (C n) ▸ hq n

end Reservation

end HereditaryAtomicity.PrimeCounterexample.MixedSpecialization

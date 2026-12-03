import Factorization.Hereditary
import HereditaryAtomicity.CharP.CofinalAlgebraDerivation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# Two logarithmic derivatives from a strict chain

For the product estimate we use the directed source ring generated
by the elements `d * (y 0) ^ (2 * p) * (y n) ^ p` over the source elements
in the ambient p-th powers. These coefficients are killed by the Euler
derivation. Evaluating that derivation on an atom in one stage gives a
multiple of the stage generator. This supplies the divisibility and
nonvanishing conditions in the final paired logarithmic derivative.
-/

noncomputable section
namespace HereditaryAtomicity.AffinePerfection

open HereditaryAtomicity.CharP HereditaryAtomicity.CharP.Cofinal

/-- Absorb the unit in an atomic factorization into one factor and index all
occurrences, including repeated irreducibles, by a finite initial segment. -/
theorem exists_fin_prod_irreducible_of_nonunit {S : Type*} [CommRing S] [IsDomain S]
    (hS : Factorization.IsAtomicDomain S) (a : S) (ha : a ≠ 0) (hnu : ¬ IsUnit a) :
    ∃ n, ∃ u : Fin n → S, (∀ i, Irreducible (u i)) ∧ ∏ i, u i = a := by
  classical
  obtain ⟨s, hi, v, hv⟩ := hS a ha
  have hs : s ≠ 0 := fun h => hnu (by simp [← hv, h])
  obtain ⟨f, hf⟩ := Multiset.exists_mem_of_ne_zero hs
  let t := (f * v : S) ::ₘ s.erase f
  have ht (y : S) (hy : y ∈ t) : Irreducible y := by
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact Associated.irreducible ⟨v, rfl⟩ (hi f hf)
    · exact hi y (Multiset.mem_of_mem_erase hy)
  have htprod : t.prod = a := by
    rw [← hv, Multiset.prod_cons, mul_comm f, mul_assoc, Multiset.prod_erase hf, mul_comm]
  refine ⟨t.toList.length, fun i => t.toList[i.val], ?_, ?_⟩
  · intro i
    exact ht _ (Multiset.mem_toList.mp (List.getElem_mem _))
  · simpa only [Fin.prod_univ_getElem, Multiset.prod_toList] using htprod

variable {k K ι : Type*} [CommRing k] [Field K] [Algebra k K]

private theorem derivation_prod_eq_zero (δ : Derivation k K K) (u : ι → K)
    (s : Finset ι) (h : ∀ i ∈ s, δ (u i) = 0) : δ (∏ i ∈ s, u i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Derivation.leibniz, h i (Finset.mem_insert_self ..),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)), smul_zero, smul_zero, add_zero]

/-- If the product is an Euler eigenvector of eigenvalue one and every other
factor is constant for the derivation, the remaining factor is an eigenvector
with the same eigenvalue. -/
private theorem derivation_eq_self_of_other_factors_constant [Fintype ι] (δ : Derivation k K K)
    (u : ι → K) (hprod_ne : (∏ i, u i) ≠ 0) (hEuler : δ (∏ i, u i) = ∏ i, u i)
    (i : ι) (h : ∀ j, j ≠ i → δ (u j) = 0) : δ (u i) = u i := by
  classical
  let s := Finset.univ.erase i
  have hsplit : u i * ∏ j ∈ s, u j = ∏ j, u j := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have hrest : (∏ j ∈ s, u j) ≠ 0 := (mul_ne_zero_iff.mp (hsplit ▸ hprod_ne)).2
  have hconst := derivation_prod_eq_zero δ u s (fun j hj => h j (Finset.mem_erase.mp hj).1)
  rw [← hsplit, Derivation.leibniz, hconst, smul_zero, zero_add, smul_eq_mul, mul_comm (u i)] at hEuler
  exact mul_left_cancel₀ hrest hEuler

/-- Under the hypotheses of the logarithmic product estimate, blocking an eigenvector of
eigenvalue one at every factor forces two distinct occurrences with nonzero
derivatives. -/
private theorem exists_pair_derivation_ne_zero [Fintype ι] (δ : Derivation k K K) (u : ι → K)
    (hprod_ne : (∏ i, u i) ≠ 0) (hEuler : δ (∏ i, u i) = ∏ i, u i)
    (hno : ∀ i, δ (u i) ≠ u i) :
    ∃ i j, i ≠ j ∧ δ (u i) ≠ 0 ∧ δ (u j) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, δ (u i) ≠ 0 := by
    by_contra! h
    exact hprod_ne (hEuler.symm.trans (derivation_prod_eq_zero δ u _ (fun j _ => h j)))
  obtain ⟨j, hj, hδj⟩ : ∃ j, j ≠ i ∧ δ (u j) ≠ 0 := by
    by_contra! h
    exact hno i (derivation_eq_self_of_other_factors_constant δ u hprod_ne hEuler i h)
  exact ⟨i, j, Ne.symm hj, hi, hδj⟩

/-- Arithmetic in the PRODUCT test ring. Removing the two chosen occurrences
in the factorization leaves the cofactor supplying the witness in the source. -/
private theorem logDerivative_pair_factor_arithmetic {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    (e : D →+* K) (he : Function.Injective e)
    {n p : ℕ} (hp : 0 < p) (u : Fin n → D) (i j : Fin n) (hij : i ≠ j)
    (d a yi yj ri rj : D) (hd : d ≠ 0) (ha : a ≠ 0)
    (hprod : ∏ k, u k = d * a ^ (3 * p)) (vi vj : K)
    (hi : vi = e (d * a ^ (2 * p) * yi ^ p * ri))
    (hj : vj = e (d * a ^ (2 * p) * yj ^ p * rj)) :
    u i ∣ d * a ^ (3 * p) ∧ u j ∣ d * a ^ (3 * p) ∧
      ∃ w : D, (vi / e (u i)) * (vj / e (u j)) = e a * e w := by
  classical
  have dvd_top (k : Fin n) : u k ∣ d * a ^ (3 * p) := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem u (Finset.mem_univ k)
  refine ⟨dvd_top i, dvd_top j, ?_⟩
  let rest := ∏ k ∈ (Finset.univ.erase i).erase j, u k
  have hrest : (u i * u j) * rest = d * a ^ (3 * p) := by
    rw [mul_assoc]
    dsimp [rest]
    rw [Finset.mul_prod_erase _ u (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.mul_prod_erase _ u (Finset.mem_univ i), hprod]
  have hden : (u i * u j : D) ≠ 0 := by
    intro h
    exact mul_ne_zero hd (pow_ne_zero _ ha) (hrest.symm.trans (by rw [h, zero_mul]))
  have hexp : a ^ (2 * p) * a ^ (2 * p) = a ^ p * a ^ (3 * p) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hpred : a * a ^ (p - 1) = a ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp]
  let w := d * a ^ (p - 1) * yi ^ p * yj ^ p * ri * rj * rest
  have hw : (d * a ^ (2 * p) * yi ^ p * ri) * (d * a ^ (2 * p) * yj ^ p * rj) =
      a * w * (u i * u j) := by
    calc
      _ = d * yi ^ p * yj ^ p * ri * rj * (d * (a ^ (2 * p) * a ^ (2 * p))) := by ring
      _ = d * yi ^ p * yj ^ p * ri * rj * (a ^ p * (d * a ^ (3 * p))) := by rw [hexp]; ring
      _ = _ := by rw [← hrest, ← hpred]; dsimp [w]; ring
  refine ⟨w, ?_⟩
  rw [div_mul_div_comm]
  have hdenK : e (u i) * e (u j) ≠ 0 := by
    rwa [← map_mul, ← map_zero e, he.ne_iff]
  apply (div_eq_iff hdenK).mpr
  rw [hi, hj]
  simpa only [map_mul, map_pow] using congrArg e hw

/-- A recurrence with integral ratios provides a common divisor endpoint
for any two terms of the sequence. -/
private theorem sourceChain_directed_dvd {D : Type*} [CommMonoid D] (y b : ℕ → D)
    (hyb : ∀ n, y n = y (n + 1) * b n) :
    ∀ i j, ∃ k, y k ∣ y i ∧ y k ∣ y j := by
  have hdiv {i j : ℕ} (hij : i ≤ j) : y j ∣ y i := by
    induction j, hij using Nat.le_induction with
    | base => exact dvd_refl _
    | succ n _ ih => exact dvd_trans ⟨b n, hyb n⟩ ih
  intro i j
  exact ⟨max i j, hdiv (le_max_left ..), hdiv (le_max_right ..)⟩

variable (D : Type*) [CommRing D] [IsDomain D] (p : ℕ) [Fact p.Prime] [CharP D p]

local instance : CharP (FractionRing D) p := IsFractionRing.charP_of_isFractionRing D p

/-- An atom of the directed test ring cannot have logarithmic derivative one:
an eigenvector splits off the next nonunit ratio power, leaving a multiple of
the original top in the same source ring. -/
private theorem unionDerivation_ne_self_of_irreducible (d : D) (y b : ℕ → D)
    (hb : ∀ n, ¬ IsUnit (b n)) (hyb : ∀ n, y n = y (n+1) * b n)
    (hd : algebraMap D (FractionRing D) d ∉ pthPowers (FractionRing D) p)
    (hdir : ∀ i j, ∃ k, y k ∣ y i ∧ y k ∣ y j)
    (u : sourceRing D p d ((y 0)^2) y) (hu : Irreducible u) :
    unionDerivation D p d ((y 0)^2) y hdir hd u ≠
      algebraMap (sourceRing D p d ((y 0)^2) y) (FractionRing D) u := by
  intro hfix
  let S := sourceRing D p d ((y 0)^2) y
  let T (n : ℕ) := generator D p d ((y 0)^2) (y n)
  obtain ⟨i, hi⟩ := (mem_sourceRing D p d ((y 0)^2) y hdir).mp u.property
  obtain ⟨r, hr, hδ⟩ := unionDerivation_stage D p d ((y 0)^2) y hdir hd i hi
  have heq : (u : D) = T i * r :=
    IsFractionRing.injective D (FractionRing D) (hfix.symm.trans hδ)
  let B : S := ⟨b i ^ p,
    coefficient_mem_sourceRing D p d ((y 0)^2) y (pow_mem_coefficientRing D p (b i))⟩
  let v : S := ⟨T (i + 1) * r, S.mul_mem (generator_mem_sourceRing D p d ((y 0)^2) y _)
    (stage_le_sourceRing D p d ((y 0)^2) y i hr)⟩
  have hrecur : T i = b i ^ p * T (i + 1) := by
    change d * (y 0 ^ 2)^p * y i ^ p = b i^p * (d * (y 0 ^ 2)^p * y (i+1)^p)
    conv_lhs => rw [hyb i, mul_pow]
    ring
  have hsplit : u = B * v := by
    apply Subtype.ext
    change (u : D) = b i ^ p * (T (i + 1) * r)
    rw [heq, hrecur, mul_assoc]
  rcases hu.isUnit_or_isUnit hsplit with hB | hv
  · exact hb i ((isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp (hB.map S.subtype))
  · have hvD := hv.map S.subtype
    change IsUnit (d * (y 0 ^ 2)^p * y (i + 1)^p * r) at hvD
    have hy0 : IsUnit (y 0) := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
      ((isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
        (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hvD))))
    rw [hyb 0] at hy0
    exact hb 0 (isUnit_of_mul_isUnit_right hy0)

/-- The logarithmic product estimate with q = p. Two factors of the top have nonzero
logarithmic derivatives whose product belongs to the specified principal
ideal of the actual domain. -/
theorem exists_logDerivative_pair_of_strictSource
    (hHA : Factorization.IsHereditarilyAtomic D) (d : D)
    (hd : algebraMap D (FractionRing D) d ∉ pthPowers (FractionRing D) p)
    (y b : ℕ → D) (hy : ∀ n, y n ≠ 0) (hb : ∀ n, ¬ IsUnit (b n))
    (hyb : ∀ n, y n = y (n + 1) * b n) :
    let K := FractionRing D
    let j := algebraMap D K
    let L := coordinateField K p (j d)
    let δ := eulerDerivation K p (j d) hd
    ∃ u v : D, u ∣ d * y 0 ^ (3 * p) ∧ v ∣ d * y 0 ^ (3 * p) ∧
      ∃ (hu : j u ∈ L) (hv : j v ∈ L),
        let lu := ((δ ⟨j u, hu⟩ : L) : K) / j u
        let lv := ((δ ⟨j v, hv⟩ : L) : K) / j v
        lu ≠ 0 ∧ lv ≠ 0 ∧ ∃ w : D, lu * lv = j (y 0) * j w := by
  classical
  dsimp only
  let K := FractionRing D
  let j := algebraMap D K
  let L := coordinateField K p (j d)
  let δ := eulerDerivation K p (j d) hd
  let m := y 0 ^ 2
  let S := sourceRing D p d m y
  let z : S := ⟨generator D p d m (y 0), generator_mem_sourceRing D p d m y 0⟩
  have hdir := sourceChain_directed_dvd y b hyb
  let η := coordinateLift K p S (j d) (sourceRing_mem_coordinateField D p d m y hdir)
  let δS := unionDerivation D p d m y hdir hd
  have hzval : (z : D) = d * y 0 ^ (3 * p) := by
    change d * (y 0 ^ 2) ^ p * y 0 ^ p = _
    rw [← pow_mul, mul_assoc, ← pow_add]
    congr 2
    omega
  have hd0 : d ≠ 0 := fun h => hd (by rw [h, map_zero]; exact (pthPowers K p).zero_mem)
  have hz : z ≠ 0 := fun h => mul_ne_zero hd0 (pow_ne_zero _ (hy 0))
    (hzval.symm.trans (congrArg Subtype.val h))
  have hnu : ¬ IsUnit z := by
    intro h
    have hs : b 0 ∣ (z : D) := by
      rw [hzval]
      apply dvd_mul_of_dvd_right
      apply dvd_trans ⟨y 1, (hyb 0).trans (mul_comm ..)⟩
      exact dvd_pow_self _ (Nat.mul_ne_zero (by decide) (Fact.out : p.Prime).ne_zero)
    exact hb 0 (isUnit_of_dvd_unit hs (h.map S.subtype))
  obtain ⟨n, u, hirr, hprod⟩ := exists_fin_prod_irreducible_of_nonunit (hHA S) z hz hnu
  have hprod' : (∏ i, η (u i)) = η z := (map_prod η _ _).symm.trans (congrArg η hprod)
  have heta : Function.Injective η := fun u v h =>
    Subtype.ext (IsFractionRing.injective D K (congrArg Subtype.val h))
  have hgen : δ (η z) = η z := Subtype.ext (unionDerivation_generator D p d m y hdir hd 0)
  have hno (i : Fin n) : δ (η (u i)) ≠ η (u i) := fun h =>
    unionDerivation_ne_self_of_irreducible D p d y b hb hyb hd hdir (u i) (hirr i)
      (congrArg Subtype.val h)
  obtain ⟨i, l, hil, hi, hl⟩ := exists_pair_derivation_ne_zero δ
    (fun i => η (u i)) (by rw [hprod']; exact (map_ne_zero_iff _ heta).mpr hz)
    (by rw [hprod']; exact hgen) hno
  have hst (v : S) : ∃ i : ℕ, ∃ r : D, δS v =
      j (d * y 0 ^ (2 * p) * y i ^ p * r) := by
    obtain ⟨i, hi⟩ := (mem_sourceRing D p d m y hdir).mp v.2
    obtain ⟨r, hr⟩ := unionDerivation_stage_element D p d m y hdir hd i v hi
    exact ⟨i, r, by simpa only [generator, m, pow_mul] using hr⟩
  obtain ⟨ni, ri, hdi⟩ := hst (u i)
  obtain ⟨nl, rl, hdl⟩ := hst (u l)
  have hprodD : (∏ i, (u i : D)) = d * y 0 ^ (3 * p) :=
    (map_prod S.subtype _ _).symm.trans ((congrArg Subtype.val hprod).trans hzval)
  obtain ⟨hdivi, hdivl, w, hw⟩ := logDerivative_pair_factor_arithmetic
    j (IsFractionRing.injective D K) (Fact.out : p.Prime).pos
    (fun i => (u i : D)) i l hil d (y 0) (y ni) (y nl) ri rl hd0 (hy 0) hprodD
    (δS (u i)) (δS (u l)) hdi hdl
  refine ⟨u i, u l, hdivi, hdivl, (η (u i)).property, (η (u l)).property, ?_, ?_, w, hw⟩
  · exact div_ne_zero (fun h => hi (Subtype.ext h)) ((map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr
      (fun h => (hirr i).ne_zero (Subtype.ext h)))
  · exact div_ne_zero (fun h => hl (Subtype.ext h)) ((map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr
      (fun h => (hirr l).ne_zero (Subtype.ext h)))

end HereditaryAtomicity.AffinePerfection

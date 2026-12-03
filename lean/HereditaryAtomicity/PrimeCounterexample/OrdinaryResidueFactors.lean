import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibres
import HereditaryAtomicity.PrimeCounterexample.OrdinaryDivisor
import HereditaryAtomicity.CharTwoCounterexample.AffineDivisorDegree
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Closed points of the ordinary fibre

On the open chart where the ratio is nonzero it generates each residue field,
since the other coordinate is the old endpoint divided by the ratio. On the
closed chart the endpoint is a generator and the ratio vanishes. Distinct
points on either chart have distinct minimal polynomials.
-/

namespace HereditaryAtomicity.PrimeCounterexample.OrdinaryResidueFactors

open Polynomial IsDedekindDomain CharTwoCounterexample.SmallDivisorDescent
open scoped Polynomial

noncomputable section
variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [Algebra A B]
    [Module.Finite A B]

/-- The canonical inclusion of residue fields for the indicated prime over P. -/
abbrev residueExtension (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) :
    Algebra P.asIdeal.ResidueField Q.val.ResidueField :=
  (Ideal.ResidueField.map P.asIdeal Q.val (algebraMap A B) (Q.val.over_def P.asIdeal)).toAlgebra

local instance (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) :
    Algebra P.asIdeal.ResidueField Q.val.ResidueField := residueExtension P Q

/-- The actual minimal polynomial of a coordinate in a residue extension. -/
def residuePolynomial (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) (t : B) :
    P.asIdeal.ResidueField[X] := minpoly _ (algebraMap B Q.val.ResidueField t)

omit [IsDedekindDomain A] [Module.Finite A B] in
private theorem residue_old (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) (a : A) :
    algebraMap B Q.val.ResidueField (algebraMap A B a) =
      algebraMap P.asIdeal.ResidueField Q.val.ResidueField (algebraMap A P.asIdeal.ResidueField a) :=
  (Ideal.ResidueField.map_algebraMap _ _ _ _ a).symm

omit [IsDedekindDomain A] [Module.Finite A B] in
private theorem degree_eq (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) :
    Q.val.inertiaDeg A = Module.finrank P.asIdeal.ResidueField Q.val.ResidueField :=
  by
    let : Algebra A Q.val.ResidueField := ((algebraMap B Q.val.ResidueField).comp (algebraMap A B)).toAlgebra
    let : IsScalarTower A B Q.val.ResidueField := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let : IsScalarTower A P.asIdeal.ResidueField Q.val.ResidueField :=
      IsScalarTower.of_algebraMap_eq (fun a => residue_old P Q a)
    exact Ideal.inertiaDeg_eq_of_isFractionRing P.asIdeal Q.val P.asIdeal.ResidueField Q.val.ResidueField

omit [IsDedekindDomain A] in
private theorem finite_residue (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) :
    Module.Finite P.asIdeal.ResidueField Q.val.ResidueField :=
  Module.finite_of_finrank_pos ((degree_eq P Q) ▸ Ideal.inertiaDeg_pos Q.val A)

omit [IsDedekindDomain A] in
theorem residuePolynomial_monic (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) (t : B) :
    (residuePolynomial P Q t).Monic := by
  let := finite_residue P Q
  exact minpoly.monic (IsIntegral.of_finite _ _)

omit [IsDedekindDomain A] in
theorem residuePolynomial_irreducible (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) (t : B) :
    Irreducible (residuePolynomial P Q t) := by
  let := finite_residue P Q
  exact minpoly.irreducible (IsIntegral.of_finite _ _)

omit [IsDedekindDomain A] [Module.Finite A B] in
theorem residuePolynomial_dvd (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) (t : B)
    {p : P.asIdeal.ResidueField[X]} (h : aeval (algebraMap B Q.val.ResidueField t) p = 0) :
    residuePolynomial P Q t ∣ p := minpoly.dvd _ _ h

private theorem coordinate_generates (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B)
    (t other : B) (hgen : Algebra.adjoin A ({t, other} : Set B) = ⊤)
    (num den : P.asIdeal.ResidueField[X])
    (hother : algebraMap B Q.val.ResidueField other =
      aeval (algebraMap B Q.val.ResidueField t) num /
      aeval (algebraMap B Q.val.ResidueField t) den) :
    Algebra.adjoin P.asIdeal.ResidueField {algebraMap B Q.val.ResidueField t} = ⊤ := by
  let := finite_residue P Q
  let r := algebraMap B Q.val.ResidueField
  let S := Algebra.adjoin P.asIdeal.ResidueField {r t}
  have ht : r t ∈ S := Algebra.subset_adjoin (by simp)
  have hpol (p : P.asIdeal.ResidueField[X]) : aeval (r t) p ∈ S :=
    p.aeval_mem_adjoin_singleton _ _
  have ho : r other ∈ S := by
    rw [show r other = _ from hother, div_eq_mul_inv]
    exact S.mul_mem (hpol num) ((IsIntegral.of_finite _ _).inv_mem (hpol den))
  apply top_unique
  intro z _
  obtain ⟨z, rfl⟩ := Q.val.algebraMap_residueField_surjective z
  have hz : z ∈ Algebra.adjoin A ({t, other} : Set B) := hgen ▸ trivial
  apply Algebra.adjoin_induction (p := fun b _ => r b ∈ S) _ _ _ _ hz
  · intro b hb
    rcases hb with rfl | hb
    · exact ht
    · obtain rfl := Set.mem_singleton_iff.mp hb
      exact ho
  · intro a
    change algebraMap B _ (algebraMap A B a) ∈ S
    rw [residue_old P Q]
    exact S.algebraMap_mem _
  · intro x y _ _ hx hy
    exact (r.map_add x y) ▸ S.add_mem hx hy
  · intro x y _ _ hx hy
    exact (r.map_mul x y) ▸ S.mul_mem hx hy

/-- On a chart where the other generator is a fixed rational function of
the selected coordinate, its minimal-polynomial degree is the residue degree
and the minimal polynomial determines the closed point. -/
theorem chart_factors (P : HeightOneSpectrum A) (s : Finset (P.asIdeal.primesOver B))
    (t other : B) (hgen : Algebra.adjoin A ({t, other} : Set B) = ⊤)
    (num den : P.asIdeal.ResidueField[X])
    (hother : ∀ Q ∈ s, algebraMap B Q.val.ResidueField other =
      aeval (algebraMap B Q.val.ResidueField t) num /
      aeval (algebraMap B Q.val.ResidueField t) den) :
    (∀ Q ∈ s, (residuePolynomial P Q t).natDegree = Q.val.inertiaDeg A) ∧
      Set.InjOn (fun Q => residuePolynomial P Q t) s := by
  classical
  let r (Q : P.asIdeal.primesOver B) := algebraMap B Q.val.ResidueField
  let basis (Q : P.asIdeal.primesOver B) (hQ : Q ∈ s) : PowerBasis P.asIdeal.ResidueField Q.val.ResidueField :=
    let := finite_residue P Q
    PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite _ _) (coordinate_generates P Q t other hgen num den (hother Q hQ))
  have hdeg (Q) (hQ : Q ∈ s) : (residuePolynomial P Q t).natDegree = Q.val.inertiaDeg A :=
    (show (basis Q hQ).dim = _ from PowerBasis.ofAdjoinEqTop_dim _ _).symm.trans
      ((basis Q hQ).finrank.symm.trans (degree_eq P Q).symm)
  refine ⟨hdeg, ?_⟩
  intro Q hQ T hT heq
  let σ := (basis Q hQ).equivOfMinpoly (basis T hT) heq
  have hσt : σ (r Q t) = r T t := PowerBasis.equivOfMinpoly_gen ..
  have hσo : σ (r Q other) = r T other := by
    rw [show r Q other = _ from hother Q hQ, show r T other = _ from hother T hT, map_div₀]
    simp only [← aeval_algHom_apply]
    change aeval (σ (r Q t)) num / aeval (σ (r Q t)) den = _
    rw [hσt]
  have hσ (b : B) : σ (r Q b) = r T b := by
    have hb : b ∈ Algebra.adjoin A ({t, other} : Set B) := hgen ▸ trivial
    apply Algebra.adjoin_induction (p := fun b _ => σ (r Q b) = r T b) _ _ _ _ hb
    · intro z hz
      rcases hz with rfl | hz
      · exact hσt
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact hσo
    · intro a
      simp only [r, residue_old P, AlgEquiv.commutes]
    · intro a b _ _ ha hb
      simp only [map_add, ha, hb]
    · intro a b _ _ ha hb
      simp only [map_mul, ha, hb]
  apply Subtype.ext
  ext b
  rw [← Ideal.algebraMap_residueField_eq_zero, ← Ideal.algebraMap_residueField_eq_zero]
  change r Q b = 0 ↔ r T b = 0
  rw [← hσ b]
  exact (map_eq_zero σ).symm

/-- At nonzero-ratio points the free coordinate is the ratio; its residue
degree budgets the zeros of any nonzero reduced polynomial. -/
theorem nonzero_sheet_degree_le (P : HeightOneSpectrum A) (s : Finset (P.asIdeal.primesOver B))
    (x y : B) (e : A) (hgen : Algebra.adjoin A ({x, y} : Set B) = ⊤)
    (hxy : x*y = algebraMap A B e)
    (hne : ∀ Q ∈ s, algebraMap B Q.val.ResidueField y ≠ 0)
    (q : P.asIdeal.ResidueField[X]) (hq : q ≠ 0)
    (hroot : ∀ Q ∈ s, aeval (algebraMap B Q.val.ResidueField y) q = 0) :
    ∑ Q ∈ s, Q.val.inertiaDeg A ≤ q.natDegree := by
  obtain ⟨hdeg, hinj⟩ := chart_factors P s y x (Set.pair_comm x y ▸ hgen)
    (C (algebraMap A P.asIdeal.ResidueField e)) X (fun Q hQ => by
      rw [aeval_C, aeval_X, ← residue_old]
      exact (eq_div_iff (hne Q hQ)).mpr (by rw [← map_mul, hxy]))
  calc
    _ = ∑ Q ∈ s, (residuePolynomial P Q y).natDegree :=
      Finset.sum_congr rfl fun Q hQ => (hdeg Q hQ).symm
    _ ≤ _ := sum_natDegree_le_of_distinct_monic_irreducible_dvd s _ hq
      (fun Q _ => residuePolynomial_monic P Q y) (fun Q _ => residuePolynomial_irreducible P Q y)
      hinj (fun Q hQ => residuePolynomial_dvd P Q y (hroot Q hQ))

/-- On the ratio-zero chart, x satisfies a single monic degree-m equation.
Consequently the sum of its sheet degrees is at most m. -/
theorem zero_sheet_degree_le (P : HeightOneSpectrum A) (s : Finset (P.asIdeal.primesOver B))
    (x y : B) (w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hgen : Algebra.adjoin A ({x, y} : Set B) = ⊤)
    (hrel : x^m + y^n + aeval y F = algebraMap A B w)
    (hzero : ∀ Q ∈ s, algebraMap B Q.val.ResidueField y = 0) :
    ∑ Q ∈ s, Q.val.inertiaDeg A ≤ m := by
  obtain ⟨hdeg, hinj⟩ := chart_factors P s x y hgen 0 1 (fun Q hQ => by simp [hzero Q hQ])
  let q : P.asIdeal.ResidueField[X] := X^m - C (algebraMap A _ (w - F.coeff 0))
  have hd : q.natDegree = m := natDegree_X_pow_sub_C
  have hq : q ≠ 0 := fun he => hm.ne' (by simpa [he] using hd.symm)
  have hroot (Q) (hQ : Q ∈ s) : aeval (algebraMap B Q.val.ResidueField x) q = 0 := by
    let r := algebraMap B Q.val.ResidueField
    have h := congrArg r hrel
    have hv : r (aeval y F) = r (algebraMap A B (F.coeff 0)) := by
      change r (F.eval₂ (algebraMap A B) y) = _
      rw [hom_eval₂, show r y = 0 from hzero Q hQ, eval₂_at_zero]
      rfl
    simp only [map_add, map_pow, hv, show r y = 0 from hzero Q hQ, zero_pow hn.ne',
      add_zero] at h
    simp only [q, map_sub, map_pow, aeval_X, aeval_C, ← residue_old P Q]
    change r x ^ m - (r (algebraMap A B w) - r (algebraMap A B (F.coeff 0))) = 0
    rw [← h]
    ring
  calc
    _ = ∑ Q ∈ s, (residuePolynomial P Q x).natDegree :=
      Finset.sum_congr rfl fun Q hQ => (hdeg Q hQ).symm
    _ ≤ q.natDegree := sum_natDegree_le_of_distinct_monic_irreducible_dvd s _ hq
      (fun Q _ => residuePolynomial_monic P Q x) (fun Q _ => residuePolynomial_irreducible P Q x)
      hinj (fun Q hQ => residuePolynomial_dvd P Q x (hroot Q hQ))
    _ = m := hd

end
end HereditaryAtomicity.PrimeCounterexample.OrdinaryResidueFactors

import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeneric
import HereditaryAtomicity.PrimeCounterexample.OrdinaryResidueFactors

/-! # Sheet degrees for the protected invertible-ideal chart

The generic ratio polynomial uses the global coefficient H^q. At an old
endpoint zero, the nonzero ratio instead satisfies a polynomial of degree n.
On the complementary axis, each new endpoint satisfies the degree-m equation
with constant (w − F(0))/v, where v is the unit coefficient of x^m.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees

open Polynomial IsDedekindDomain OrdinaryPresentation OrdinaryResidueFactors IdealEndpointGluing
open scoped Polynomial

noncomputable section

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- The protected ratio polynomial on the active component. -/
def protectedPolynomial (e H w : k) (F : k[X]) (m n q : ℕ) : k[X] := by
  classical
  exact if e = 0 then endpointZeroPolynomial w F n else eliminant H w F m n q

theorem protectedPolynomial_degree [DecidableEq k] (e H w : k) (F : k[X]) {m n q : ℕ}
    (hF : F.natDegree < n) :
    (protectedPolynomial e H w F m n q).natDegree = if e = 0 then n else m+n := by
  classical
  by_cases he : e = 0
  · simpa [protectedPolynomial, he] using (endpointZeroPolynomial_isMonicOfDegree w F hF).natDegree_eq
  · simpa [protectedPolynomial, he] using degree_eliminant H w F (m := m) (q := q) hF

/-- Irreducibility of the prescribed residue polynomial identifies it with
the actual minimal polynomial on every nonzero-ratio sheet. -/
theorem minpoly_nonzero_ratio (v e H w : k) (F : k[X]) {m n q : ℕ}
    (x y : L) (hy : y ≠ 0) (hm : 0 < m) (hF : F.natDegree < n)
    (hpower : v * e^m = H^q) (hxy : x*y = algebraMap k L e)
    (hrel : algebraMap k L v*x^m + y^n + aeval y F = algebraMap k L w)
    (hirr : Irreducible (protectedPolynomial e H w F m n q)) :
    minpoly k y = protectedPolynomial e H w F m n q := by
  classical
  apply (minpoly.eq_of_irreducible_of_monic hirr ?_ ?_).symm
  · by_cases he : e = 0
    · have hx : x = 0 := (mul_eq_zero.mp (hxy.trans (he ▸ map_zero _))).resolve_right hy
      simp only [protectedPolynomial, ite_eq_left he, endpointZeroPolynomial, map_add, map_pow,
        aeval_X, map_sub, aeval_C]
      simp only [hx, zero_pow hm.ne', mul_zero, zero_add] at hrel
      linear_combination hrel
    · simp only [protectedPolynomial, ite_eq_right he, eliminant, map_add, map_sub, map_mul,
        map_pow, aeval_X, aeval_C, pow_add, ← hpower, map_mul, map_pow, ← hxy, mul_pow]
      linear_combination y^m * hrel
  · by_cases he : e = 0
    · simpa only [protectedPolynomial, ite_eq_left he] using endpointZeroPolynomial_monic w F hF
    · simpa only [protectedPolynomial, ite_eq_right he] using monic_eliminant H w F hF

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [Algebra A B]
  [Module.Finite A B]

local instance (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) :
    Algebra P.asIdeal.ResidueField Q.val.ResidueField := residueExtension P Q

omit [IsDedekindDomain A] [Module.Finite A B] in
private theorem residue_old (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) (a : A) :
    algebraMap B Q.val.ResidueField (algebraMap A B a) =
      algebraMap P.asIdeal.ResidueField Q.val.ResidueField (algebraMap A P.asIdeal.ResidueField a) :=
  (Ideal.ResidueField.map_algebraMap _ _ _ _ a).symm

omit [IsDedekindDomain A] [Module.Finite A B] in
private theorem residue_relation (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B)
    (v w : A) (F : A[X]) {m n : ℕ} (x y : B)
    (hrel : algebraMap A B v * x^m + y^n + aeval y F = algebraMap A B w) :
    let s := algebraMap A P.asIdeal.ResidueField
    let i := algebraMap P.asIdeal.ResidueField Q.val.ResidueField
    let r := algebraMap B Q.val.ResidueField
    i (s v) * (r x)^m + (r y)^n + aeval (r y) (F.map s) = i (s w) := by
  let s := algebraMap A P.asIdeal.ResidueField
  let i := algebraMap P.asIdeal.ResidueField Q.val.ResidueField
  let r := algebraMap B Q.val.ResidueField
  have hc : i.comp s = r.comp (algebraMap A B) := RingHom.ext fun a => (residue_old P Q a).symm
  have hv : r (algebraMap A B v) = i (s v) := residue_old P Q v
  have hw : r (algebraMap A B w) = i (s w) := residue_old P Q w
  simpa only [map_add, map_mul, map_pow, map_aeval_eq_aeval_map hc, hv, hw] using congrArg r hrel

omit [IsDedekindDomain A] [Module.Finite A B] in
/-- The nonzero-ratio degree is exactly n over the old endpoint and m+n
elsewhere. The polynomial is the one obtained from the two chart equations. -/
theorem nonzero_ratio_polynomial (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B)
    (v e H w : A) (F : A[X]) {m n q : ℕ} (x y : B)
    (hy : algebraMap B Q.val.ResidueField y ≠ 0) (hm : 0 < m) (hF : F.natDegree < n)
    (hpower : v * e^m = H^q) (hxy : x*y = algebraMap A B e)
    (hrel : algebraMap A B v*x^m + y^n + aeval y F = algebraMap A B w)
    (hirr : let s := algebraMap A P.asIdeal.ResidueField
      Irreducible (protectedPolynomial (s e) (s H) (s w) (F.map s) m n q)) :
    let s := algebraMap A P.asIdeal.ResidueField
    residuePolynomial P Q y = protectedPolynomial (s e) (s H) (s w) (F.map s) m n q := by
  let s := algebraMap A P.asIdeal.ResidueField
  let r := algebraMap B Q.val.ResidueField
  exact minpoly_nonzero_ratio (s v) _ _ _ _ (r x) (r y) hy hm (natDegree_map_le.trans_lt hF)
    (by simpa only [map_mul, map_pow] using congrArg s hpower)
    (by rw [← map_mul, hxy]; exact residue_old P Q e)
    (residue_relation P Q v w F x y hrel) hirr

/-- A single weighted degree-m polynomial bounds the full (residue-degree
weighted) zero sheet, even over an imperfect residue field. -/
theorem zero_sheet_inertia_le (P : HeightOneSpectrum A) (s : Finset (P.asIdeal.primesOver B))
    (v w : A) (F : A[X]) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hv : algebraMap A P.asIdeal.ResidueField v ≠ 0) (x y : B)
    (hgen : Algebra.adjoin A ({x,y} : Set B) = ⊤)
    (hrel : algebraMap A B v*x^m + y^n + aeval y F = algebraMap A B w)
    (hzero : ∀ Q ∈ s, algebraMap B Q.val.ResidueField y = 0) :
    ∑ Q ∈ s, Q.val.inertiaDeg A ≤ m := by
  let ρ := algebraMap A P.asIdeal.ResidueField
  let g : P.asIdeal.ResidueField[X] := X^m - C (ρ (w-F.coeff 0) / ρ v)
  have hd : g.natDegree = m := natDegree_X_pow_sub_C
  have hg : g ≠ 0 := fun h => hm.ne' (by simpa [h] using hd.symm)
  obtain ⟨hdeg, hinj⟩ := chart_factors P s x y hgen 0 1 (fun Q hQ => by simp [hzero Q hQ])
  have hroot (Q) (hQ : Q ∈ s) : aeval (algebraMap B Q.val.ResidueField x) g = 0 := by
    let r := algebraMap B Q.val.ResidueField
    let i := algebraMap P.asIdeal.ResidueField Q.val.ResidueField
    have h := residue_relation P Q v w F x y hrel
    change i (ρ v)*(r x)^m + (r y)^n + aeval (r y) (F.map ρ) = i (ρ w) at h
    have h0 : aeval (0 : Q.val.ResidueField) (F.map ρ) = i (ρ (F.coeff 0)) := by
      change (F.map ρ).eval₂ i 0 = _
      rw [eval₂_at_zero, Polynomial.coeff_map]
    rw [show r y = 0 from hzero Q hQ, zero_pow hn.ne', add_zero, h0] at h
    change aeval (r x) (X^m - C (ρ (w-F.coeff 0) / ρ v)) = 0
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, map_div₀,
      eq_div_iff ((map_ne_zero_iff i i.injective).mpr hv), map_sub, map_sub]
    linear_combination h
  calc
    _ = ∑ Q ∈ s, (residuePolynomial P Q x).natDegree :=
      Finset.sum_congr rfl fun Q hQ => (hdeg Q hQ).symm
    _ ≤ g.natDegree := sum_natDegree_le_of_distinct_monic_irreducible_dvd s _ hg
      (fun Q _ => residuePolynomial_monic P Q x) (fun Q _ => residuePolynomial_irreducible P Q x)
      hinj (fun Q hQ => residuePolynomial_dvd P Q x (hroot Q hQ))
    _ = m := hd

/-- The two sheet bounds entering the protected norm inequality are
consequences of the chart equations and irreducibility over its old residue
field. Only the residue of the chart coefficient needs to be nonzero. -/
theorem protected_sheet_degrees (P : HeightOneSpectrum A)
    (v e H w : A) (F : A[X]) {m n q : ℕ} (x y : B)
    (hm : 0 < m) (hF : F.natDegree < n) (hv : algebraMap A P.asIdeal.ResidueField v ≠ 0)
    (hgen : Algebra.adjoin A ({x,y} : Set B) = ⊤)
    (hpower : v * e^m = H^q) (hxy : x*y = algebraMap A B e)
    (hrel : algebraMap A B v*x^m + y^n + aeval y F = algebraMap A B w)
    (hirr : let ρ := algebraMap A P.asIdeal.ResidueField
      Irreducible (protectedPolynomial (ρ e) (ρ H) (ρ w) (F.map ρ) m n q)) :
    (∀ Q : P.asIdeal.primesOver B, algebraMap B Q.val.ResidueField y ≠ 0 →
      n ≤ (residuePolynomial P Q y).natDegree) ∧
    ∀ s : Finset (P.asIdeal.primesOver B),
      (∀ Q ∈ s, algebraMap B Q.val.ResidueField y = 0) →
        ∑ Q ∈ s, Q.val.inertiaDeg A ≤ m := by
  classical
  constructor
  · intro Q hy
    rw [nonzero_ratio_polynomial P Q v e H w F x y hy hm hF hpower hxy hrel hirr,
      protectedPolynomial_degree _ _ _ _ (natDegree_map_le.trans_lt hF)]
    split <;> omega
  · intro s
    exact zero_sheet_inertia_le P s v w F hm (Nat.zero_le _ |>.trans_lt hF) hv x y hgen hrel

end
end HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees

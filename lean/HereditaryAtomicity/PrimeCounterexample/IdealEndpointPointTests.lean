import HereditaryAtomicity.PrimeCounterexample.IdealEndpointResidueComparison
import HereditaryAtomicity.PrimeCounterexample.MixedTangentLineMap
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-! # Testing the marked divisor polynomial at a finite point

A point on a normal open subset of the divisor tests monic irreducibility
over its function field. Its branch must agree with that of the generic
point. Irreducibility over the finite residue field supplies separability
and excludes a zero constant on the endpoint-zero branch.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees

open Polynomial OrdinaryPresentation IdealEndpointGluing
open scoped Polynomial

private theorem constant_ne_of_irreducible {k : Type*} [Field k] {w : k} {F : k[X]} {n : ℕ}
    (hn : 1 < n) (hd : F.natDegree < n) (hi : Irreducible (endpointZeroPolynomial w F n)) :
    w - F.coeff 0 ≠ 0 := by
  intro h
  have hdiv : X ∣ endpointZeroPolynomial w F n := X_dvd_iff.mpr (by
    simp [endpointZeroPolynomial, coeff_X_pow, (Nat.zero_lt_of_lt hn).ne, sub_eq_zero.mp h])
  have ha := (irreducible_X.associated_of_dvd hi hdiv).symm.dvd
  have hle := natDegree_le_of_dvd ha X_ne_zero
  rw [(endpointZeroPolynomial_isMonicOfDegree w F hd).natDegree_eq, natDegree_X] at hle
  omega

/-- A finite point on a normal affine model of the divisor certifies all the
residue-field tests used by the local norm and radicality estimates. -/
theorem protected_tests_of_finite_point {D K L : Type*} [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] [Field K] [PerfectField K] [Field L] [Algebra D L] [IsFractionRing D L]
    (u : D →+* K) (H W : D) (F : D[X]) {m n q : ℕ} (hn : 1 < n) (hF : F.natDegree < n)
    (hm : (m : K) ≠ 0) (hbranch : u H = 0 → H = 0)
    (hi : Irreducible (protectedPolynomial (u H) (u H) (u W) (F.map u) m n q)) :
    let π := algebraMap D L
    let G := protectedPolynomial (π H) (π H) (π W) (F.map π) m n q
    (π H = 0 → π W - (F.map π).coeff 0 ≠ 0 ∧ (m : L) ≠ 0) ∧ Irreducible G ∧ G.Separable := by
  classical
  let π := algebraMap D L
  let f : D[X] := if H = 0 then endpointZeroPolynomial W F n else eliminant H W F m n q
  have hπ := IsFractionRing.injective D L
  have hmon : f.Monic := by
    by_cases h : H = 0
    · simpa [f,h] using endpointZeroPolynomial_monic W F hF
    · simpa [f,h] using monic_eliminant H W F (m := m) (q := q) hF
  have hu : f.map u = protectedPolynomial (u H) (u H) (u W) (F.map u) m n q := by
    by_cases h : H = 0
    · simp [f, protectedPolynomial, h, endpointZeroPolynomial]
    · simp [f, protectedPolynomial, h, mt hbranch h, eliminant]
  have hp : f.map π = protectedPolynomial (π H) (π H) (π W) (F.map π) m n q := by
    by_cases h : H = 0
    · simp [f, protectedPolynomial, h, endpointZeroPolynomial]
    · simp [f, protectedPolynomial, h, (map_ne_zero_iff π hπ).mpr h, eliminant]
  change (_ → _) ∧ Irreducible _ ∧ _
  rw [← hu] at hi
  rw [← hp]
  refine ⟨?_, (hmon.irreducible_iff_irreducible_map_fraction_map).mp
    (hmon.irreducible_of_irreducible_map u f hi),
    MixedTangentLineMap.separable_of_separable_specialization hmon u π hπ
      (PerfectField.separable_of_irreducible hi)⟩
  intro hz
  have hH : H = 0 := (map_eq_zero_iff _ hπ).mp hz
  have hi' : Irreducible (endpointZeroPolynomial (u W) (F.map u) n) := by
    simpa [f,hH,endpointZeroPolynomial] using hi
  have hcf := constant_ne_of_irreducible hn (natDegree_map_le.trans_lt hF) hi'
  constructor
  · rw [coeff_map, ← map_sub, map_ne_zero_iff _ hπ]
    exact fun h => hcf (by simp only [coeff_map, ← map_sub, h, map_zero])
  · rw [← map_natCast π m, map_ne_zero_iff _ hπ]
    exact fun h => hm (by rw [← map_natCast u m, h, map_zero])

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees

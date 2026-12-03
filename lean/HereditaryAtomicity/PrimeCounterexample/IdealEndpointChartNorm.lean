import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointProtectedChart
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointProtectedNorm

/-! # The protected norm bound in the actual local invertible-ideal chart

The global principal-power generator H detects whether the local generator
vanishes. Thus the polynomial and residue-field tests for the norm bound
are independent of the chosen trivialization.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open Polynomial IsDedekindDomain OrdinaryPresentation OrdinaryResidueFactors IdealEndpointFibreDegrees
open CharTwoCounterexample.SmallDivisorDescent
open scoped Polynomial TensorProduct WithZero

noncomputable section

variable {A B E : Type*} [CommRing A] [CommRing B] [Field E]
variable [Algebra A B] [Algebra A E] [Algebra B E] [IsScalarTower A B E]

/-- Finiteness of the actual chart follows from its two-generator
presentation over the chart base and the same global monic equation. -/
theorem finite_chart_of_eliminant [Nontrivial B] (J : Ideal A) {y : E} {σ : B}
    (hJ : J.map (algebraMap A B) = Ideal.span {σ}) (H W : A) (F : A[X]) {m n q ℓ : ℕ}
    (hy : y ≠ 0) (hm : 0 < m) (hmeq : m = ℓ*q) (hH : J^ℓ = Ideal.span {H})
    (hF : F.natDegree < n) (hgen : (eliminant H W F m n q).aeval y = 0) :
    Module.Finite B (Chart B J y) := by
  let I := J.map (algebraMap A B)
  have hi : I.map (algebraMap B B) = Ideal.span {σ} := by simpa [I] using hJ
  have hC : Chart B J y = extension I y := by
    rw [show Chart B J y = _ from adjoin_chart J y hJ, ← adjoin_chart I y hi, Algebra.adjoin_eq]
  rw [hC]
  have hp : I^ℓ = Ideal.span {algebraMap A B H} := by
    change (J.map (algebraMap A B))^ℓ = _
    rw [← Ideal.map_pow, hH, Ideal.map_span, Set.image_singleton]
  have hfg : I.FG := by
    change (J.map (algebraMap A B)).FG
    rw [hJ]
    exact Submodule.fg_span_singleton σ
  apply finite_extension I y hfg
    (algebraMap A B H) (algebraMap A B W) (F.map (algebraMap A B)) hm hmeq
    (natDegree_map_le.trans_lt hF) hy hp
  have he : eliminant (algebraMap A B H) (algebraMap A B W) (F.map (algebraMap A B)) m n q =
      (eliminant H W F m n q).map (algebraMap A B) := by simp [eliminant]
  rwa [he, aeval_map_algebraMap]

variable [IsDedekindDomain B] [IsLocalRing B]

set_option maxHeartbeats 800000 in
/-- Reducedness of the protected pullback, the full nonzero-sheet degree, and
the total zero-sheet degree hold for the chart cut out by the global
eliminant and the principal power of J. -/
theorem protected_chart_inputs (J : Ideal A) {y : E}
    [Module.Flat B (Chart B J y)] (P : HeightOneSpectrum B)
    (H W : A) (F : A[X]) {m n q ℓ : ℕ} (hy : y ≠ 0)
    (hm : 0 < m) (hmeq : m = ℓ*q) (hH : J^ℓ = Ideal.span {H})
    (hH0 : algebraMap A B H ≠ 0) (hF : F.natDegree < n)
    (hgen : (eliminant H W F m n q).aeval y = 0)
    (hzero : let f := (algebraMap B P.asIdeal.ResidueField).comp (algebraMap A B)
      f H = 0 → f W - (F.map f).coeff 0 ≠ 0 ∧ (m : P.asIdeal.ResidueField) ≠ 0)
    (harith : let f := (algebraMap B P.asIdeal.ResidueField).comp (algebraMap A B)
      let G := protectedPolynomial (f H) (f H) (f W) (F.map f) m n q
      Irreducible G ∧ G.Separable) :
    let C := Chart B J y
    let z := chartRatio (B := B) J y
    (P.asIdeal.map (algebraMap B C)).IsRadical ∧
      (∀ Q : P.asIdeal.primesOver C, algebraMap C Q.val.ResidueField z ≠ 0 →
        n ≤ (residuePolynomial P Q z).natDegree) ∧
      ∀ s : Finset (P.asIdeal.primesOver C), (∀ Q ∈ s, algebraMap C Q.val.ResidueField z = 0) →
        ∑ Q ∈ s, Q.val.inertiaDeg B ≤ m := by
  classical
  let k := P.asIdeal.ResidueField
  let ρ := algebraMap B k
  let f := ρ.comp (algebraMap A B)
  let C := Chart B J y
  have hℓ : 0 < ℓ := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hmeq
    omega
  obtain ⟨σ,hJ⟩ := exists_generator_of_principal_power J hℓ hH hH0
  let := finite_chart_of_eliminant J hJ H W F hy hm hmeq hH hF hgen
  obtain ⟨V,hV⟩ := exists_chart_unit J hJ hH
  have hv₀ : ρ (V : B) ≠ 0 := (V.isUnit.map ρ).ne_zero
  have hbranch : f H = 0 ↔ ρ σ = 0 := by
    change ρ (algebraMap A B H) = 0 ↔ _
    rw [hV, map_mul, map_pow]
    simp [hv₀, hℓ.ne']
  obtain ⟨hi, hs⟩ := harith
  change Irreducible (protectedPolynomial (f H) (f H) (f W) (F.map f) m n q) at hi
  change (protectedPolynomial (f H) (f H) (f W) (F.map f) m n q).Separable at hs
  have hI : Irreducible (protectedPolynomial (ρ σ) (ρ (algebraMap A B H))
      (ρ (algebraMap A B W)) ((F.map (algebraMap A B)).map ρ) m n q) := by
    rw [Polynomial.map_map]
    change Irreducible (protectedPolynomial (ρ σ) (f H) (f W) (F.map f) m n q)
    by_cases hz : ρ σ = 0
    · simpa only [protectedPolynomial, ite_eq_left hz, ite_eq_left (hbranch.mpr hz)] using hi
    · simpa only [protectedPolynomial, ite_eq_right hz,
        ite_eq_right (fun h => hz (hbranch.mp h))] using hi
  have hzero' (hz : ρ σ = 0) : f W - (F.map f).coeff 0 ≠ 0 ∧ (m : k) ≠ 0 ∧
      (endpointZeroPolynomial (f W) (F.map f) n).Separable := by
    have hh := hbranch.mpr hz
    obtain ⟨hc, hchar⟩ := hzero hh
    exact ⟨hc, hchar, by simpa only [protectedPolynomial, ite_eq_left hh] using hs⟩
  have hnz' (hz : ρ σ ≠ 0) : ((eliminant H W F m n q).map f).Separable := by
    have hh := fun h => hz (hbranch.mp h)
    have hp : (eliminant H W F m n q).map f = eliminant (f H) (f W) (F.map f) m n q := by
      simp [eliminant]
    rw [hp]
    simpa only [protectedPolynomial, ite_eq_right hh] using hs
  have hred : IsReduced (k ⊗[B] C) :=
    chart_fibre_isReduced k J hJ H W F hy hm hmeq hH hF hgen hzero' hnz'
  have hpow : (V : B)^q * σ^m = (algebraMap A B H)^q := by rw [hV, mul_pow, ← pow_mul, ← hmeq]
  obtain ⟨hxy,hrel⟩ := chart_coordinate_relations J hJ V H W F hy hmeq hV hgen
  refine ⟨IdealEndpointUnion.map_prime_isRadical_of_reduced_generic_fibre P.asIdeal, ?_⟩
  exact protected_sheet_degrees P ((V : B)^q) σ (algebraMap A B H) (algebraMap A B W)
    (F.map (algebraMap A B)) (chartEndpoint J y hJ) (chartRatio J y) hm
    (natDegree_map_le.trans_lt hF) (((V.isUnit.pow q).map ρ).ne_zero)
    (adjoin_chart_coordinates J y hJ) hpow hxy hrel hI

/-- The actual integral norm at a protected prime obeys the sharp mR
excess bound under the geometric coefficient-selection tests. -/
theorem protected_chart_intNorm_excess (J : Ideal A) {y : E}
    [IsDedekindDomain (Chart B J y)] [Module.Finite B (Chart B J y)] [Module.Free B (Chart B J y)]
    [FaithfulSMul B (Chart B J y)]
    [@Algebra.IsSeparable (FractionRing B) (FractionRing (Chart B J y)) _ _
      (FractionRing.liftAlgebra B (FractionRing (Chart B J y)))]
    (P : HeightOneSpectrum B) (H W : A) (F : A[X]) {m n q ℓ : ℕ} (hy : y ≠ 0)
    (hm : 0 < m) (hmeq : m = ℓ*q) (hH : J^ℓ = Ideal.span {H})
    (hH0 : algebraMap A B H ≠ 0) (hF : F.natDegree < n)
    (hgen : (eliminant H W F m n q).aeval y = 0)
    (hzero : let f := (algebraMap B P.asIdeal.ResidueField).comp (algebraMap A B)
      f H = 0 → f W - (F.map f).coeff 0 ≠ 0 ∧ (m : P.asIdeal.ResidueField) ≠ 0)
    (harith : let f := (algebraMap B P.asIdeal.ResidueField).comp (algebraMap A B)
      let G := protectedPolynomial (f H) (f H) (f W) (F.map f) m n q
      Irreducible G ∧ G.Separable)
    {d : B} (hd : d ≠ 0) (u : B[X]) (hu : u.natDegree < n) (hc : u.coeff 0 ≠ 0)
    (hdiv : aeval (chartRatio J y) u ∣ algebraMap B (Chart B J y) d) {R : ℕ} (hR : ord P d ≤ R) :
    let z := (aeval (chartRatio J y) u : Chart B J y)
    ∃ b : B, b ≠ 0 ∧ (∀ j, u.coeff j ≠ 0 → ord P b ≤ ord P (u.coeff j)) ∧
      0 ≤ ord P (Algebra.intNorm B (Chart B J y) z) - Module.finrank B (Chart B J y) * ord P b ∧
      ord P (Algebra.intNorm B (Chart B J y) z) - Module.finrank B (Chart B J y) * ord P b ≤
        m*(R : ℤ)*(ord P (u.coeff 0) - ord P b) := by
  obtain ⟨hrad, hnz, hz⟩ := protected_chart_inputs J P H W F hy hm hmeq hH hH0 hF hgen hzero harith
  exact IdealEndpointGap.protected_intNorm_excess P _ hrad hnz hz hd u hu hc hdiv hR

end
end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

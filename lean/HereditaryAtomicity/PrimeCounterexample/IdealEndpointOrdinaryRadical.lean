import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBalancedRadical
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointProtectedChart
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorPoint
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees

/-! # The pullback of the fixed marked ideal through an ordinary stage

The old pullback can have several intersecting components. Its nonzero
principal power makes every minimal prime a height-one point. Projectivity
of the actual extension and the ordinary residue tests on these components
therefore propagate radicality of the original ideal.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open AffinePerfection Polynomial IdealEndpointFibreDegrees
open scoped Polynomial nonZeroDivisors

variable {R A E : Type*} [CommRing R] [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field E] [Algebra A E]

/-- The minimal primes of an ideal with nonzero principal power are exactly
the minimal primes above its power generator, all of height one. -/
theorem minimal_prime_of_principal_power {I P : Ideal A} {r : ℕ} {t : A}
    (hr : r ≠ 0) (hp : I ^ r = Ideal.span {t}) (ht : t ≠ 0) (hP : P ∈ I.minimalPrimes) :
    P ∈ (Ideal.span {t}).minimalPrimes ∧ P.height = 1 := by
  have h : P ∈ (Ideal.span {t}).minimalPrimes := by
    rw [← hp, ← (I^r).radical_minimalPrimes, I.radical_pow hr, I.radical_minimalPrimes]
    exact hP
  exact ⟨h, le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ h)
    ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ht)).trans
      (Ideal.height_mono h.le))⟩

/-- An ordinary step preserves radicality of the original seed ideal.
Only primes containing its original power generator need residue protection;
the current power generator chooses which branch polynomial to test. -/
theorem ordinary_seed_pullback [Algebra R A] (I₀ : Ideal R) {t₀ : R} {r : ℕ} (hr : r ≠ 0)
    (hseed : I₀^r = Ideal.span {t₀}) (ht₀ : algebraMap R A t₀ ≠ 0)
    (hred : (I₀.map (algebraMap R A)).IsRadical) (J : Ideal A) {y : E}
    (hinj : Function.Injective (algebraMap A E)) {H W : A} {F : A[X]} {m n q ℓ : ℕ}
    (hm : 0 < m) (heq : m = ℓ*q) (hy : y ≠ 0) (hp : J^ℓ = Ideal.span {H})
    (hH : H ≠ 0) (hF : F.natDegree < n) (he : (eliminant H W F m n q).aeval y = 0)
    (hli : LinearIndependent A (fun i : Fin (m+n) => y^i.val))
    (hprotect : ∀ P : HeightOnePoint A, algebraMap R A t₀ ∈ P.val.asIdeal →
      let f := algebraMap A P.val.asIdeal.ResidueField
      (f H = 0 → f W - (F.map f).coeff 0 ≠ 0 ∧ (m : P.val.asIdeal.ResidueField) ≠ 0) ∧
        (protectedPolynomial (f H) (f H) (f W) (F.map f) m n q).Separable) :
    (I₀.map ((algebraMap A (extension J y)).comp (algebraMap R A))).IsRadical := by
  have hl : 0 < ℓ := Nat.pos_of_ne_zero fun h => hm.ne' (by simp [heq, h])
  have hunit : IsUnit (J : FractionalIdeal A⁰ (FractionRing A)) := by
    simpa using IdealEndpointUnion.invertible_map_of_principal_pow (RingHom.id A) J hl.ne' hH hp
  let : Module.Projective A (extension J y) := projective_extension J hunit hm heq hF hy hp he hli
  rw [← Ideal.map_map]
  apply IdealEndpointUnion.map_isRadical_of_projective_minimalPrimes _ hred
  intro P hP
  let : P.IsPrime := hP.isPrime
  have hpow : (I₀.map (algebraMap R A))^r = Ideal.span {algebraMap R A t₀} := by
    rw [← Ideal.map_pow, hseed, Ideal.map_span, Set.image_singleton]
  obtain ⟨hmin, hh⟩ := minimal_prime_of_principal_power hr hpow ht₀ hP
  let P' : HeightOnePoint A := ⟨⟨P, hP.isPrime⟩, hh⟩
  let f := algebraMap A P.ResidueField
  obtain ⟨hz, hs⟩ := hprotect P' (hmin.le (Ideal.subset_span (Set.mem_singleton _)))
  change (protectedPolynomial (f H) (f H) (f W) (F.map f) m n q).Separable at hs
  have hbranch : f H = 0 ↔ J ≤ P := by
    rw [Ideal.algebraMap_residueField_eq_zero, ← Ideal.span_singleton_le_iff_mem,
      ← hp, Ideal.IsPrime.pow_le_iff hl.ne']
  apply radical_map_at_protected_prime P J hinj H W F hy hm hl heq hp hH hF he
  · intro hJ
    have h0 := hbranch.mpr hJ
    exact ⟨(hz h0).1, (hz h0).2, by simpa only [protectedPolynomial, ite_eq_left h0] using hs⟩
  · intro hJ
    have h0 : f H ≠ 0 := fun h => hJ (hbranch.mp h)
    have heqf : (eliminant H W F m n q).map f = eliminant (f H) (f W) (F.map f) m n q := by
      simp [eliminant]
    change ((eliminant H W F m n q).map f).Separable
    rw [heqf]
    simpa only [protectedPolynomial, ite_eq_right h0] using hs

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

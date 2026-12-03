import HereditaryAtomicity.PrimeCounterexample.IdealEndpointProtectedEtale
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointOrdinaryRadical
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointStageRadical
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGenericRank
import HereditaryAtomicity.PrimeCounterexample.MixedIncidenceLocus
import HereditaryAtomicity.PrimeCounterexample.MixedNormality

/-!
# Geometry of a realized ordinary successor

The smooth open on the nonzero-ratio locus and the separable residue
polynomials at the marked height-one primes cover the successor in
codimension one. Its finite projective presentation over the old stage
then gives normality over a Noetherian factorial base. The same protected
residue tests preserve the fixed seed ideal and its evolving residual ideal.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open AffinePerfection Polynomial IdealEndpointFibreDegrees
open scoped Polynomial nonZeroDivisors

variable {k R A E : Type*} [Field k] [CommRing R] [CommRing A] [IsDomain A] [Field E]
    [Algebra k A] [Algebra A E] [Algebra R A] [IsNoetherianRing A]

/-- The finite, flat geometry, the codimension-one smoothness and the two
marked ideals carried by an actual ordinary realization. -/
structure RealizedGeometry (I : Ideal R) (J : Ideal A) (y : E) (u H : A) (ℓ M : ℕ)
    [Algebra k (extension J y)] : Prop where
  finite : Module.Finite A (extension J y)
  projective : Module.Projective A (extension J y)
  rank_eq : Module.finrank A (extension J y) = M
  normal : IsIntegrallyClosed (extension J y)
  smooth : ∀ Q : PrimeSpectrum (extension J y), Q.asIdeal.height ≤ 1 →
    Algebra.IsSmoothAt k Q.asIdeal
  fixed_radical : (I.map ((algebraMap A (extension J y)).comp (algebraMap R A))).IsRadical
  next_radical : (nextIdeal J y).IsRadical
  prefix_eq : I.map ((algebraMap A (extension J y)).comp (algebraMap R A)) =
    Ideal.span {algebraMap A (extension J y) u * ratio J y} * nextIdeal J y
  next_power : ∃ h : extension J y, (h : E) = algebraMap A E H / y^ℓ ∧ h ≠ 0 ∧
    nextIdeal J y ^ ℓ = Ideal.span {h}

set_option maxHeartbeats 1400000 in
/-- The original and evolving marks need only the protected tests on the
original divisor when that ideal is the prefix times the evolving mark. -/
theorem realizedGeometry (S : Type*) [CommRing S] [IsDomain S] [IsNoetherianRing S]
    [UniqueFactorizationMonoid S] [Algebra S A] [Module.Finite S A] [Module.Flat S A]
    [Algebra.FinitePresentation k A] (I : Ideal R) (J : Ideal A) {y : E}
    [Algebra k (extension J y)] [IsScalarTower k A (extension J y)]
    [Algebra S (extension J y)] [IsScalarTower S A (extension J y)]
    (hinj : Function.Injective (algebraMap A E))
    (hold : ∀ P : PrimeSpectrum A, P.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k P.asIdeal)
    {t : R} {u H W : A} {F : A[X]} {r m n q ℓ : ℕ}
    (hr : r ≠ 0) (hseed : I^r = Ideal.span {t}) (ht : algebraMap R A t ≠ 0)
    (hred : (I.map (algebraMap R A)).IsRadical)
    (hu : u ≠ 0) (hprefix : I.map (algebraMap R A) = Ideal.span {u} * J)
    (hm : 0 < m) (heq : m = ℓ*q) (hy : y ≠ 0) (hp : J^ℓ = Ideal.span {H})
    (hH : H ≠ 0) (hF : F.natDegree < n) (he : (eliminant H W F m n q).aeval y = 0)
    (hi : LinearIndependent A (fun i : Fin (m+n) => y^i.val))
    (hprotect : ∀ P : HeightOnePoint A, algebraMap R A t ∈ P.val.asIdeal →
      let f := algebraMap A P.val.asIdeal.ResidueField
      (f H = 0 → f W - (F.map f).coeff 0 ≠ 0 ∧ (m : P.val.asIdeal.ResidueField) ≠ 0) ∧
        (protectedPolynomial (f H) (f H) (f W) (F.map f) m n q).Separable)
    (hnonzero : ∀ Q : PrimeSpectrum (extension J y), Q.asIdeal.height ≤ 1 →
      ratio J y ∉ Q.asIdeal → Algebra.IsSmoothAt k Q.asIdeal) :
    RealizedGeometry (k := k) I J y u H ℓ (m+n) := by
  classical
  let B := extension J y
  let j := algebraMap A B
  have hl : 0 < ℓ := Nat.pos_of_ne_zero (fun h => hm.ne' (by simp [heq,h]))
  have hunit : IsUnit (J : FractionalIdeal A⁰ (FractionRing A)) := by
    simpa using IdealEndpointUnion.invertible_map_of_principal_pow (RingHom.id A) J hl.ne' hH hp
  let : Module.Finite A B := finite_extension J y (J.fg_of_isUnit (IsFractionRing.injective A _) hunit)
    H W F hm heq hF hy hp he
  let : Module.Projective A B := projective_extension J hunit hm heq hF hy hp he hi
  have hfixed := ordinary_seed_pullback I hr hseed ht hred J hinj hm heq hy hp hH hF he hi hprotect
  have hs (Q : PrimeSpectrum B) (hQ : Q.asIdeal.height ≤ 1) : Algebra.IsSmoothAt k Q.asIdeal := by
    by_cases hmem : ratio J y ∈ Q.asIdeal
    · let P := Q.asIdeal.under A
      have hJ : J ≤ P := Ideal.map_le_iff_le_comap.mp (by
        rw [← ratio_mul_nextIdeal J y hy]
        exact (Ideal.mul_le_inf.trans inf_le_left).trans (Q.asIdeal.span_singleton_le_iff_mem.mpr hmem))
      have hOld : I.map (algebraMap R A) ≤ P := hprefix ▸ Ideal.mul_le_inf.trans (inf_le_right.trans hJ)
      have htP : algebraMap R A t ∈ P := by
        apply (Ideal.pow_le_self hr).trans hOld
        rw [← Ideal.map_pow, hseed, Ideal.map_span, Set.image_singleton]
        exact Ideal.mem_span_singleton_self _
      have hle := MixedIncidence.under_height_le_of_goingDown (A := A) 1 Q hQ
      have heqP : P.height = 1 := le_antisymm hle
        ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ht)).trans
          (Ideal.height_mono (P.span_singleton_le_iff_mem.mpr htP)))
      have := hold ⟨P, inferInstance⟩ hle
      let f := algebraMap A P.ResidueField
      have hf : f H = 0 := by
        change H ∈ RingHom.ker (algebraMap A P.ResidueField)
        rw [Ideal.ker_algebraMap_residueField]
        apply (Ideal.pow_le_self hl.ne').trans hJ
        rw [hp]
        exact Ideal.mem_span_singleton_self _
      obtain ⟨hc, hsep⟩ := hprotect ⟨⟨P,inferInstance⟩,heqP⟩ htP
      change (protectedPolynomial (f H) (f H) (f W) (F.map f) m n q).Separable at hsep
      apply smoothAt_of_ratio_mem (k := k) J Q.asIdeal hmem hinj H W F hy hm hl heq hp hH hF he
      exact ⟨(hc hf).1, (hc hf).2, by simpa only [protectedPolynomial, ite_eq_left hf] using hsep⟩
    · exact hnonzero Q hQ hmem
  have hnorm : IsIntegrallyClosed B := by
    let : Module.Finite S B := Module.Finite.trans A B
    let : Module.Flat S B := Module.Flat.trans S A B
    let : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    let : Algebra.FinitePresentation k B := Algebra.FinitePresentation.trans k A B
    apply MixedNormality.isIntegrallyClosed_of_integral_flat_over_ufd S B
    intro Q hQ
    have := hs Q hQ.le
    exact MixedNormality.isIntegrallyClosed_atPrime_of_isSmoothAt (k := k) Q.asIdeal
  have hprefix' : I.map (j.comp (algebraMap R A)) = Ideal.span {j u * ratio J y} * nextIdeal J y := by
    rw [← Ideal.map_map, hprefix, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
      ← ratio_mul_nextIdeal J y hy, ← mul_assoc, Ideal.span_singleton_mul_span_singleton]
  have hju : j u ≠ 0 := fun h => hu (hinj (by simpa [j, B] using congrArg Subtype.val h))
  have hyr : ratio J y ≠ 0 := fun h => hy (congrArg Subtype.val h)
  refine ⟨inferInstance, inferInstance, extension_finrank J hm heq hF hy hp he hi, hnorm, hs, hfixed,
    IdealEndpointSurvival.radical_of_principal_multiple (mul_ne_zero hju hyr) _ (hprefix' ▸ hfixed), hprefix', ?_⟩
  obtain ⟨h, hv, hpow⟩ := nextIdeal_pow J y hy hp
  refine ⟨h, hv, ?_, hpow⟩
  intro hh
  apply div_ne_zero ((map_ne_zero_iff _ hinj).mpr hH) (pow_ne_zero _ hy)
  rw [← hv, hh]
  rfl

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

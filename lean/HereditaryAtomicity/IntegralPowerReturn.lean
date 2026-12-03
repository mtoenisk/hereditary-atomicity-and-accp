import HereditaryAtomicity.FiniteNormalization
import HereditaryAtomicity.ArithmeticResidues
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Integral power return from fiberwise zero patterns

Idempotents descend through an integral injection when their zero patterns are
constant on prime fibers. This is the algebraic core of the elementwise conductor
argument for integral subrings; no uniform return exponent is asserted.
-/

noncomputable section
namespace HereditaryAtomicity

/-- A fiberwise constant idempotent descends through an integral injection. -/
theorem idempotent_mem_range_of_integral_fiberwise
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : f.IsIntegral) (hinj : Function.Injective f) {e : S}
    (he : IsIdempotentElem e)
    (hpattern : ∀ p q : PrimeSpectrum S,
      PrimeSpectrum.comap f p = PrimeSpectrum.comap f q →
      (e ∈ p.asIdeal ↔ e ∈ q.asIdeal)) : e ∈ f.range := by
  let U : Set (PrimeSpectrum S) := PrimeSpectrum.basicOpen e
  let V : Set (PrimeSpectrum R) := PrimeSpectrum.comap f '' U
  have hpre : PrimeSpectrum.comap f ⁻¹' V = U := by
    ext p
    constructor
    · rintro ⟨q, hq, hqp⟩
      exact (hpattern q p hqp).not.mp hq
    · intro hp
      exact ⟨p, hp, rfl⟩
  have hU : IsClopen U := by
    apply PrimeSpectrum.isClopen_basicOpen_of_mul_add e (1-e)
    · simp [mul_sub, he.eq]
    · simp
  have hquot := (PrimeSpectrum.isClosedMap_comap_of_isIntegral f hf).isQuotientMap
    (PrimeSpectrum.continuous_comap f) (hf.comap_surjective hinj)
  have hV : IsClopen V := hquot.isClopen_preimage.mp (hpre ▸ hU)
  obtain ⟨a, ha, hav⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hV
  refine ⟨a, PrimeSpectrum.basicOpen_injOn_isIdempotentElem ?_ he ?_⟩
  · change f a * f a = f a
    rw [← map_mul, ha.eq]
  · apply SetLike.ext'
    change PrimeSpectrum.comap f ⁻¹' (PrimeSpectrum.basicOpen a : Set _) = U
    rw [← hav]
    exact hpre

/-- An idempotent power modulo a common ideal returns to the source when its
zero pattern is constant on the fibers of the integral extension. -/
theorem pow_mem_range_of_common_ideal_fiberwise
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : f.IsIntegral) (I : Ideal S) (hI : ∀ z ∈ I, z ∈ f.range)
    (x : S) {n : ℕ} (hn : 0 < n)
    (he : IsIdempotentElem ((Ideal.Quotient.mk I x) ^ n))
    (hpattern : ∀ p q : PrimeSpectrum S,
      PrimeSpectrum.comap f p = PrimeSpectrum.comap f q →
      (x ∈ p.asIdeal ↔ x ∈ q.asIdeal)) : x ^ n ∈ f.range := by
  let g : (R ⧸ I.comap f) →+* (S ⧸ I) := Ideal.quotientMap I f le_rfl
  have hpat : ∀ p q : PrimeSpectrum (S ⧸ I),
      PrimeSpectrum.comap g p = PrimeSpectrum.comap g q →
      ((Ideal.Quotient.mk I x) ^ n ∈ p.asIdeal ↔
        (Ideal.Quotient.mk I x) ^ n ∈ q.asIdeal) := by
    intro p q hpq
    rw [p.isPrime.pow_mem_iff_mem _ hn, q.isPrime.pow_mem_iff_mem _ hn]
    apply hpattern (PrimeSpectrum.comap (Ideal.Quotient.mk I) p)
      (PrimeSpectrum.comap (Ideal.Quotient.mk I) q)
    apply PrimeSpectrum.ext
    ext r
    have heq := congrArg (fun P : PrimeSpectrum (R ⧸ I.comap f) =>
      Ideal.Quotient.mk (I.comap f) r ∈ P.asIdeal) hpq
    exact iff_of_eq heq
  obtain ⟨a, ha⟩ := idempotent_mem_range_of_integral_fiberwise g
    (hf.quotient f) Ideal.quotientMap_injective he hpat
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  have heq : Ideal.Quotient.mk I (x ^ n) = Ideal.Quotient.mk I (f r) := by
    simpa [g] using ha.symm
  have hdiff : x ^ n - f r ∈ I := Ideal.Quotient.eq.mp heq
  have hsub := hI _ hdiff
  have hsum := f.range.add_mem hsub (f.mem_range_self r)
  simpa using hsum

/-- A zero pattern constant on fibers remains so in an intermediate integral
extension. This uses actual primes supplied by lying over. -/
theorem fiberwise_zero_pattern_of_integral_tower
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (hg : g.IsIntegral)
    (hinj : Function.Injective g) (x : S)
    (hpattern : ∀ p q : PrimeSpectrum T,
      PrimeSpectrum.comap (g.comp f) p = PrimeSpectrum.comap (g.comp f) q →
      (g x ∈ p.asIdeal ↔ g x ∈ q.asIdeal)) :
    ∀ p q : PrimeSpectrum S,
      PrimeSpectrum.comap f p = PrimeSpectrum.comap f q →
      (x ∈ p.asIdeal ↔ x ∈ q.asIdeal) := by
  intro p q hpq
  obtain ⟨P, rfl⟩ := hg.comap_surjective hinj p
  obtain ⟨Q, rfl⟩ := hg.comap_surjective hinj q
  exact hpattern P Q hpq

/-- In a finite birational extension, quotient idempotent powers and a fiberwise
zero pattern give an actual positive power in the source. -/
theorem exists_pow_mem_range_of_finite_subalgebra_fiberwise
    (R : Type*) [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] (E : Subalgebra R K) [Module.Finite R E]
    (hpowers : ∀ I : Ideal E, I ≠ ⊥ → ∀ x : E,
      ∃ n : ℕ, 0 < n ∧ IsIdempotentElem ((Ideal.Quotient.mk I x) ^ n))
    (x : E)
    (hpattern : ∀ p q : PrimeSpectrum E,
      PrimeSpectrum.comap (algebraMap R E) p =
        PrimeSpectrum.comap (algebraMap R E) q →
      (x ∈ p.asIdeal ↔ x ∈ q.asIdeal)) :
    ∃ n : ℕ, 0 < n ∧ (x : K) ^ n ∈ (algebraMap R K).range := by
  obtain ⟨c, hc, hmul⟩ := exists_nonzero_conductor_of_finite_subalgebra R K E
  let I : Ideal E := Ideal.span {algebraMap R E c}
  have hI : ∀ z ∈ I, z ∈ (algebraMap R E).range := by
    intro z hz
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hz
    obtain ⟨r, hr⟩ := hmul y
    refine ⟨r, ?_⟩
    apply Subtype.ext
    simpa using hr.trans (congrArg (fun a : E => (a : K)) hy.symm)
  have hI0 : I ≠ ⊥ := by
    intro hzero
    have hcI : algebraMap R E c ∈ I := Ideal.subset_span (Set.mem_singleton _)
    rw [hzero, Ideal.mem_bot] at hcI
    apply hc
    apply IsFractionRing.injective R K
    simpa using congrArg (fun a : E => (a : K)) hcI
  obtain ⟨n, hn, he⟩ := hpowers I hI0 x
  obtain ⟨r, hr⟩ := pow_mem_range_of_common_ideal_fiberwise (algebraMap R E)
    Algebra.IsIntegral.isIntegral I hI x hn he hpattern
  refine ⟨n, hn, r, ?_⟩
  simpa using congrArg (fun a : E => (a : K)) hr

/-- An integral element over a nonfield semilocal HA domain returns by a
positive power if its zero pattern is constant on normalization fibers.
The normalization and all its actual prime ideals occur in the statement. -/
theorem semilocal_integral_power_return
    {D : Type*} [CommRing D] [IsDomain D] [Finite (MaximalSpectrum D)]
    (hD : Factorization.IsHereditarilyAtomic D) (hfield : ¬ IsField D)
    (K : Type*) [Field K] [Algebra D K] [IsFractionRing D K]
    (x : integralClosure D K)
    (hpattern : ∀ p q : PrimeSpectrum (integralClosure D K),
      PrimeSpectrum.comap (algebraMap D (integralClosure D K)) p =
        PrimeSpectrum.comap (algebraMap D (integralClosure D K)) q →
      (x ∈ p.asIdeal ↔ x ∈ q.asIdeal)) :
    ∃ n : ℕ, 0 < n ∧ (x : K) ^ n ∈ (algebraMap D K).range := by
  let E := Algebra.adjoin D {(x : K)}
  let : Module.Finite D E := Algebra.finite_adjoin_simple_of_isIntegral x.property
  have hEB : E ≤ integralClosure D K :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr x.property)
  let g : E →+* integralClosure D K := (Subalgebra.inclusion hEB).toRingHom
  have hgcomp : g.comp (algebraMap D E) = algebraMap D (integralClosure D K) := by
    ext d
    rfl
  have hg : g.IsIntegral := RingHom.IsIntegral.tower_top (algebraMap D E) g
    (hgcomp.symm ▸ Algebra.IsIntegral.isIntegral)
  have hginj : Function.Injective g := by
    intro a b heq
    apply Subtype.ext
    exact congrArg (fun z : integralClosure D K => (z : K)) heq
  let xE : E := ⟨(x : K), Algebra.subset_adjoin (Set.mem_singleton _)⟩
  apply exists_pow_mem_range_of_finite_subalgebra_fiberwise D K E
    (fun I hI z => quotient_exists_positive_idempotent_power_of_semilocal_ha
      hD hfield K E.toSubring E.algebraMap_mem I hI z) xE
  apply fiberwise_zero_pattern_of_integral_tower (algebraMap D E) g hg hginj xE
  intro p q hpq
  apply hpattern p q
  simpa only [hgcomp] using hpq

end HereditaryAtomicity

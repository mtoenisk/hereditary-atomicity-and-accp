import HereditaryAtomicity.PrimeCounterexample.ProperSubfieldPair
import HereditaryAtomicity.PrimeCounterexample.RadicialIntegral
import HereditaryAtomicity.PrimeCounterexample.RadicialPoints
import HereditaryAtomicity.Subintegral
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-!
# Seminormal and weakly normal domains in the strict-chain obstruction

This proves the remaining claims on weak normality and seminormalization. In characteristic
`p`, the seminormalization lies in the relative perfect closure. Equality
holds when every nongeneric residue field is perfect, as happens in absolute
transcendence degree at most one. Local module-finiteness then forces every
element with a full tower of Frobenius roots to return to the base.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open AlgebraicGeometry Factorization Polynomial

universe u v

section WeakNormality

/-- Relative weak normality of a domain in its fraction field: every integral
birational intermediate extension that is universally injective on spectra is
trivial. Each of these intermediate integral extensions is surjective on spectra. -/
def IsWeaklyNormalIn (D K : Type u) [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] : Prop :=
  ∀ C : Subalgebra D K, Algebra.IsIntegral D C →
    UniversallyInjective (Spec.map (CommRingCat.ofHom (algebraMap D C))) → C = ⊥

/-- The relative perfect closure induces a universally injective map of spectra:
the value of an element at a field-valued point is fixed by any iterate of Frobenius. -/
theorem universallyInjective_spec_perfectClosure {D K : Type u} [CommRing D] [Field K]
    [Algebra D K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    UniversallyInjective (Spec.map (CommRingCat.ofHom
      (algebraMap D (Subalgebra.perfectClosure D K p)))) := by
  let C := Subalgebra.perfectClosure D K p
  let : CharP C p := (algebraMap C K).charP Subtype.val_injective p
  apply (universallyInjective_spec_iff_field_points _).mpr
  intro L _ f g heq
  let : CharP L p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    simpa only [map_natCast, map_zero] using congrArg f (CharP.cast_eq_zero C p))
  ext x
  obtain ⟨n, r, hr⟩ := x.property
  have h : algebraMap D C r = x ^ p ^ n := Subtype.ext hr
  apply iterateFrobenius_inj L p n
  change f x ^ p ^ n = g x ^ p ^ n
  rw [← map_pow, ← map_pow, ← h]
  exact DFunLike.congr_fun heq r

/-- In positive characteristic the relative perfect closure is an integral extension. -/
theorem isIntegral_perfectClosure {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    Algebra.IsIntegral D (Subalgebra.perfectClosure D K p) := by
  constructor
  intro x
  obtain ⟨n, r, hr⟩ := x.property
  have h : algebraMap D (Subalgebra.perfectClosure D K p) r = x ^ p ^ n := Subtype.ext hr
  exact IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos n)
    (h ▸ isIntegral_algebraMap)

/-- Weak normality forces the entire relative perfect closure to coincide with the base. -/
theorem perfectClosure_eq_bot_of_weaklyNormal {D K : Type u} [CommRing D] [IsDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hD : IsWeaklyNormalIn D K) : Subalgebra.perfectClosure D K p = ⊥ :=
  hD _ (isIntegral_perfectClosure p) (universallyInjective_spec_perfectClosure p)

/-- A weakly normal domain contains every fraction-field element
whose pth power belongs to the domain. -/
theorem pRootClosed_of_weaklyNormal {D K : Type u} [CommRing D] [IsDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hD : IsWeaklyNormalIn D K) (z : K) (hz : z ^ p ∈ (algebraMap D K).range) :
    z ∈ (algebraMap D K).range := by
  have h : z ∈ Subalgebra.perfectClosure D K p := ⟨1, by simpa using hz⟩
  rw [perfectClosure_eq_bot_of_weaklyNormal p hD] at h
  exact Algebra.mem_bot.mp h

end WeakNormality

section ResidueTranscendenceDegree

/-- A transcendental residue would lift to a transcendence basis of the domain.
Dividing a nonzero element of its polynomial ring by an element of the prime ideal
then contradicts transcendence of the residue. -/
theorem isAlgebraic_residueField_of_trdeg_le_one {k D : Type*} [Field k] [CommRing D]
    [IsDomain D] [Algebra k D] (htr : Algebra.trdeg k (FractionRing D) ≤ 1)
    (P : Ideal D) [P.IsPrime] (hP : P ≠ ⊥) : Algebra.IsAlgebraic k P.ResidueField := by
  have hD := (trdeg_le_of_injective (IsScalarTower.toAlgHom k D (FractionRing D))
    (IsFractionRing.injective D _)).trans htr
  obtain ⟨a, haP, ha⟩ := P.ne_bot_iff.mp hP
  let f := IsScalarTower.toAlgHom k D P.ResidueField
  have halg (y : D) : IsAlgebraic k (f y) := by
    by_contra h
    have ht : Transcendental k y := fun hy => h (hy.algHom f)
    have hi : AlgebraicIndependent k ((↑) : ({y} : Set D) → D) :=
      (algebraicIndependent_singleton_iff ⟨y, rfl⟩).mpr ht
    have hb := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using hD)
    have hA : Algebra.IsAlgebraic (Algebra.adjoin k ({y} : Set D)) D := by
      have hr : Set.range ((↑) : ({y} : Set D) → D) = {y} := by ext z; simp
      have h := hb.isAlgebraic
      rw [hr] at h
      exact h
    obtain ⟨b, hb0, c, hbc⟩ := (hA.isAlgebraic a).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero ha)
    obtain ⟨q, hq⟩ := Algebra.adjoin_eq_exists_aeval k y b
    refine h ⟨q, ?_, ?_⟩
    · rintro rfl
      exact hb0 (Subtype.ext (by simpa using hq.symm))
    · rw [aeval_algHom_apply, hq, show (b : D) = a * c from hbc, map_mul]
      exact mul_eq_zero_of_left (Ideal.algebraMap_residueField_eq_zero.mpr haP) _
  constructor
  intro z
  obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (D ⧸ P) z
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
  exact mem_algebraicClosure_iff.mp ((algebraicClosure k P.ResidueField).div_mem
    (mem_algebraicClosure_iff.mpr (halg u)) (mem_algebraicClosure_iff.mpr (halg v)))

theorem perfectField_residueField_of_trdeg_le_one {k D : Type*} [Field k] [PerfectField k]
    [CommRing D] [IsDomain D] [Algebra k D] (htr : Algebra.trdeg k (FractionRing D) ≤ 1)
    (P : Ideal D) [P.IsPrime] (hP : P ≠ ⊥) : PerfectField P.ResidueField := by
  let := isAlgebraic_residueField_of_trdeg_le_one htr P hP
  exact Algebra.IsAlgebraic.perfectField k

end ResidueTranscendenceDegree

section SubintegralDescent

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- If all elements of an extension have a Frobenius power in the base, the residue
map over a perfect base residue field is bijective, also at nonclosed points. -/
theorem residue_bijective_of_pow_mem_perfect (p : ℕ) [Fact p.Prime] [CharP B p]
    (Q : Ideal B) [Q.IsPrime]
    (hpow : ∀ b : B, ∃ n : ℕ, b ^ p ^ n ∈ Set.range (algebraMap R B))
    (hperf : PerfectRing (Q.comap (algebraMap R B)).ResidueField p) :
    Function.Bijective (Ideal.ResidueField.map (Q.comap (algebraMap R B)) Q
      (algebraMap R B) rfl) := by
  let P := Q.comap (algebraMap R B)
  let f := Ideal.ResidueField.map P Q (algebraMap R B) rfl
  have : CharP Q.ResidueField p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      simpa only [map_natCast, map_zero] using
        congrArg (algebraMap B Q.ResidueField) (CharP.cast_eq_zero B p))
  have hbase (b : B) : algebraMap B Q.ResidueField b ∈ Set.range f := by
    obtain ⟨n, a, ha⟩ := hpow b
    let : PerfectRing P.ResidueField p := hperf
    obtain ⟨z, hz⟩ := (PerfectRing.bijective_frobenius (R := P.ResidueField)
      (p := p ^ n)).surjective (algebraMap R P.ResidueField a)
    change z ^ p ^ n = algebraMap R P.ResidueField a at hz
    refine ⟨z, (iterateFrobenius_inj Q.ResidueField p n) ?_⟩
    change f z ^ p ^ n = (algebraMap B Q.ResidueField b) ^ p ^ n
    rw [← map_pow, hz, ← map_pow, ← ha]
    exact Ideal.ResidueField.map_algebraMap _ _ _ _ _
  refine ⟨f.injective, ?_⟩
  intro y
  obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (B ⧸ Q) y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨x, hx⟩ := hbase a
  obtain ⟨z, hz⟩ := hbase b
  exact ⟨x / z, (map_div₀ f x z).trans (congrArg₂ (· / ·) hx hz)⟩

variable [IsDomain R] [IsDomain B]
    (K : Type*) [Field K] [Algebra R K] [Algebra B K]
    [IsScalarTower R B K] [IsFractionRing R K] [IsFractionRing B K]

include K in
/-- A birational Frobenius-root extension is subintegral whenever all nongeneric
base residue fields are perfect. -/
theorem isSubintegral_of_pow_mem_perfect_residues (p : ℕ) [Fact p.Prime] [CharP B p]
    (hpow : ∀ b : B, ∃ n : ℕ, b ^ p ^ n ∈ Set.range (algebraMap R B))
    (hperf : ∀ (P : Ideal R) [P.IsPrime], P ≠ ⊥ → PerfectRing P.ResidueField p) :
    IsSubintegral (algebraMap R B) := by
  have hint : Algebra.IsIntegral R B := ⟨fun b => by
    obtain ⟨n, a, ha⟩ := hpow b
    exact (ha ▸ isIntegral_algebraMap (x := a)).of_pow (pow_pos (Fact.out : p.Prime).pos n)⟩
  have hinj : Function.Injective (algebraMap R B) := by
    intro x y h
    apply IsFractionRing.injective R K
    simpa only [IsScalarTower.algebraMap_apply R B K] using congrArg (algebraMap B K) h
  have hspec := PrimeSpectrum.isHomeomorph_comap (algebraMap R B) (fun b => by
    obtain ⟨n, hn⟩ := hpow b
    exact ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _, hn⟩) (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  refine ⟨algebraMap_isIntegral_iff.mpr hint, hspec.bijective, ?_⟩
  rintro ⟨Q, hQ⟩
  by_cases h : Q = ⊥
  · subst Q
    exact generic_residue_bijective K
  · exact residue_bijective_of_pow_mem_perfect p Q hpow
      (hperf _ (Ideal.IsIntegral.under_ne_bot R h))

/-- With perfect residues away from the generic point, every iterated Frobenius
root in the fraction field belongs to the seminormalization. -/
theorem perfectClosure_le_seminormalization_of_perfect_residues
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hperf : ∀ (P : Ideal R) [P.IsPrime], P ≠ ⊥ → PerfectRing P.ResidueField p) :
    Subalgebra.perfectClosure R K p ≤ seminormalization R K := by
  let T := Subalgebra.perfectClosure R K p
  let : CharP T p := T.val.toRingHom.charP Subtype.val_injective p
  apply le_seminormalization T
  refine isSubintegral_of_pow_mem_perfect_residues K p ?_ hperf
  intro b
  obtain ⟨n, a, ha⟩ := b.property
  exact ⟨n, a, Subtype.ext ha⟩

end SubintegralDescent

section LocalFrobenius

/-- The prime and residue-field data of a subintegral extension imply uniqueness of
all field-valued lifts. -/
theorem field_points_unique_of_subintegral {R B : Type*} [CommRing R] [CommRing B]
    (i : R →+* B) (hi : IsSubintegral i) (L : Type*) [Field L] (f g : B →+* L)
    (hbase : f.comp i = g.comp i) : f = g := by
  let Q := RingHom.ker f
  let qf : PrimeSpectrum B := ⟨Q, RingHom.ker_isPrime f⟩
  let qg : PrimeSpectrum B := ⟨RingHom.ker g, RingHom.ker_isPrime g⟩
  have heq : Q = RingHom.ker g := congrArg PrimeSpectrum.asIdeal <|
    hi.spectrum_bijective.injective (a₁ := qf) (a₂ := qg) (PrimeSpectrum.ext <| by
      change (RingHom.ker f).comap i = (RingHom.ker g).comap i
      simpa only [RingHom.comap_ker] using congrArg RingHom.ker hbase)
  let : Q.IsPrime := qf.isPrime
  have hfu : Q.primeCompl ≤ (IsUnit.submonoid L).comap f := fun _ hx => isUnit_iff_ne_zero.mpr hx
  have hgu : Q.primeCompl ≤ (IsUnit.submonoid L).comap g := fun x hx => isUnit_iff_ne_zero.mpr <| by
    intro h
    exact hx (heq.symm ▸ (show x ∈ RingHom.ker g from h))
  let F := Ideal.ResidueField.lift Q f le_rfl hfu
  let G := Ideal.ResidueField.lift Q g heq.le hgu
  have hF (x : B) : F (algebraMap B Q.ResidueField x) = f x :=
    Ideal.ResidueField.lift_algebraMap Q f le_rfl hfu x
  have hG (x : B) : G (algebraMap B Q.ResidueField x) = g x :=
    Ideal.ResidueField.lift_algebraMap Q g heq.le hgu x
  let j := Ideal.ResidueField.map (Q.comap i) Q i rfl
  have hfg : F.comp j = G.comp j := by
    apply Ideal.ResidueField.ringHom_ext
    ext x
    change F (j (algebraMap R _ x)) = G (j (algebraMap R _ x))
    rw [show j (algebraMap R _ x) = algebraMap B _ (i x) from
      Ideal.ResidueField.map_algebraMap (Q.comap i) Q i rfl x]
    exact (hF (i x)).trans ((RingHom.congr_fun hbase x).trans (hG (i x)).symm)
  apply RingHom.ext
  intro x
  obtain ⟨y, hy⟩ := (hi.residue_bijective qf).surjective (algebraMap B Q.ResidueField x)
  have hz := RingHom.congr_fun hfg y
  change F (j y) = G (j y) at hz
  change j y = _ at hy
  rw [hy] at hz
  exact (hF x).symm.trans (hz.trans (hG x))

/-- Every element of the seminormalization in prime characteristic has a Frobenius
power in the base, without a finiteness hypothesis. -/
theorem seminormalization_le_perfectClosure {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (p : ℕ) [Fact p.Prime] [CharP B p] :
    seminormalization R B ≤ Subalgebra.perfectClosure R B p := by
  apply sSup_le
  intro C hC x hx
  change IsSubintegral (algebraMap R C) at hC
  let : Algebra.IsIntegral R C := algebraMap_isIntegral_iff.mp hC.isIntegral
  let : CharP C p := C.val.toRingHom.charP Subtype.val_injective p
  obtain ⟨n, a, ha⟩ := exists_pow_mem_range_of_integral_of_field_points p (⟨x, hx⟩ : C)
    (fun L _ f g hbase => RingHom.congr_fun
      (field_points_unique_of_subintegral _ hC L f g hbase) _)
  exact ⟨n, a, congrArg Subtype.val ha⟩

/-- Finite algebra generators make the exponent of Frobenius return uniform. -/
theorem exists_uniform_frobenius_return {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.FiniteType R B] (p : ℕ) [Fact p.Prime] [CharP B p]
    (h : ∀ b : B, ∃ n : ℕ, b ^ p ^ n ∈ Set.range (algebraMap R B)) :
    ∃ n : ℕ, ∀ b : B, b ^ p ^ n ∈ Set.range (algebraMap R B) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := B)
  choose e he using h
  let n := s.sup e
  let C := (algebraMap R B).range.comap (iterateFrobenius B p n)
  have hall (b : B) : b ∈ C := by
    have hb : b ∈ Algebra.adjoin R (↑s : Set B) := hs.symm ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := e) hx)
      change x ^ p ^ n ∈ (algebraMap R B).range
      rw [show n = e x + m from hm, pow_add, pow_mul]
      exact (algebraMap R B).range.pow_mem (he x) _
    | algebraMap r =>
      change (algebraMap R B r) ^ p ^ n ∈ (algebraMap R B).range
      exact (algebraMap R B).range.pow_mem ⟨r, rfl⟩ _
    | add _ _ _ _ hx hy => exact C.add_mem hx hy
    | mul _ _ _ _ hx hy => exact C.mul_mem hx hy
  exact ⟨n, hall⟩

/-- Elementwise Frobenius return survives any localization of the base. -/
theorem localized_frobenius_return {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (M : Submonoid R) (p : ℕ)
    (hpow : ∀ b : B, ∃ n : ℕ, b ^ p ^ n ∈ Set.range (algebraMap R B))
    (z : Localization (Algebra.algebraMapSubmonoid B M)) :
    ∃ n : ℕ, z ^ p ^ n ∈ Set.range (algebraMap (Localization M) _) := by
  let T := Localization (Algebra.algebraMapSubmonoid B M)
  obtain ⟨⟨b, _, s, hs, rfl⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid B M) z
  let d : M := ⟨s, hs⟩
  obtain ⟨n, a, ha⟩ := hpow b
  refine ⟨n, IsLocalization.mk' (Localization M) a (d ^ p ^ n), ?_⟩
  rw [IsLocalization.algebraMap_mk' B (Localization M) T, ← IsLocalization.mk'_pow, ha]
  congr 1
  apply Subtype.ext
  simp [d]

/-- An element with a full tower of Frobenius roots in a locally module-finite
extension with elementwise Frobenius return lies in the base. -/
theorem mem_range_of_all_frobenius_roots_of_locallyFinite {R B : Type*}
    [CommRing R] [CommRing B] [Algebra R B] (p : ℕ) [Fact p.Prime] [CharP B p]
    (hfin : ∀ (P : Ideal R) [P.IsMaximal], Module.Finite (Localization P.primeCompl)
      (Localization (Algebra.algebraMapSubmonoid B P.primeCompl)))
    (hpow : ∀ b : B, ∃ n : ℕ, b ^ p ^ n ∈ Set.range (algebraMap R B))
    (b : B) (hroot : ∀ n : ℕ, ∃ x : B, x ^ p ^ n = b) :
    b ∈ Set.range (algebraMap R B) := by
  apply mem_range_of_localized_maximal
  intro P _
  let T := Localization (Algebra.algebraMapSubmonoid B P.primeCompl)
  rcases subsingleton_or_nontrivial T with htriv | hnt
  · exact ⟨0, @Subsingleton.elim T htriv _ _⟩
  let : Module.Finite (Localization P.primeCompl) T := hfin P
  let : CharP T p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    simpa only [map_natCast, map_zero] using congrArg (algebraMap B T) (CharP.cast_eq_zero B p)
  obtain ⟨n, hn⟩ := exists_uniform_frobenius_return p (localized_frobenius_return P.primeCompl p hpow)
  obtain ⟨x, rfl⟩ := hroot n
  rw [map_pow]
  exact hn (algebraMap B T x)

end LocalFrobenius

/-- In a perfect fraction field, local module-finiteness of the seminormalization
and perfection of all nongeneric residue fields force Frobenius-root closure. -/
theorem perfectClosure_eq_bot_of_locallyFinite_seminormalization
    {D K : Type u} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (hres : ∀ (P : Ideal D) [P.IsPrime], P ≠ ⊥ → PerfectRing P.ResidueField p)
    (hfin : ∀ (P : Ideal D) [P.IsMaximal], Module.Finite (Localization P.primeCompl)
      (Localization (Algebra.algebraMapSubmonoid (seminormalization D K) P.primeCompl))) :
    Subalgebra.perfectClosure D K p = ⊥ := by
  let S := seminormalization D K
  let : CharP S p := S.val.toRingHom.charP Subtype.val_injective p
  have hl : Subalgebra.perfectClosure D K p ≤ S :=
    perfectClosure_le_seminormalization_of_perfect_residues K p hres
  apply le_antisymm _ bot_le
  intro z hz
  let b : S := ⟨z, hl hz⟩
  have he (a : S) : ∃ n : ℕ, a ^ p ^ n ∈ Set.range (algebraMap D S) := by
    obtain ⟨n, t, ht⟩ := seminormalization_le_perfectClosure p a.property
    exact ⟨n, t, Subtype.ext ht⟩
  have hroots (n : ℕ) : ∃ a : S, a ^ p ^ n = b := by
    obtain ⟨a, ha⟩ := (iterateFrobeniusEquiv K p n).surjective z
    change a ^ p ^ n = z at ha
    obtain ⟨m, t, ht⟩ := hz
    have haS : a ∈ Subalgebra.perfectClosure D K p := by
      refine ⟨n + m, t, ?_⟩
      rwa [pow_add, pow_mul, ha]
    exact ⟨⟨a, hl haS⟩, Subtype.ext ha⟩
  obtain ⟨t, ht⟩ := mem_range_of_all_frobenius_roots_of_locallyFinite p hfin he b hroots
  exact ⟨t, congrArg Subtype.val ht⟩

/-- The obstruction for a weakly normal domain in characteristic `p`. -/
theorem isHereditarilyACCP_of_weaklyNormal {D K : Type u} [CommRing D] [IsDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hD : IsHereditarilyStronglyAtomic D) (hWN : IsWeaklyNormalIn D K) :
    IsHereditarilyACCP D :=
  isHereditarilyACCP_of_pRootClosed hD (pRootClosed_of_weaklyNormal p hWN)

section TranscendenceDegree

variable {k : Type v} {D : Type u} [Field k] [PerfectField k] [CommRing D] [IsDomain D] [Algebra k D]

/-- All nongeneric residue fields are perfect in characteristic `p` when the source
has transcendence degree at most one over a perfect coefficient field. -/
theorem perfectResidues_of_trdeg_le_one (p : ℕ) [Fact p.Prime] [CharP D p]
    (htr : Algebra.trdeg k (FractionRing D) ≤ 1)
    (P : Ideal D) [P.IsPrime] (hP : P ≠ ⊥) : PerfectRing P.ResidueField p := by
  let := perfectField_residueField_of_trdeg_le_one htr P hP
  let : CharP P.ResidueField p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by simpa only [map_natCast, map_zero] using
      congrArg (algebraMap D P.ResidueField) (CharP.cast_eq_zero D p))
  infer_instance

/-- Locally module-finite seminormalization in
transcendence degree at most one implies hereditary ACCP under hereditary
strong atomicity. Taking the coefficient field to be the prime field gives
the absolute transcendence degree statement. -/
theorem isHereditarilyACCP_of_locallyFinite_seminormalization (p : ℕ) [Fact p.Prime] [CharP D p]
    (hD : IsHereditarilyStronglyAtomic D) (htr : Algebra.trdeg k (FractionRing D) ≤ 1)
    (hfin : ∀ (P : Ideal D) [P.IsMaximal], Module.Finite (Localization P.primeCompl)
      (Localization (Algebra.algebraMapSubmonoid
        (seminormalization D (FractionRing D)) P.primeCompl))) : IsHereditarilyACCP D := by
  by_cases hK : PerfectRing (FractionRing D) p
  · let := hK
    have h := perfectClosure_eq_bot_of_locallyFinite_seminormalization
      (D := D) (K := FractionRing D) p
      (fun P _ hP => perfectResidues_of_trdeg_le_one (D := D) (k := k) p htr P hP) hfin
    apply isHereditarilyACCP_of_pRootClosed (K := FractionRing D) (p := p) hD
    intro z hz
    have hmem : z ∈ Subalgebra.perfectClosure D (FractionRing D) p :=
      ⟨1, by simpa using hz⟩
    exact Algebra.mem_bot.mp (h ▸ hmem)
  · exact isHereditarilyACCP_of_imperfect (D := D) (K := FractionRing D) (p := p) hD hK

/-- The seminormal case needs no local finiteness argument: the relative perfect
closure embeds directly in the trivial seminormalization. -/
theorem isHereditarilyACCP_of_seminormal (p : ℕ) [Fact p.Prime] [CharP D p]
    (hD : IsHereditarilyStronglyAtomic D) (htr : Algebra.trdeg k (FractionRing D) ≤ 1)
    (hSN : seminormalization D (FractionRing D) = ⊥) : IsHereditarilyACCP D := by
  apply isHereditarilyACCP_of_pRootClosed (K := FractionRing D) (p := p) hD
  intro z hz
  have h := perfectClosure_le_seminormalization_of_perfect_residues (R := D) (FractionRing D) p
    (fun P _ hP => perfectResidues_of_trdeg_le_one (D := D) (k := k) p htr P hP)
  have hmem := h (show z ∈ Subalgebra.perfectClosure D (FractionRing D) p from
    ⟨1, by simpa using hz⟩)
  exact Algebra.mem_bot.mp (hSN ▸ hmem)

end TranscendenceDegree

end HereditaryAtomicity.PrimeCounterexample

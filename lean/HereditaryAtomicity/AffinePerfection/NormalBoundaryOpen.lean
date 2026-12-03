import HereditaryAtomicity.AffinePerfection.AffineNormalization
import HereditaryAtomicity.AffinePerfection.HeightSupport

/-!
# One open with normal marked boundary charts

A nonzero conductor gives a principal open on which an affine domain is
normal. For finitely many distinct prime divisors one ambient denominator
shrinks all boundary charts into their normal loci while retaining every
marked generic point.
-/

namespace HereditaryAtomicity.AffinePerfection

/-- Every nonzero multiple of a conductor cuts out a normal principal open. -/
theorem isIntegrallyClosed_away_of_dvd_conductor {R : Type*} [CommRing R] [IsDomain R]
    (c : R) (hc : ∀ z : integralClosure R (FractionRing R), ∃ x : R,
      algebraMap R (FractionRing R) x = algebraMap R (FractionRing R) c * z.val)
    {h : R} (hh : h ≠ 0) (hd : c ∣ h) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.Away h S] : IsIntegrallyClosed S := by
  let K := FractionRing R
  let T := Submonoid.powers h
  have hunit : IsUnit (algebraMap R K h) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hh)
  let g : S →+* K := IsLocalization.Away.lift h hunit
  let := g.toAlgebra
  let : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.Away.lift_eq h hunit a).symm
  let := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization T S K
  refine (isIntegrallyClosed_iff K).mpr (fun {x} hx => ?_)
  obtain ⟨m, hm⟩ := hx.exists_multiple_integral_of_isLocalization T x
  obtain ⟨a, ha⟩ := hc ⟨m • x, hm⟩
  have hc' : IsUnit (algebraMap R S c) :=
    isUnit_of_dvd_unit ((algebraMap R S).map_dvd hd) (IsLocalization.Away.algebraMap_isUnit h)
  let u := hc'.unit * (IsLocalization.map_units S m).unit
  have hu : algebraMap S K (u : S) = algebraMap R K c * algebraMap R K (m : R) := by
    simp only [u, Units.val_mul, IsUnit.unit_spec, map_mul, ← IsScalarTower.algebraMap_apply]
  refine ⟨↑u⁻¹ * algebraMap R S a, ?_⟩
  apply (Units.map (algebraMap S K) u).isUnit.mul_right_inj.mp
  change algebraMap S K (u : S) * _ = algebraMap S K (u : S) * x
  rw [← map_mul, ← mul_assoc, Units.mul_inv, one_mul, ← IsScalarTower.algebraMap_apply,
    hu, mul_assoc]
  change _ = _ * (m • x) at ha
  simpa only [Submonoid.smul_def, Algebra.smul_def] using ha

/-- Given a nonzero element on each of finitely many incomparable prime
divisors, find a single ambient function avoiding all their generic points
whose restriction to each divisor is divisible by the prescribed element. -/
theorem exists_common_open_inside_boundary_opens {R J : Type*} [CommRing R] [IsDomain R] [Finite J]
    (q : J → Ideal R) [∀ j, (q j).IsPrime] (hn : ∀ i j, i ≠ j → ¬ q i ≤ q j)
    (a : ∀ j, R ⧸ q j) (ha : ∀ j, a j ≠ 0) :
    ∃ h : R, h ≠ 0 ∧ (∀ i, h ∉ q i) ∧ ∀ i, a i ∣ Ideal.Quotient.mk (q i) h := by
  classical
  let := Fintype.ofFinite J
  have each (i : J) : ∃ s : R, s ∈ (Ideal.span {a i}).comap (Ideal.Quotient.mk (q i)) ∧
      ∀ j, s ∉ q j := by
    let I := (Ideal.span {a i}).comap (Ideal.Quotient.mk (q i))
    have hav : ¬ ((I : Set R) ⊆ ⋃ j ∈ (↑(Finset.univ : Finset J) : Set J), (q j : Set R)) := by
      rw [Ideal.subset_union_prime i i (fun j _ _ _ => inferInstance)]
      rintro ⟨j, _, hj⟩
      by_cases he : j = i
      · subst j
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (a i)
        have hs' : s ∈ I := by
          change Ideal.Quotient.mk (q i) s ∈ Ideal.span {a i}
          rw [hs]
          exact Ideal.mem_span_singleton_self _
        exact ha i (hs.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hj hs')))
      · apply hn i j (Ne.symm he)
        intro r hr
        apply hj
        change Ideal.Quotient.mk (q i) r ∈ Ideal.span {a i}
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
        exact Ideal.zero_mem _
    obtain ⟨s, hs, hnot⟩ := Set.not_subset.mp hav
    exact ⟨s, hs, fun j hj => hnot (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨Finset.mem_univ j, hj⟩⟩)⟩
  choose s hs hnot using each
  refine ⟨∏ i, s i, Finset.prod_ne_zero_iff.mpr (fun i _ h => hnot i i (h ▸ (q i).zero_mem)), ?_, ?_⟩
  · intro j h
    obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hnot i j hi
  · intro i
    rw [map_prod]
    exact (Ideal.mem_span_singleton.mp (hs i)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

/-- A height-one divisor whose generic point survives a principal open
restricts to an actual height-one point of the open. -/
def heightOnePointOnOpen {R : Type*} [CommRing R] {h : R} (q : HeightOnePoint R)
    (hq : h ∉ q.1.asIdeal) : HeightOnePoint (Localization.Away h) := by
  let T := Submonoid.powers h
  let S := Localization.Away h
  have hd := (q.1.asIdeal.disjoint_powers_iff_notMem_of_isPrime h).mpr hq
  let j := q.1.asIdeal.map (algebraMap R S)
  let : j.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint T S _ q.1.isPrime hd
  exact ⟨⟨j, inferInstance⟩, (IsLocalization.height_under T j).symm.trans <|
    (congrArg Ideal.height (IsLocalization.under_map_of_isPrime_disjoint T S q.1.isPrime hd)).trans q.2⟩

/-- Restricting an indexed family of marked generic points to a common
open that meets all of them preserves their distinctness. -/
theorem heightOnePointOnOpen_injective {R J : Type*} [CommRing R] {h : R}
    (q : J → HeightOnePoint R) (hq : Function.Injective q) (hh : ∀ i, h ∉ (q i).1.asIdeal) :
    Function.Injective (fun i => heightOnePointOnOpen (q i) (hh i)) := by
  intro i j he
  have he' := congrArg (fun u : HeightOnePoint (Localization.Away h) => (u.1.asIdeal).under R) he
  have hc (a : J) : ((heightOnePointOnOpen (q a) (hh a)).1.asIdeal).under R = (q a).1.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h) (Localization.Away h)
      (q a).1.isPrime (((q a).1.asIdeal.disjoint_powers_iff_notMem_of_isPrime h).mpr (hh a))
  exact hq (Subtype.ext (PrimeSpectrum.ext ((hc i).symm.trans (he'.trans (hc j)))))

universe u

/-- For finitely many distinct height-one points of an affine domain over a
perfect field of positive characteristic, one ambient principal open keeps
all the given generic points, lies inside prescribed boundary opens, and
has normal coordinate rings on all the restricted boundary divisors. -/
theorem exists_normal_boundary_open_localizations
    (k : Type*) (R : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    {J : Type*} [Finite J] (q : J → HeightOnePoint R) (hq : Function.Injective q)
    (b : ∀ j, R ⧸ (q j).1.asIdeal) (hb : ∀ j, b j ≠ 0) :
    ∃ h : R, h ≠ 0 ∧ (∀ i, h ∉ (q i).1.asIdeal) ∧
      ∀ i, b i ∣ Ideal.Quotient.mk (q i).1.asIdeal h ∧
        ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away h S],
          IsIntegrallyClosed (S ⧸ (q i).1.asIdeal.map (algebraMap R S)) := by
  let P (i : J) := (q i).1.asIdeal
  let (i : J) : (P i).IsPrime := (q i).1.isPrime
  have hn (i j : J) (hne : i ≠ j) : ¬ P i ≤ P j := by
    intro h
    have : (P i).FiniteHeight := ⟨by rw [show (P i).height = 1 from (q i).2]; simp⟩
    have he := Ideal.eq_of_le_of_height_le (P i) h (show (P j).height ≤ (P i).height by
      rw [show (P i).height = 1 from (q i).2, show (P j).height = 1 from (q j).2])
    exact hne (hq (Subtype.ext (PrimeSpectrum.ext he)))
  choose c hc hcond using fun i => exists_normalization_conductor_of_affine k (R ⧸ P i) p
  obtain ⟨h, hh, hmiss, hd⟩ := exists_common_open_inside_boundary_opens P hn (fun i => c i * b i)
    (fun i => mul_ne_zero (hc i) (hb i))
  refine ⟨h, hh, hmiss, fun i => ⟨(dvd_mul_left _ _).trans (hd i), ?_⟩⟩
  intro S _ _ _
  let B := S ⧸ (P i).map (algebraMap R S)
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ P i) (Submonoid.powers h)) B :=
    inferInstance
  have he : Algebra.algebraMapSubmonoid (R ⧸ P i) (Submonoid.powers h) =
      Submonoid.powers (Ideal.Quotient.mk (P i) h) := Submonoid.map_powers _ _
  let : IsLocalization.Away (Ideal.Quotient.mk (P i) h) B := by
    change IsLocalization (Submonoid.powers _) B
    rw [← he]
    exact hloc
  exact isIntegrallyClosed_away_of_dvd_conductor (c i) (hcond i)
    (mt Ideal.Quotient.eq_zero_iff_mem.mp (hmiss i)) ((dvd_mul_right _ _).trans (hd i)) B

/-- For finitely many distinct height-one points of an affine domain over a
perfect field of positive characteristic, one ambient principal open keeps
all the given generic points, lies inside prescribed boundary opens, and
has normal coordinate rings on all the restricted boundary divisors. -/
theorem exists_normal_boundary_open
    (k R : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    {J : Type*} [Finite J] (q : J → HeightOnePoint R) (hq : Function.Injective q)
    (b : ∀ j, R ⧸ (q j).1.asIdeal) (hb : ∀ j, b j ≠ 0) :
    ∃ h : R, h ≠ 0 ∧ (∀ i, h ∉ (q i).1.asIdeal) ∧
      ∀ i, b i ∣ Ideal.Quotient.mk (q i).1.asIdeal h ∧
        IsIntegrallyClosed (Localization.Away h ⧸
          (q i).1.asIdeal.map (algebraMap R (Localization.Away h))) := by
  obtain ⟨h, hh, hm, hd⟩ := exists_normal_boundary_open_localizations k R p q hq b hb
  exact ⟨h, hh, hm, fun i => ⟨(hd i).1, (hd i).2 (Localization.Away h)⟩⟩

end HereditaryAtomicity.AffinePerfection

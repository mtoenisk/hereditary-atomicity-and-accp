import Factorization.Descent
import HereditaryAtomicity.SemilocalTransfer
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.RingTheory.Localization.AsSubring

/-!
# Global bounded factorization from finitely many local detectors

The argument counts every occurrence which remains a nonunit in a target.
In particular, bounded factorization at every maximal localization of a
semilocal domain gives bounded factorization in the domain itself.
-/

namespace HereditaryAtomicity

universe u v w

/-- A finite family of predicates covering every occurrence of a multiset bounds
its cardinality by the sum of the filtered cardinalities. -/
theorem multiset_card_le_sum_filter_card {M : Type u} {ι : Type v} [Fintype ι]
    (P : ι → M → Prop) [∀ i, DecidablePred (P i)] (s : Multiset M)
    (hcover : ∀ a ∈ s, ∃ i, P i a) :
    s.card ≤ ∑ i, (s.filter (P i)).card := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have hs := ih (fun b hb => hcover b (Multiset.mem_cons_of_mem hb))
    obtain ⟨i, hi⟩ := hcover a (Multiset.mem_cons_self _ _)
    have hsum : 1 ≤ ∑ j : ι, if P j a then 1 else 0 := by
      calc
        1 = (if P i a then 1 else 0) := by simp [hi]
        _ ≤ ∑ j : ι, if P j a then 1 else 0 :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (if P j a then 1 else 0)) (Finset.mem_univ i)
    have hfilter (j : ι) : (Multiset.filter (P j) (a ::ₘ s)).card =
        (s.filter (P j)).card + (if P j a then 1 else 0) := by
      by_cases h : P j a <;> simp [h]
    simp only [Multiset.card_cons, hfilter, Finset.sum_add_distrib]
    omega

/-- Finitely many target factorization bounds descend when their maps jointly
reflect units. No single target map has to reflect units. -/
theorem hasBoundedFactorizations_of_finite_maps
    {R : Type u} [CommMonoid R] {ι : Type v} [Fintype ι]
    {A : ι → Type w} [∀ i, CommMonoid (A i)] (f : ∀ i, R →* A i)
    (hdetect : ∀ a : R, ¬ IsUnit a → ∃ i, ¬ IsUnit (f i a))
    (x : R) (hbf : ∀ i, Factorization.HasBoundedFactorizations (f i x)) :
    Factorization.HasBoundedFactorizations x := by
  classical
  choose N hN using hbf
  refine ⟨∑ i, N i, fun s hs hp => ?_⟩
  apply (multiset_card_le_sum_filter_card (fun i a => ¬ IsUnit (f i a)) s
    (fun a ha => hdetect a (hs a ha))).trans
  apply Finset.sum_le_sum
  intro i _
  have h := hN i ((s.filter (fun a => ¬ IsUnit (f i a))).map (f i))
    (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
      exact (Multiset.mem_filter.mp ha).2)
    ((Factorization.associated_prod_map_filter_nonunits (f i) s).trans (hp.map (f i)))
  simpa only [Multiset.card_map] using h

/-- A semilocal domain is BF if every maximal localization is BF. -/
theorem isBFDomain_of_maximal_localizations
    {R : Type u} [CommRing R] [IsDomain R] [Finite (MaximalSpectrum R)]
    (hlocal : ∀ M : MaximalSpectrum R,
      Factorization.IsBFDomain (Localization.AtPrime M.asIdeal)) :
    Factorization.IsBFDomain R := by
  classical
  let : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  intro x hx
  refine hasBoundedFactorizations_of_finite_maps
    (fun M : MaximalSpectrum R =>
      (algebraMap R (Localization.AtPrime M.asIdeal)).toMonoidHom) ?_ x ?_
  · intro a ha
    obtain ⟨M, hM, hle⟩ := (Ideal.span ({a} : Set R)).exists_le_maximal
      (fun h => ha (Ideal.span_singleton_eq_top.mp h))
    have haM : a ∈ M := hle (Ideal.subset_span rfl)
    refine ⟨⟨M, hM⟩, ?_⟩
    intro hu
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime M) M a).mp hu haM
  · intro M
    apply hlocal M (algebraMap R (Localization.AtPrime M.asIdeal) x)
    exact fun h => hx ((IsLocalization.injective (Localization.AtPrime M.asIdeal)
      M.asIdeal.primeCompl_le_nonZeroDivisors) (h.trans (map_zero _).symm))

/-- Semilocal hereditary atomicity upgrades the preceding local BF criterion
all the way to hereditary BF. -/
theorem hereditarilyBF_of_maximal_localizations
    {R : Type u} [CommRing R] [IsDomain R] [Finite (MaximalSpectrum R)]
    (hR : Factorization.IsHereditarilyAtomic R)
    (hlocal : ∀ M : MaximalSpectrum R,
      Factorization.IsBFDomain (Localization.AtPrime M.asIdeal)) :
    Factorization.IsHereditarilyBF R :=
  semilocal_hereditarilyBF hR (isBFDomain_of_maximal_localizations hlocal)

/-- The local-to-global BF criterion also accepts literal localization subrings
inside any specified fraction field. -/
theorem isBFDomain_of_embedded_maximal_localizations
    (R : Type u) [CommRing R] [IsDomain R] [Finite (MaximalSpectrum R)]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (hlocal : ∀ M : MaximalSpectrum R, Factorization.IsBFDomain
      (Localization.subalgebra.ofField K M.asIdeal.primeCompl
        M.asIdeal.primeCompl_le_nonZeroDivisors)) :
    Factorization.IsBFDomain R := by
  apply isBFDomain_of_maximal_localizations
  intro M
  exact (Factorization.isBFDomain_ringEquiv_iff
    (IsLocalization.algEquiv M.asIdeal.primeCompl (Localization.AtPrime M.asIdeal)
      (Localization.subalgebra.ofField K M.asIdeal.primeCompl
        M.asIdeal.primeCompl_le_nonZeroDivisors)).toRingEquiv).mp (hlocal M)

end HereditaryAtomicity

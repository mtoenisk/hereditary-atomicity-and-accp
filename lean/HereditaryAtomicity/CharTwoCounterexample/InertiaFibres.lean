import HereditaryAtomicity.CharTwoCounterexample.CriticalFibres
import Mathlib.RingTheory.Polynomial.Morse
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Inertia on roots at a finite branch value

For the ordinary cover one label has a single double root after specialization and the
other labels have simple roots. Comparing the sets of roots before and after
reduction bounds the possible permutation induced by an inertia element.
-/

namespace HereditaryAtomicity.CharTwoCounterexample

open Polynomial
open scoped Polynomial

namespace OrdinaryCover

/-- For the line map given by the polynomial f, the ramification index at X = r
is exactly the root multiplicity of f(X) - f(r). -/
theorem ramificationIdx_polynomial_map {K : Type*} [Field K] (f : K[X]) (r : K)
    (hneq : f - C (f.eval r) ≠ 0) :
    letI : Algebra K[X] K[X] := (aeval f : K[X] →ₐ[K] K[X]).toRingHom.toAlgebra
    (Ideal.span {X - C r} : Ideal K[X]).ramificationIdx K[X] =
      (f - C (f.eval r)).rootMultiplicity r := by
  let : Algebra K[X] K[X] := (aeval f : K[X] →ₐ[K] K[X]).toRingHom.toAlgebra
  let p : Ideal K[X] := Ideal.span {X - C (f.eval r)}
  let q : Ideal K[X] := Ideal.span {X - C r}
  let : q.IsPrime := by
    change (Ideal.span {X - C r}).IsPrime
    rw [← ker_evalRingHom]
    exact RingHom.ker_isPrime _
  let : q.LiesOver p := by
    rw [Ideal.liesOver_iff]
    ext g
    change g ∈ Ideal.span {X - C (f.eval r)} ↔ aeval f g ∈ Ideal.span {X - C r}
    simp only [← ker_evalRingHom, RingHom.mem_ker, coe_evalRingHom, ← comp_eq_aeval, eval_comp]
  have hm : p.map (algebraMap K[X] K[X]) = Ideal.span {f - C (f.eval r)} := by
    change Ideal.map (aeval f).toRingHom (Ideal.span {X - C (f.eval r)}) = _
    simp [Ideal.map_span]
  have hp : p.map (algebraMap K[X] K[X]) ≠ ⊥ := by rwa [hm, Ne, Ideal.span_singleton_eq_bot]
  change q.ramificationIdx K[X] = _
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx' p q hp]
  apply Ideal.ramificationIdx'_spec
  · rw [hm]
    change Ideal.span _ ≤ (Ideal.span {X - C r}) ^ _
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
    exact pow_rootMultiplicity_dvd _ _
  · rw [hm]
    change ¬ Ideal.span _ ≤ (Ideal.span {X - C r}) ^ _
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
    exact pow_rootMultiplicity_not_dvd hneq _

/-- Computing the local index by clearing a unit denominator. This also applies
on the punctured line at a point r ≠ 0, where the coordinate X is invertible. -/
theorem ramificationIdx_local_fraction {K R S : Type*} [Field K] [CommRing R]
    [CommRing S] [IsDedekindDomain S] [IsLocalRing S] [Algebra R S] [Algebra K[X] S]
    (r : K) (u : R) (d : S) (g : K[X]) (hg : g ≠ 0) (hd : IsUnit d)
    [hpoint : (Ideal.span {X - C r} : Ideal K[X]).IsPrime]
    [IsLocalization.AtPrime S (Ideal.span {X - C r} : Ideal K[X])]
    [hover : (IsLocalRing.maximalIdeal S).LiesOver (Ideal.span {u})]
    (hnum : algebraMap R S u * d = algebraMap K[X] S g) :
    (IsLocalRing.maximalIdeal S).ramificationIdx R = g.rootMultiplicity r := by
  let q : Ideal K[X] := Ideal.span {X - C r}
  let m := IsLocalRing.maximalIdeal S
  let : q.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C r)
  have hinj : Function.Injective (algebraMap K[X] S) :=
    IsLocalization.injective S q.primeCompl_le_nonZeroDivisors
  have hn : algebraMap R S u ≠ 0 := by
    intro hzero
    apply hg
    apply hinj
    rw [← hnum, hzero, zero_mul, map_zero]
  have hp : (Ideal.span {u}).map (algebraMap R S) ≠ ⊥ := by
    simpa [Ideal.map_span] using hn
  have horder (n : ℕ) :
      (Ideal.span {u}).map (algebraMap R S) ≤ m ^ n ↔ (X - C r) ^ n ∣ g := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
      ← Ideal.mul_unit_mem_iff_mem _ hd, hnum]
    change g ∈ (m ^ n).under K[X] ↔ _
    rw [IsLocalization.AtPrime.under_maximalIdeal_pow q S n]
    change g ∈ (Ideal.span {X - C r}) ^ n ↔ _
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx' (Ideal.span {u}) m hp]
  exact Ideal.ramificationIdx'_spec ((horder _).2 (pow_rootMultiplicity_dvd _ _))
    (fun h => pow_rootMultiplicity_not_dvd hg r ((horder _).1 h))

end OrdinaryCover

private theorem card_multiset_le_distinct_add {X : Type*} [DecidableEq X]
    (s : Multiset X) (a : X) (k : ℕ)
    (h : ∀ x, s.count x ≤ 1 + if x = a then k else 0) :
    s.card ≤ s.toFinset.card + k := by
  have hle : s ≤ s.toFinset.val + Multiset.replicate k a := by
    apply Multiset.le_iff_count.mpr
    intro x
    by_cases hx : x ∈ s
    · have hone : s.toFinset.val.count x = 1 :=
        Multiset.count_eq_one_of_mem s.toFinset.nodup (Multiset.mem_toFinset.mpr hx)
      rw [Multiset.count_add, hone, Multiset.count_replicate]
      simpa [eq_comm] using h x
    · simp [Multiset.count_eq_zero.mpr hx]
  rw [Multiset.card_toFinset]
  simpa using Multiset.card_le_card hle

section Specialization

variable {R S G : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    [Group G] [MulSemiringAction G S] [SMulCommClass G R S]

/-- If the reductions of a monic split polynomial have multiplicity at most
one except at r, whose multiplicity is at most 1 + k, then at most k distinct
roots can be lost upon reduction. -/
theorem ncard_rootSet_le_specialized_add {f : R[X]} (hm : f.Monic)
    (hs : (f.map (algebraMap R S)).Splits) (P : Ideal S) [P.IsPrime] [DecidableEq (S ⧸ P)] (r : S ⧸ P) (k : ℕ)
    (hmult : ∀ x : S ⧸ P, (f.map (algebraMap R (S ⧸ P))).rootMultiplicity x ≤
      1 + if x = r then k else 0) :
    (f.rootSet S).ncard ≤ (f.rootSet (S ⧸ P)).ncard + k := by
  classical
  let g := f.map (algebraMap R (S ⧸ P))
  have hsplit : g.Splits := by
    have hs' := hs.map (Ideal.Quotient.mk P)
    simpa [g, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] using hs'
  have hdeg : g.natDegree = f.natDegree := hm.natDegree_map _
  have hcard := card_multiset_le_distinct_add g.roots r k (fun x => by
    simpa [Polynomial.count_roots] using hmult x)
  rw [rootSet_def f (S ⧸ P), Set.ncard_coe_finset, aroots_def]
  exact (ncard_rootSet_le f S).trans
    ((hdeg.symm.trans hsplit.natDegree_eq_card_roots).le.trans hcard)

/-- All inertia elements fix the sheets of a polynomial with only simple
roots in the residue fibre. -/
theorem toPermHom_eq_one_of_simple_fibre {f : R[X]} (hm : f.Monic)
    (hs : (f.map (algebraMap R S)).Splits) (P : Ideal S) [P.IsPrime]
    (hmult : ∀ x : S ⧸ P, (f.map (algebraMap R (S ⧸ P))).rootMultiplicity x ≤ 1)
    (g : G) (hg : g ∈ P.inertia G) : MulAction.toPermHom G (f.rootSet S) g = 1 := by
  classical
  let π := Ideal.Quotient.mkₐ R P
  have him : π '' f.rootSet S = f.rootSet (S ⧸ P) :=
    hs.image_rootSet_of_map_ne_zero π (hm.map _).ne_zero
  have hcard : (f.rootSet S).ncard ≤ (f.rootSet (S ⧸ P)).ncard := by
    simpa using ncard_rootSet_le_specialized_add hm hs P 0 0 (by simpa using hmult)
  have hinj : Set.InjOn π (f.rootSet S) := by
    exact Set.injOn_of_ncard_image_eq
      (le_antisymm (Set.ncard_image_le (f.rootSet_finite S)) (him.symm ▸ hcard)) (f.rootSet_finite S)
  apply Equiv.ext
  intro x
  apply Subtype.ext
  apply hinj (g • x).property x.property
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (hg x)

/-- At a finite branch value with a unique double root, the permutation of
the actual sheets is either the identity or a transposition. -/
theorem toPermHom_eq_one_or_isSwap_of_one_double {f : R[X]} [DecidableEq (f.rootSet S)]
    (hm : f.Monic) (hs : (f.map (algebraMap R S)).Splits) (P : Ideal S) [P.IsPrime]
    (r : S ⧸ P) (hdouble : (f.map (algebraMap R (S ⧸ P))).rootMultiplicity r ≤ 2)
    (hsimple : ∀ x : S ⧸ P, x ≠ r → (f.map (algebraMap R (S ⧸ P))).rootMultiplicity x ≤ 1)
    (g : G) (hg : g ∈ P.inertia G) :
    MulAction.toPermHom G (f.rootSet S) g = 1 ∨ (MulAction.toPermHom G (f.rootSet S) g).IsSwap := by
  classical
  apply hs.toPermHom_apply_eq_one_or_isSwap_of_ncard_le_of_mem_inertia P _ g hg
  apply ncard_rootSet_le_specialized_add hm hs P r 1
  intro x
  by_cases h : x = r
  · simpa [h] using hdouble
  · simpa [h] using hsimple x h

/-- An action on the joint splitting field is detected on the integral roots
of its factors. The inclusion of the integral model into the splitting
field must intertwine the two actions. -/
theorem eq_one_of_fixes_roots_of_joint_splitting_field
    {K L ι : Type*} [Field K] [Field L] [Algebra R K] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [Algebra S L] [IsScalarTower R S L] [Fintype ι]
    [MulSemiringAction G L] [SMulCommClass G K L] [FaithfulSMul G L]
    (f : ι → R[X]) (hm : ∀ i, (f i).Monic) (hs : ∀ i, ((f i).map (algebraMap R S)).Splits)
    [IsSplittingField K L (∏ i, (f i).map (algebraMap R K))]
    (hequiv : ∀ σ : G, ∀ x : S, algebraMap S L (σ • x) = σ • algebraMap S L x)
    (σ : G) (hσ : ∀ i, MulAction.toPermHom G ((f i).rootSet S) σ = 1) : σ = 1 := by
  classical
  let p := ∏ i, (f i).map (algebraMap R K)
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ((hm i).map _).ne_zero
  have hfix (x : L) (hx : x ∈ p.rootSet L) : σ • x = x := by
    rw [show p.rootSet L = ⋃ i ∈ (Finset.univ : Finset ι),
      ((f i).map (algebraMap R K)).rootSet L from rootSet_prod _ _ hp] at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨_, hi⟩ := Set.mem_iUnion.mp hi
    rw [rootSet_map] at hi
    let inc := IsScalarTower.toAlgHom R S L
    have him := (hs i).image_rootSet_of_map_ne_zero inc ((hm i).map _).ne_zero
    obtain ⟨y, hy, rfl⟩ := him.symm ▸ hi
    have hey := Equiv.congr_fun (hσ i) (⟨y, hy⟩ : (f i).rootSet S)
    have hyσ : σ • y = y := congrArg Subtype.val hey
    exact (hequiv σ y).symm.trans (congrArg (algebraMap S L) hyσ)
  have hall := (Algebra.forall_mem_adjoin_smul_eq_self_iff (R := K) (p.rootSet L) σ).mpr hfix
  rw [IsSplittingField.adjoin_rootSet L p] at hall
  exact eq_of_smul_eq_smul fun x : L => by simpa using hall x (Algebra.mem_top)

/-- A nontrivial inertia group acting faithfully on the joint sheets gives
an isolated transposition on the unique label with a double root. -/
theorem exists_isolated_transposition_of_one_double [DecidableEq S] {ι : Type*} (f : ι → R[X])
    (hm : ∀ i, (f i).Monic) (hs : ∀ i, ((f i).map (algebraMap R S)).Splits)
    (P : Ideal S) [P.IsPrime] (i : ι) (r : S ⧸ P)
    (hd : ((f i).map (algebraMap R (S ⧸ P))).rootMultiplicity r ≤ 2)
    (hrest : ∀ x : S ⧸ P, x ≠ r → ((f i).map (algebraMap R (S ⧸ P))).rootMultiplicity x ≤ 1)
    (hothers : ∀ j, j ≠ i → ∀ x : S ⧸ P,
      ((f j).map (algebraMap R (S ⧸ P))).rootMultiplicity x ≤ 1)
    (hfaithful : ∀ σ : G, (∀ j, MulAction.toPermHom G ((f j).rootSet S) σ = 1) → σ = 1)
    (hI : ∃ σ : G, σ ∈ P.inertia G ∧ σ ≠ 1) :
    ∃ σ : G, σ ∈ P.inertia G ∧ (MulAction.toPermHom G ((f i).rootSet S) σ).IsSwap ∧
      ∀ j, j ≠ i → MulAction.toPermHom G ((f j).rootSet S) σ = 1 := by
  classical
  obtain ⟨σ, hσ, hne⟩ := hI
  have hfix (j : ι) (hj : j ≠ i) : MulAction.toPermHom G ((f j).rootSet S) σ = 1 :=
    toPermHom_eq_one_of_simple_fibre (hm j) (hs j) P (hothers j hj) σ hσ
  refine ⟨σ, hσ, ?_, hfix⟩
  apply (toPermHom_eq_one_or_isSwap_of_one_double (hm i) (hs i) P r hd hrest σ hσ).resolve_left
  intro hi
  apply hne (hfaithful σ ?_)
  intro j
  by_cases hj : j = i
  · subst j
    exact hi
  · exact hfix j hj

end Specialization

end HereditaryAtomicity.CharTwoCounterexample

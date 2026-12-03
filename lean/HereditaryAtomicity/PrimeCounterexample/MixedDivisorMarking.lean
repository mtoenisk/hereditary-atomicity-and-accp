import HereditaryAtomicity.PrimeCounterexample.MixedZeroOrders
import HereditaryAtomicity.PrimeCounterexample.DivisorCutoff
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Data.Finsupp.Encodable

/-! # Finite protection lists for mixed affine prime divisors

List the nonzero polynomials of the original prime-field seed. At round i
protect all codimension-one components of the first i+1 zero loci. Each
nonzero element of a later integral affine stage divides an original seed
polynomial. Thus one finite cutoff protects *all* of its later zeros.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedDivisorMarking

attribute [local instance] MvPolynomial.algebraMvPolynomial

open AffinePerfection MixedZeroOrders MixedAffineFormula MixedDivisorDegree MixedHeightOne

variable {S A B : Type*} [CommRing S] [Nontrivial S] [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Algebra S A] [FaithfulSMul S A]

/-- A concrete choice of the prime-field seed list in any finite dimension. -/
def seedEnumeration (n : ℕ) (k : Type*) [Field k] [Countable k] : ℕ → Seed (Fin n) k := by
  letI : Countable (Seed (Fin n) k) := AddMonoidAlgebra.coeff_injective.countable
  exact (exists_surjective_nat _).choose

theorem seedEnumeration_surjective (n : ℕ) (k : Type*) [Field k] [Countable k] :
    Function.Surjective (seedEnumeration n k) := by
  let : Countable (Seed (Fin n) k) := AddMonoidAlgebra.coeff_injective.countable
  exact (exists_surjective_nat _).choose_spec

/-- The finite set of all codimension-one components of one nonzero seed hypersurface. -/
def seedZeros (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Algebra S A] [FaithfulSMul S A] (u : S) : Finset (HeightOnePoint A) := by
  classical
  if h : u = 0 then exact ∅ else
    letI : Finite (Zeros (algebraMap S A u)) :=
      finite_zeros ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective S A)).mpr h)
    letI := Fintype.ofFinite (Zeros (algebraMap S A u))
    exact Finset.univ.image (fun P : Zeros (algebraMap S A u) => P.val)

omit [Nontrivial S] in
theorem mem_seedZeros (P : HeightOnePoint A) (u : S) :
    P ∈ seedZeros A u ↔ u ≠ 0 ∧ algebraMap S A u ∈ P.val.asIdeal := by
  classical
  by_cases h : u = 0
  · simp [seedZeros,h]
  · simp only [seedZeros, dite_eq_right h, and_iff_right h, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨q,hq⟩ => hq ▸ q.property, fun hP => ⟨⟨P,hP⟩,rfl⟩⟩

/-- A genuine finite interpolation request. In the geometric model each entry
is an irreducible divisor, even when that divisor has infinitely many points. -/
def marked (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Algebra S A] [FaithfulSMul S A] (u : ℕ → S) (i : ℕ) : Finset (HeightOnePoint A) := by
  classical
  exact (Finset.range (i+1)).biUnion (fun n => seedZeros A (u n))

omit [Nontrivial S] in
theorem mem_marked (u : ℕ → S) (i : ℕ) (P : HeightOnePoint A) :
    P ∈ marked A u i ↔ ∃ n ≤ i, u n ≠ 0 ∧ algebraMap S A (u n) ∈ P.val.asIdeal := by
  classical
  simp [marked, mem_seedZeros]

omit [IsNoetherianRing A] [FaithfulSMul S A] in
/-- Integral elements have a nonzero multiple in the original seed. The
extension can be infinite, as happens after passing to the final constants. -/
theorem exists_seed_multiple (f : A) (hf : f ≠ 0) (hint : IsIntegral S f) :
    ∃ u : S, u ≠ 0 ∧ f ∣ algebraMap S A u := by
  let I := Ideal.span {f}
  have h := I.under_ne_bot_of_integral_mem hf (Ideal.subset_span (Set.mem_singleton _)) hint
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨u, hu0, Ideal.mem_span_singleton.mp hu⟩

omit [IsNoetherianRing A] [FaithfulSMul S A] in
/-- Every zero of f in any later model is marked as soon as this one seed
polynomial is listed. No degree bound or finiteness of closed points enters. -/
theorem capture (u : ℕ → S) (hu : Function.Surjective u) (f : A) (hf : f ≠ 0)
    (hint : IsIntegral S f) : ∃ n : ℕ, ∀ i ≥ n, ∀ (B : Type*) [CommRing B] [IsDomain B]
      [IsNoetherianRing B] [Algebra S B] [FaithfulSMul S B] (j : A →ₐ[S] B)
      (P : HeightOnePoint B), j f ∈ P.val.asIdeal → P ∈ marked B u i := by
  obtain ⟨b,hb,hd⟩ := exists_seed_multiple f hf hint
  obtain ⟨n,hn⟩ := hu b
  refine ⟨n, fun i hi B _ _ _ _ _ j P hP => (mem_marked u i P).mpr ⟨n,hi,hn ▸ hb, ?_⟩⟩
  rw [hn, ← j.commutes]
  exact P.val.asIdeal.mem_of_dvd (map_dvd j hd) hP

/-- Under constant extension, integrality over the prime-field polynomial seed
continues to hold, including when the new constant field is infinite algebraic. -/
theorem integral_polynomial_constants {k l ι : Type*} [Field k] [Field l] [Algebra k l]
    [Algebra.IsIntegral k l] : Algebra.IsIntegral (MvPolynomial ι k) (MvPolynomial ι l) :=
  ⟨fun _ => MvPolynomial.isIntegral_iff_isIntegral_coeff.mpr fun _ => Algebra.IsIntegral.isIntegral _⟩

/-- Every geometric stage finite over the final-constant polynomial seed is
integral over the original prime-field polynomial seed. -/
theorem integral_stage_over_original {k l ι B : Type*} [Field k] [Field l] [Algebra k l]
    [Algebra.IsIntegral k l] [CommRing B] [Algebra (Seed ι k) B] [Algebra (Seed ι l) B]
    [IsScalarTower (Seed ι k) (Seed ι l) B] [Module.Finite (Seed ι l) B] :
    Algebra.IsIntegral (Seed ι k) B := by
  have := integral_polynomial_constants (ι := ι) (k := k) (l := l)
  exact Algebra.IsIntegral.trans (Seed ι l)

omit [Nontrivial S] in
/-- The list uses only equations in the old seed, so all conjugate components
are marked together. This applies in particular to Frobenius orbits. -/
theorem marked_stable (u : ℕ → S) (i : ℕ) (σ : A ≃ₐ[S] A)
    (P Q : HeightOnePoint A) (h : Q.val.asIdeal = P.val.asIdeal.comap σ.toRingHom) :
    Q ∈ marked A u i ↔ P ∈ marked A u i := by
  simp [mem_marked, h, Ideal.mem_comap]

end HereditaryAtomicity.PrimeCounterexample.MixedDivisorMarking

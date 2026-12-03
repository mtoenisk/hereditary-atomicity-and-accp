import HereditaryAtomicity.AdditiveLengthCriteria
import HereditaryAtomicity.CharTwoCounterexample.Seed
import HereditaryAtomicity.CharTwoCounterexample.StageUnion
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# The fixed-prime-field curve seed

The endpoint is the coordinate of the affine line. Its zero fibre stays
rational after any extension of constants, and the normalized pole size of
a polynomial is eight times its degree.
-/

noncomputable section

open Polynomial
open scoped Polynomial

namespace HereditaryAtomicity.PrimeCounterexample.CurveSeed

/-- The arithmetic stage before the first split or ordinary step. -/
abbrev Ring (p : ℕ) := (ZMod p)[X]

/-- The prime-field curve starts at the polynomial coordinate itself. -/
abbrev endpoint (p : ℕ) : Ring p := X

variable (p : ℕ) [Fact p.Prime]

/-- Pole size on the affine line, normalized to eight on the endpoint. -/
def size : NonnegativeAdditiveLength (Ring p) where
  degree f := 8 * f.natDegree
  nonneg _ _ := by positivity
  map_mul _ _ hf hg := by rw [natDegree_mul hf hg, Nat.cast_add, mul_add]

@[simp] theorem size_endpoint : (size p).degree (endpoint p) = 8 := by
  simp [size, endpoint]

local instance : DecidableEq (RatFunc (ZMod p)) := Classical.decEq _

/-- At the actual rational infinity the discrete valuation computes this size. -/
theorem size_eq_pole (f : Ring p) (hf : f ≠ 0) :
    (size p).degree f = 8 * ((WithZero.log (RatFunc.inftyValuation (ZMod p)
      (algebraMap (Ring p) (RatFunc (ZMod p)) f)) : ℤ) : ℝ) := by
  classical
  rw [CharTwoCounterexample.Seed.poleSize_eq_natDegree _ f hf]
  simp [size]

theorem size_zero_iff (f : Ring p) :
    (size p).degree f = 0 ↔ ∃ c : ZMod p, C c = f := by
  constructor
  · intro hf
    have h : f.natDegree = 0 := by simpa [size] using hf
    exact ⟨_, (eq_C_of_natDegree_eq_zero h).symm⟩
  · rintro ⟨c, rfl⟩
    simp [size]

/-- The degree-zero hypothesis of the hereditary atomicity criterion at the seed. -/
theorem integral_of_size_zero {f : Ring p} (hf : (size p).degree f = 0) :
    IsIntegral (ZMod p) f := by
  obtain ⟨c, rfl⟩ := (size_zero_iff p f).mp hf
  exact isIntegral_algebraMap

/-- The units of the actual seed are exactly its nonzero scalars. -/
theorem isUnit_iff (f : Ring p) :
    IsUnit f ↔ ∃ c : ZMod p, c ≠ 0 ∧ C c = f := by
  simp only [Polynomial.isUnit_iff, isUnit_iff_ne_zero]

/-- The full algebraic constant field of the fraction field is the prime field. -/
theorem isAlgebraic_iff_constant (f : RatFunc (ZMod p)) :
    IsAlgebraic (ZMod p) f ↔ ∃ c : ZMod p, f = RatFunc.C c := by
  constructor
  · intro hf
    by_contra h
    exact (f.transcendental_of_ne_C h) hf
  · rintro ⟨c, rfl⟩
    exact isAlgebraic_algebraMap _

/-- The initial normal affine ring has Krull dimension and absolute
transcendence degree one. -/
theorem normal_dimension_trdeg :
    IsIntegrallyClosed (Ring p) ∧ ringKrullDim (Ring p) = 1 ∧
      Algebra.trdeg (ZMod p) (FractionRing (Ring p)) = 1 :=
  ⟨inferInstance, CharTwoCounterexample.StageUnion.polynomialIntegral_ringKrullDim_eq_one
    (ZMod p) (Ring p) Function.injective_id,
    CharTwoCounterexample.StageUnion.polynomialIntegral_fractionRing_trdeg
      (ZMod p) (Ring p) Function.injective_id⟩

/-- The coordinate remains simple at its zero after every constant extension.
Its nonzero differential also makes the initial critical set empty. -/
theorem endpoint_derivative (k : Type*) [Field k] [Algebra (ZMod p) k] :
    ((endpoint p).map (algebraMap (ZMod p) k)).derivative = 1 := by
  simp [endpoint]

/-- After extension of constants the zero fibre is the single reduced
rational point. Evaluation at zero gives its coordinate ring. -/
def zeroFibre (k : Type*) [Field k] [Algebra (ZMod p) k] :
    (k[X] ⧸ Ideal.span ({(endpoint p).map (algebraMap (ZMod p) k)} : Set k[X])) ≃ₐ[k] k := by
  refine (Ideal.quotientEquivAlgOfEq k ?_).trans (quotientSpanXSubCAlgEquiv (0 : k))
  simp [endpoint]

/-- The seed has only finitely many closed points of bounded residue degree.
A generator for each ideal is encoded by its first `d+1` coefficients. -/
theorem finite_closed_points_of_degree_le (d : ℕ) :
    {P : Ideal (Ring p) | P.IsMaximal ∧
      Module.finrank (ZMod p) (Ring p ⧸ P) ≤ d}.Finite := by
  classical
  let spanCoeffs (c : Fin (d + 1) → ZMod p) : Ideal (Ring p) :=
    Ideal.span {ofFn (d + 1) c}
  refine (Set.finite_range spanCoeffs).subset ?_
  intro P hP
  let g : Ring p := Submodule.IsPrincipal.generator P
  have hspan : Ideal.span {g} = P := Ideal.span_singleton_generator P
  have hd : g.natDegree ≤ d := calc
    g.natDegree = Module.finrank (ZMod p) (Ring p ⧸ Ideal.span {g}) :=
      finrank_quotient_span_eq_natDegree.symm
    _ = Module.finrank (ZMod p) (Ring p ⧸ P) :=
      congrArg (fun J : Ideal (Ring p) => Module.finrank (ZMod p) (Ring p ⧸ J)) hspan
    _ ≤ d := hP.2
  exact ⟨toFn (d + 1) g, by simpa [spanCoeffs,
    ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hd)] using hspan⟩

variable (B : Type*) [CommRing B] [Algebra (Ring p) B]

/-- The closed points of a later stage above protected points of the seed. -/
def pointsOverDegreeLE (d : ℕ) : Set (Ideal B) :=
  {Q | ∃ P : Ideal (Ring p), P.IsMaximal ∧ Module.finrank (ZMod p) (Ring p ⧸ P) ≤ d ∧
    Q ∈ P.primesOver B}

/-- Every finite stage has only finitely many points above the bounded-degree
list, even if their residue degrees at this stage are large. -/
theorem finite_pointsOverDegreeLE [Module.Finite (Ring p) B] (d : ℕ) :
    (pointsOverDegreeLE p B d).Finite := by
  have h := (finite_closed_points_of_degree_le p d).biUnion
    (fun P _ => Algebra.QuasiFinite.finite_primesOver (S := B) P)
  apply h.subset
  rintro Q ⟨P, hmax, hdeg, hQP⟩
  exact Set.mem_iUnion₂.mpr ⟨P, ⟨hmax, hdeg⟩, hQP⟩

/-- The residue degree on the seed supplies one threshold valid for all
lifts of that closed point, independent of their stage or residue degree. -/
theorem mem_pointsOverDegreeLE_of_liesOver {P : Ideal (Ring p)} [P.IsMaximal]
    {Q : Ideal B} [Q.IsPrime] [Q.LiesOver P] {d : ℕ}
    (hd : Module.finrank (ZMod p) (Ring p ⧸ P) ≤ d) :
    Q ∈ pointsOverDegreeLE p B d :=
  ⟨P, inferInstance, hd, inferInstance, inferInstance⟩

/-- Every closed point of a finite stage has a base degree. All subsequent
lifts of the same base point enter the protected set by that single round. -/
theorem exists_cutoff_for_lifts [Module.Finite (Ring p) B] (Q : Ideal B) [Q.IsMaximal] :
    ∃ d : ℕ, ∀ (E : Type*) [CommRing E] [Algebra (Ring p) E]
      (U : Ideal E) [U.IsPrime] [U.LiesOver (Q.under (Ring p))],
      ∀ i ≥ d, U ∈ pointsOverDegreeLE p E i := by
  refine ⟨Module.finrank (ZMod p) (Ring p ⧸ Q.under (Ring p)), ?_⟩
  intro E _ _ U _ _ i hi
  exact mem_pointsOverDegreeLE_of_liesOver p E (P := Q.under (Ring p)) hi

end HereditaryAtomicity.PrimeCounterexample.CurveSeed

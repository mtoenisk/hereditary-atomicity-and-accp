import HereditaryAtomicity.PrimeCounterexample.MixedIncidenceCharts
import HereditaryAtomicity.PrimeCounterexample.OrdinaryBasisSize
import HereditaryAtomicity.PrimeCounterexample.CurveFirstStep

/-!
# The finite normalized mixed ordinary successor

The primitive boundary side makes the full displayed presentation a
domain. Its signed basis, pole classes, unique boundary place and smooth
height-one loci describe the same affine ring, which is already normal.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrdinarySuccessor

open scoped TensorProduct Polynomial WithZero
open Polynomial IsDedekindDomain OrdinaryPresentation MixedOrdinary

/-- Coefficients and exponents of one ordinary move. Constant extension
maps its old coordinates and keeps every tag in its designated slot. -/
structure Data (A ι : Type*) where
  e : A
  b : A
  tag : ι → A
  slot : ι → ℕ
  N : ℕ
  m : ℕ
  n : ℕ

namespace Data

variable {A ι : Type*} [CommRing A] [Fintype ι] (D : Data A ι)

def map {B : Type*} [CommRing B] (f : A →+* B) : Data B ι :=
  ⟨f D.e, f D.b, f ∘ D.tag, D.slot, D.N, D.m, D.n⟩

def tail {k : Type*} [CommRing k] [Algebra k A] (c : Fin 4 → k) : A[X] :=
  taggedTail D.tag D.slot (c 0) (c 1) (c 2) (c 3)

abbrev Next {k : Type*} [CommRing k] [Algebra k A] (c : Fin 4 → k) :=
  Ring D.e (D.b^D.N) (D.tail c) D.m D.n

/-- The boundary polynomial is computed in the old fraction field. -/
def eliminant {k K : Type*} [CommRing k] [Algebra k A] [Field K] [Algebra A K]
    (c : Fin 4 → k) : K[X] :=
  ratioEliminant (algebraMap A K D.e) (algebraMap A K (D.b^D.N))
    ((D.tail c).map (algebraMap A K)) D.m D.n

/-- Numerical and tag separation conditions, independent of the coefficients. -/
structure Admissible (p : ℕ) : Prop where
  pow_pos : 0 < D.N
  m_pos : 0 < D.m
  six_lt : 6 < D.n
  tame : ¬ p ∣ D.m
  prime : (D.m+D.n).Prime
  ne_char : p ≠ D.m+D.n
  slot_injective : Function.Injective D.slot
  slot_pos : ∀ j, 0 < D.slot j
  slot_lt : ∀ j, D.slot j < D.n

/-- Conditions on the old discrete boundary valuation used by the primitive
Newton side. The coefficient side includes the transverse constant term. -/
structure Boundary {k K V : Type*} [Field k] [Algebra k A] [Field K] [Algebra A K]
    [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]
    (v : HeightOneSpectrum V) : Prop where
  pole_pos : 0 < (v.valuation K (algebraMap A K D.e)).log
  pole_bound : D.m * (v.valuation K (algebraMap A K D.e)).log.natAbs < D.m+D.n
  side : ∀ c : Fin 4 → k, OrdinaryInfinity.CoefficientSide (v.valuation K)
    (algebraMap A K D.e) (algebraMap A K (D.b^D.N)) ((D.tail c).map (algebraMap A K)) D.m D.n

/-- A normal affine successor carries its actual finite free presentation
and the full boundary normalization, including the unique geometric place. -/
structure NormalStep {k K V : Type*} [Field k] [Algebra k A] [Field K] [Algebra A K]
    [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]
    (v : HeightOneSpectrum V) (c : Fin 4 → k) : Prop where
  domain : IsDomain (D.Next c)
  normal : IsIntegrallyClosed (D.Next c)
  finite : Module.Finite A (D.Next c)
  free : Module.Free A (D.Next c)
  rank : Module.finrank A (D.Next c) = D.m + D.n
  smooth_height_one : ∀ Q : PrimeSpectrum (D.Next c), Q.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k Q.asIdeal
  separable : Algebra.IsSeparable K (AdjoinRoot (D.eliminant (K := K) c))
  generic_rank : Module.finrank K (AdjoinRoot (D.eliminant (K := K) c)) = D.m+D.n
  boundary : let L := AdjoinRoot (D.eliminant (K := K) c)
    ∃ q : v.asIdeal.primesOver (integralClosure V L), q.1.ramificationIdx V = D.m+D.n ∧
      q.1.inertiaDeg V = 1 ∧ ∀ q' : v.asIdeal.primesOver (integralClosure V L), q' = q
  coordinate_poles : ∃ u : Valuation (D.Next c) ℤᵐ⁰,
    OrdinaryBasisSize.PoleClasses (A := A) u (endpoint D.e (D.b^D.N) (D.tail c) D.m D.n)
      (ratio D.e (D.b^D.N) (D.tail c) D.m D.n) D.m D.n ∧
    (∀ a : A, u (algebraMap A _ a) = v.valuation K (algebraMap A K a) ^ (D.m+D.n)) ∧
    (u (ratio D.e (D.b^D.N) (D.tail c) D.m D.n)).log = D.m*(v.valuation K (algebraMap A K D.e)).log ∧
    (u (endpoint D.e (D.b^D.N) (D.tail c) D.m D.n)).log = D.n*(v.valuation K (algebraMap A K D.e)).log

/-- The generic fibre of the raw quotient is precisely the boundary
eliminant algebra, with its distinguished ratio sent to the adjoined root. -/
def genericFibreEquiv {k K : Type*} [Field k] [Algebra k A] [Field K] [Algebra A K]
    (he : algebraMap A K D.e ≠ 0) (hm : 0 < D.m) (c : Fin 4 → k)
    (hF : (D.tail c).natDegree < D.n) :
    K ⊗[A] D.Next c ≃ₐ[K] AdjoinRoot (D.eliminant (K := K) c) :=
  (baseChangeEquiv K D.e (D.b^D.N) (D.tail c) D.m D.n).trans
    (nonzeroEndpointFibreEquiv _ _ _ he hm (Polynomial.natDegree_map_le.trans_lt hF))

private theorem coefficientSide_add_constants {k K : Type*} [Field k] [Field K]
    (φ : k →+* K) (v : Valuation K ℤᵐ⁰) (hφ : ∀ a : k, v (φ a) ≤ 1)
    {e w : K} {F : K[X]} {m n : ℕ} (hm : 0 < m) (he : 1 ≤ v e)
    (hside : OrdinaryInfinity.CoefficientSide v e w F m n) (g : k[X]) :
    OrdinaryInfinity.CoefficientSide v e w (F + g.map φ) m n := by
  intro j _
  have htarget : 1 ≤ v (e^m) ^ (n-j) := by
    rw [map_pow]
    exact one_le_pow₀ (one_le_pow₀ he)
  have hF : v ((F - C w).coeff j)^(m+n) ≤ v (e^m)^(n-j) := by
    by_cases hj : j ∈ (F-C w).support
    · exact hside j hj
    · rw [Polynomial.notMem_support_iff.mp hj, map_zero, zero_pow (show m+n ≠ 0 by omega)]
      exact bot_le
  have hg : v ((g.map φ).coeff j)^(m+n) ≤ v (e^m)^(n-j) := by
    rw [Polynomial.coeff_map]
    exact (pow_le_pow_left' (hφ _) _).trans (by simpa only [one_pow] using htarget)
  rw [show F + g.map φ - C w = (F-C w) + g.map φ by ring, Polynomial.coeff_add]
  rcases le_total (v ((F-C w).coeff j)) (v ((g.map φ).coeff j)) with h | h
  · exact (pow_le_pow_left' ((v.map_add _ _).trans (max_eq_right h).le) _).trans hg
  · exact (pow_le_pow_left' ((v.map_add _ _).trans (max_eq_left h).le) _).trans hF

/-- Only the fixed tagged polynomial needs a Newton-side bound. Adding
any cubic in the constants has valuation at most one coefficientwise. -/
theorem boundary_of_zero_cubic {k K V : Type*} [Field k] [Algebra k A]
    [Field K] [Algebra A K] [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]
    (v : HeightOneSpectrum V) (hm : 0 < D.m)
    (hpole : 0 < (v.valuation K (algebraMap A K D.e)).log)
    (hbound : D.m * (v.valuation K (algebraMap A K D.e)).log.natAbs < D.m+D.n)
    (hconst : ∀ x : k, v.valuation K (algebraMap A K (algebraMap k A x)) ≤ 1)
    (hside : OrdinaryInfinity.CoefficientSide (v.valuation K) (algebraMap A K D.e)
      (algebraMap A K (D.b^D.N)) ((D.tail (0 : Fin 4 → k)).map (algebraMap A K)) D.m D.n) :
    D.Boundary (k := k) (K := K) v := by
  refine ⟨hpole,hbound,?_⟩
  intro c
  let φ := (algebraMap A K).comp (algebraMap k A)
  have hval : v.valuation K (algebraMap A K D.e) ≠ 0 := by
    intro hz
    simp [hz] at hpole
  have he : 1 ≤ v.valuation K (algebraMap A K D.e) :=
    (WithZero.log_le_log one_ne_zero hval).mp (by simpa using hpole.le)
  have hmap : (D.tail c).map (algebraMap A K) =
      (D.tail (0 : Fin 4 → k)).map (algebraMap A K) +
        (cubic (c 0) (c 1) (c 2) (c 3)).map φ := by
    simp [tail, taggedTail, cubic, φ]
  rw [hmap]
  exact coefficientSide_add_constants φ (v.valuation K) hconst hm he hside _

/-- The primitive side and the height-one incidence estimate imply
normality of the full two-relation quotient itself. -/
theorem normalStep_of_smooth_height_one {p : ℕ} {k K V S : Type*} [Field k] [Algebra k A]
    [Algebra.FinitePresentation k A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [CharP K p] (hp : p.Prime) [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]
    (v : HeightOneSpectrum V) (hv : D.Boundary (k := k) (K := K) v)
    [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] [IsNoetherianRing S] [Algebra S A]
    [Module.Finite S A] [Module.Flat S A]
    (ha : D.Admissible p) (he : D.e ≠ 0) (c : Fin 4 → k)
    (hs : ∀ Q : PrimeSpectrum (D.Next c), Q.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k Q.asIdeal) :
    D.NormalStep (K := K) v c := by
  let F := D.tail c
  let B := D.Next c
  let G := F.map (algebraMap A K)
  have hF : F.natDegree < D.n := MixedIncidence.taggedTail_natDegree_lt D.tag D.slot c ha.six_lt ha.slot_lt
  have hG := (Polynomial.natDegree_map_le (f := algebraMap A K) (p := F)).trans_lt hF
  have heK : algebraMap A K D.e ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr he
  have hP : 0 < (v.valuation K (algebraMap A K D.e)).log.natAbs := Int.natAbs_pos.mpr hv.pole_pos.ne'
  have hc := OrdinaryInfinity.coprime_constant_pole_of_prime (v.valuation K) ha.prime ha.m_pos hP hv.pole_bound
  have hirr := OrdinaryInfinity.irreducible_ratioEliminant (v.valuation K) ha.m_pos hG heK hc (hv.side c)
  have hd : IsDomain B := CurveFirstStep.isDomain_of_irreducible_generic (K := K)
    D.e (D.b^D.N) F he ha.m_pos hF (by rwa [CurveFirstStep.map_ratioEliminant])
  let bas := signedBasis D.e (D.b^D.N) F he ha.m_pos hF
  have hfr : Module.Free A B := .of_basis bas
  have hfi : Module.Finite A B := OrdinaryPresentation.finite D.e (D.b^D.N) F ha.m_pos hF
  have hcard : Module.finrank A B = D.m+D.n := by
    rw [Module.finrank_eq_card_basis bas, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have := ha.m_pos
    omega
  have : Module.Finite S B := Module.Finite.trans A B
  have : Module.Flat S B := Module.Flat.trans S A B
  have : Algebra.FinitePresentation k (MvPolynomial (Fin 2) A) :=
    Algebra.FinitePresentation.mvPolynomial_of_finitePresentation _
  have : Algebra.FinitePresentation k B :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))
  have hn : IsIntegrallyClosed B := MixedNormality.isIntegrallyClosed_of_integral_flat_over_ufd S B
    (fun Q hQ => by
      have := hs Q hQ.le
      exact MixedNormality.isIntegrallyClosed_atPrime_of_isSmoothAt (k := k) Q.asIdeal)
  obtain ⟨hsep,hrank,hboundary⟩ := OrdinaryInfinity.generic_field_at_infinity hp v ha.m_pos hG heK
    hP ha.prime ha.ne_char hv.pole_bound (hv.side c)
  exact ⟨hd,hn,hfi,hfr,hcard,hs,hsep,hrank,hboundary,
    OrdinaryBasisSize.exists_affine_boundary hp v D.e (D.b^D.N) F ha.m_pos hF he hP
      ha.prime ha.ne_char hv.pole_bound (hv.side c)⟩

/-- The actual marked geometric successor has one parameter open on
which all the normality, freeness, degree and boundary conclusions hold
simultaneously for the same cubic. -/
theorem exists_normal_step_open {p : ℕ} {k K V S : Type*} [Field k] [Algebra k A]
    [CharP k p] [Algebra.FinitePresentation k A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [CharP K p] (hp : p.Prime)
    [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]
    (v : HeightOneSpectrum V) (hv : D.Boundary (k := k) (K := K) v)
    (s : ℕ) [Algebra (MixedIncidence.Retained s k)[X] A]
    [FaithfulSMul (MixedIncidence.Retained s k)[X] A]
    [IsScalarTower k (MixedIncidence.Retained s k)[X] A]
    [Algebra.HasGoingDown (MixedIncidence.Retained s k)[X] A]
    [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] [IsNoetherianRing S]
    [Algebra S A] [Module.Finite S A] [Module.Flat S A]
    (hold : ∀ q : PrimeSpectrum A, q.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k q.asIdeal)
    (θ : k) (ha : D.Admissible p) (hgen : Algebra.adjoin k (Set.range D.tag) = ⊤)
    (he : algebraMap (MixedIncidence.Retained s k)[X] A X = D.e)
    (hb : algebraMap (MixedIncidence.Retained s k)[X] A
      (C (transverse θ (fun j : Fin (s+1) => (MvPolynomial.X j : MixedIncidence.Retained s k)))) = D.b) :
    ∃ H : MixedIncidence.Parameters k, H ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c H ≠ 0 →
      D.NormalStep (K := K) v c := by
  have hmc : (D.m : k) ≠ 0 := fun hz => ha.tame ((CharP.cast_eq_zero_iff k p D.m).mp hz)
  obtain ⟨H,hH,ho⟩ := MixedIncidence.exists_smooth_marked_cubic_open s hold θ D.N D.m D.n
    ha.pow_pos ha.m_pos hmc ha.six_lt D.tag hgen D.slot ha.slot_injective ha.slot_pos ha.slot_lt
  dsimp only at ho
  rw [he,hb] at ho
  have hen : D.e ≠ 0 := by
    rw [← he]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (MixedIncidence.Retained s k)[X] A)).mpr X_ne_zero
  exact ⟨H,hH,fun c hc => normalStep_of_smooth_height_one D (S := S)
    hp v hv ha hen c (ho c hc)⟩

end Data
end HereditaryAtomicity.PrimeCounterexample.MixedOrdinarySuccessor

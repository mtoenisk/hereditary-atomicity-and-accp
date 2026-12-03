import Factorization.WeakACCP
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.Group.Irreducible.Lemmas
import HereditaryAtomicity.CharP.FrobeniusBasis
import Mathlib.RingTheory.PowerBasis

/-!
# A pair without a maximal common divisor in a strict-chain subring

For a cyclic extension with a coefficient functional extracting the coefficient
of `t`, the ring `A + ⋃ eᵢ C` contains the pair `e₀, t * e₀`. Every common
division leaves two elements in a single `eᵢ C`, so the next chain ratio
divides both of them inside the subring.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Factorization

variable {A C : Type*} [CommRing A] [CommRing C] [Algebra A C]

private theorem endpoint_dvd_of_le {e : ℕ → A} (hd : ∀ i, e (i + 1) ∣ e i)
    {i j : ℕ} (hij : i ≤ j) : e j ∣ e i := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k _ ih => exact (hd k).trans ih

/-- Membership at a finite endpoint in the ascending union. -/
def AtChainEndpoint (e : ℕ → A) (i : ℕ) (w : C) : Prop :=
  ∃ (a : A) (v : C), w = algebraMap A C a + algebraMap A C (e i) * v

theorem AtChainEndpoint.of_le {e : ℕ → A} (hd : ∀ i, e (i + 1) ∣ e i)
    {i j : ℕ} (hij : i ≤ j) {w : C} (hw : AtChainEndpoint e i w) :
    AtChainEndpoint e j w := by
  obtain ⟨a, v, rfl⟩ := hw
  obtain ⟨b, hb⟩ := endpoint_dvd_of_le hd hij
  exact ⟨a, algebraMap A C b * v, by rw [hb, map_mul, mul_assoc]⟩

/-- The explicit subring of scalar residues modulo one of the chain endpoints. -/
def strictChainSubring (e : ℕ → A) (hd : ∀ i, e (i + 1) ∣ e i) : Subring C where
  carrier := {w | ∃ i, AtChainEndpoint e i w}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  one_mem' := ⟨0, 1, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨i, a, x, rfl⟩
    exact ⟨i, -a, -x, by simp [add_comm]⟩
  add_mem' := by
    rintro x y ⟨i, hx⟩ ⟨j, hy⟩
    obtain ⟨a, v, rfl⟩ := hx.of_le hd (le_max_left i j)
    obtain ⟨b, w, rfl⟩ := hy.of_le hd (le_max_right i j)
    exact ⟨max i j, a + b, v + w, by rw [map_add]; ring⟩
  mul_mem' := by
    rintro x y ⟨i, hx⟩ ⟨j, hy⟩
    obtain ⟨a, v, rfl⟩ := hx.of_le hd (le_max_left i j)
    obtain ⟨b, w, rfl⟩ := hy.of_le hd (le_max_right i j)
    refine ⟨max i j, a * b,
      algebraMap A C a * w + algebraMap A C b * v + algebraMap A C (e (max i j)) * v * w, ?_⟩
    rw [map_mul]
    ring

variable {e : ℕ → A} {hd : ∀ i, e (i + 1) ∣ e i}

theorem scalar_mem_strictChainSubring (a : A) :
    algebraMap A C a ∈ strictChainSubring e hd := ⟨0, a, 0, by simp⟩

theorem endpoint_mul_mem_strictChainSubring (i : ℕ) (v : C) :
    algebraMap A C (e i) * v ∈ strictChainSubring e hd := ⟨i, 0, v, by simp⟩

/-- Multiplication by `t` detects the scalar coefficient. Membership of both
`w` and `t*w` in the subring puts `w` in one of the endpoint ideals. -/
theorem exists_endpoint_dvd_of_mul_mem {t w : C} (coeff : C →ₗ[A] A)
    (hone : coeff 1 = 0) (ht : coeff t = 1)
    (hw : w ∈ strictChainSubring e hd) (htw : t * w ∈ strictChainSubring e hd) :
    ∃ i, algebraMap A C (e i) ∣ w := by
  obtain ⟨i, hi⟩ := hw
  obtain ⟨j, hj⟩ := htw
  obtain ⟨a, v, hwa⟩ := hi.of_le hd (le_max_left i j)
  obtain ⟨b, u, heq⟩ := hj.of_le hd (le_max_right i j)
  let n := max i j
  have hlin (c : A) (z : C) : coeff (algebraMap A C c * z) = c * coeff z := by
    simpa only [Algebra.smul_def, Algebra.algebraMap_self_apply] using coeff.map_smul c z
  have hconst (c : A) : coeff (algebraMap A C c) = 0 := by
    simpa only [mul_one, hone, mul_zero] using hlin c 1
  have heq' : algebraMap A C a * t + algebraMap A C (e n) * (t * v) =
      algebraMap A C b + algebraMap A C (e n) * u := by
    rw [← heq, hwa]
    ring
  have hcoeff := congrArg coeff heq'
  simp only [map_add, hlin, hconst, ht, mul_one, zero_add] at hcoeff
  have ha : a = e n * (coeff u - coeff (t * v)) := by
    rw [mul_sub, eq_sub_iff_add_eq]
    exact hcoeff
  exact ⟨n, algebraMap A C (coeff u - coeff (t * v)) + v, by rw [hwa, ha, map_mul]; ring⟩

variable [IsDomain C]

/-- An element divisible by a chain endpoint in the covering ring starts a
strict chain in the actual subring. Its quotients need no assumption on
the membership of the cofactor in that subring. -/
theorem strictChainAt_of_endpoint_dvd {q : strictChainSubring (C := C) e hd}
    (hq : q ≠ 0) (b : ℕ → A) (he : ∀ i, e i = e (i + 1) * b i)
    (hnu : ∀ i, ¬ IsUnit (algebraMap A C (b i))) {N : ℕ}
    (hdiv : algebraMap A C (e N) ∣ (q : C)) :
    HasStrictPrincipalIdealChainAt q := by
  obtain ⟨v, hv⟩ := hdiv
  let f (i : ℕ) : strictChainSubring (C := C) e hd :=
    ⟨_, endpoint_mul_mem_strictChainSubring (N+i) v⟩
  let ratio (i : ℕ) : strictChainSubring (C := C) e hd :=
    ⟨_, scalar_mem_strictChainSubring (b (N+i))⟩
  have hstart : f 0 = q := Subtype.ext (by simpa [f] using hv.symm)
  have hstep (i : ℕ) : f i = f (i+1) * ratio i := by
    apply Subtype.ext
    change algebraMap A C (e (N+i)) * v = algebraMap A C (e (N+(i+1))) * v * _
    rw [he (N+i), map_mul]
    simp only [Nat.add_assoc]
    ring
  have hne (i : ℕ) : f i ≠ 0 := by
    induction i with
    | zero => rwa [hstart]
    | succ i ih => exact left_ne_zero_of_mul (hstep i ▸ ih)
  refine ⟨f, hstart, hne, strictMono_nat_of_lt_succ fun i => ?_⟩
  exact Ideal.span_singleton_lt_span_singleton.mpr
    ⟨hne _, ratio i, fun hu => hnu _ (hu.map (strictChainSubring e hd).subtype), hstep i⟩

section Pairs

open Factorization

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

/-- Every common division of the nonzero pair leaves two strict chains
and a further common nonunit divisor of their starting elements. -/
def BadResidualPair (x y : R) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ ∀ d q r : R, x = d * q → y = d * r →
    (∃ v : R, ¬ IsUnit v ∧ v ∣ q ∧ v ∣ r) ∧
      HasStrictPrincipalIdealChainAt q ∧ HasStrictPrincipalIdealChainAt r

theorem BadResidualPair.not_stronglyAtomic {x y : R} (h : BadResidualPair x y) :
    ¬ IsStronglyAtomicDomain R := by
  intro hR
  obtain ⟨d, q, r, hq, hr, hrel⟩ := hR.2 x y h.1 h.2.1
  obtain ⟨v, hv, hvq, hvr⟩ := (h.2.2 d q r hq hr).1
  exact hv (hrel hvq hvr)

/-- Transport a strict chain through an isomorphism without comparing
the lattices of ideals explicitly. -/
private theorem chainAt_map_equiv (e : R ≃+* S) {x : R}
    (hx : HasStrictPrincipalIdealChainAt x) : HasStrictPrincipalIdealChainAt (e x) := by
  apply (not_acc_dvdNotUnit_iff_hasStrictPrincipalIdealChainAt
    (show e x ≠ 0 by simpa using hx.ne_zero)).mp
  intro ha
  exact (not_acc_dvdNotUnit_iff_hasStrictPrincipalIdealChainAt hx.ne_zero).mpr hx
    (acc_dvdNotUnit_of_ringEquiv e x ha)

theorem BadResidualPair.map_equiv {x y : R} (h : BadResidualPair x y) (e : R ≃+* S) :
    BadResidualPair (e x) (e y) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, ?_⟩
  intro d q r hq hr
  obtain ⟨⟨v, hv, hvq, hvr⟩, hchainq, hchainr⟩ :=
    h.2.2 (e.symm d) (e.symm q) (e.symm r)
      (by simpa using congrArg e.symm hq) (by simpa using congrArg e.symm hr)
  exact ⟨⟨e v, fun hunit => hv ((MulEquiv.isUnit_map e).mp hunit),
    by simpa using map_dvd e hvq, by simpa using map_dvd e hvr⟩,
    by simpa using chainAt_map_equiv e hchainq, by simpa using chainAt_map_equiv e hchainr⟩

end Pairs

/-- The named seed pair in the chain subring has no relatively prime residuals.
Every common division leaves two nonzero elements starting strict chains. -/
theorem exists_bad_pair_of_mul_detects_endpoint (b : ℕ → A) (he : ∀ i, e i = e (i + 1) * b i)
    (hne : algebraMap A C (e 0) ≠ 0) (hnu : ∀ i, ¬ IsUnit (algebraMap A C (b i)))
    (t : C) (ht0 : t ≠ 0) (detect : ∀ w : C, w ∈ strictChainSubring e hd →
      t * w ∈ strictChainSubring e hd → ∃ i, algebraMap A C (e i) ∣ w) :
    ∃ x y : strictChainSubring (C := C) e hd,
      (x : C) = algebraMap A C (e 0) ∧ (y : C) = t * algebraMap A C (e 0) ∧
      BadResidualPair x y := by
  let S : Subring C := strictChainSubring e hd
  let x : S := ⟨_, scalar_mem_strictChainSubring (e 0)⟩
  let y : S := ⟨t * algebraMap A C (e 0), by
    rw [mul_comm]; exact endpoint_mul_mem_strictChainSubring 0 t⟩
  have hx : x ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have hy : y ≠ 0 := fun h => (mul_ne_zero ht0 hne) (congrArg Subtype.val h)
  refine ⟨x, y, rfl, rfl, hx, hy, ?_⟩
  intro d q r hq hr
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hx)
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hy)
  have hd0 : (d : C) ≠ 0 := fun h => (left_ne_zero_of_mul (hq ▸ hx)) (Subtype.ext h)
  have hre : (r : C) = t * (q : C) := by
    apply mul_left_cancel₀ hd0
    calc
      (d : C) * r = (y : C) := (congrArg Subtype.val hr).symm
      _ = t * (x : C) := rfl
      _ = (d : C) * (t * q) := by rw [hq]; change t * ((d : C) * q) = _; ring
  obtain ⟨n, u, hu⟩ := detect q q.property
    (hre ▸ r.property : t * (q : C) ∈ S)
  have hru : (r : C) = algebraMap A C (e n) * (t * u) := by rw [hre, hu]; ring
  refine ⟨?_, strictChainAt_of_endpoint_dvd hq0 b he hnu ⟨u, hu⟩,
    strictChainAt_of_endpoint_dvd hr0 b he hnu ⟨t * u, hru⟩⟩
  let c : S := ⟨_, scalar_mem_strictChainSubring (b n)⟩
  have divide (w : S) (v : C) (hw : (w : C) = algebraMap A C (e n) * v) : c ∣ w := by
    refine ⟨⟨_, endpoint_mul_mem_strictChainSubring (n+1) v⟩, Subtype.ext ?_⟩
    change (w : C) = algebraMap A C (b n) * (algebraMap A C (e (n+1)) * v)
    rw [hw, he n, map_mul]
    ring
  exact ⟨c, fun h => hnu n (h.map S.subtype), divide q u hu, divide r (t*u) hru⟩

section Coefficient

open Polynomial Algebra Module

variable {D K : Type*} [CommRing D] [IsDomain D] [Field K]
variable {p : ℕ} [Fact p.Prime] [CharP D p]

/-- The first p powers of an element primitive in the ambient fraction field
are linearly independent over the subring of Frobenius powers. -/
theorem linearIndependent_frobeniusPowers [Algebra D K] [IsFractionRing D K]
    [CharP K p] (t : D) (ht : algebraMap D K t ∉ CharP.pthPowers K p) :
    LinearIndependent (frobenius D p).range (fun i : Fin p => t ^ (i : ℕ)) := by
  let k := CharP.pthPowers K p
  let t' := algebraMap D K t
  have hi : IsIntegral k t' := IsPurelyInseparable.isIntegral' _ t'
  have hd : (minpoly k t').natDegree = p := by
    rw [← IntermediateField.adjoin.finrank hi]
    exact CharP.finrank_adjoin_pthPowers_of_not_mem Fact.out ht
  have hfield := linearIndependent_pow (K := k) t'
  rw [hd] at hfield
  let embed (c : (frobenius D p).range) : k :=
    ⟨algebraMap D K (c : D), by
      obtain ⟨x, hx⟩ := c.property
      exact ⟨algebraMap D K x, (map_pow (algebraMap D K) x p).symm.trans (congrArg _ hx)⟩⟩
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  change ∑ j : Fin p, (g j : D) * t ^ (j : ℕ) = 0 at hg
  have he : ∑ j : Fin p, embed (g j) • t' ^ (j : ℕ) = 0 := by
    change ∑ j : Fin p, algebraMap D K (g j : D) * (algebraMap D K t) ^ (j : ℕ) = 0
    simpa only [Algebra.smul_def, map_sum, map_mul, map_pow, map_zero] using
      congrArg (algebraMap D K) hg
  have hzero := Fintype.linearIndependent_iff.mp hfield (fun j => embed (g j)) he i
  apply Subtype.ext
  exact (IsFractionRing.injective D K) (by simpa [embed] using congrArg Subtype.val hzero)

/-- A monogenic subalgebra with a monic relation and independent
powers admits a coefficient map that extracts the linear term. -/
theorem exists_linearCoefficient_of_monic {A : Subring D} (t : D) (f : A[X])
    (hf : f.Monic) (hn : 1 < f.natDegree) (ht0 : aeval t f = 0)
    (hlin : LinearIndependent A (fun i : Fin f.natDegree => t ^ (i : ℕ))) :
    ∃ coeff : (Algebra.adjoin A ({t} : Set D)) →ₗ[A] A, coeff 1 = 0 ∧
      coeff ⟨t, Algebra.self_mem_adjoin_singleton A t⟩ = 1 := by
  classical
  let C := Algebra.adjoin A ({t} : Set D)
  let z : C := ⟨t, Algebra.self_mem_adjoin_singleton A t⟩
  have hi : LinearIndependent A (fun i : Fin f.natDegree => z ^ (i : ℕ)) :=
    LinearIndependent.of_comp C.val.toLinearMap hlin
  let b : Basis (Fin f.natDegree) A C := Basis.mk hi (by
    rintro ⟨y, hy⟩ _
    change y ∈ Algebra.adjoin A ({t} : Set D) at hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨g, rfl⟩ := (aeval t).mem_range.mp hy
    apply PowerBasis.mem_span_pow'.mpr
    refine ⟨g %ₘ f, ?_, ?_⟩
    · exact (degree_modByMonic_lt g hf).trans_le (degree_le_natDegree (p := f))
    · apply Subtype.ext
      change aeval t g = C.val (aeval z (g %ₘ f))
      rw [← aeval_algHom_apply]
      change aeval t g = aeval t (g %ₘ f)
      conv_lhs => rw [← modByMonic_add_div g f]
      simp [ht0])
  let i : Fin f.natDegree := ⟨1, hn⟩
  let j : Fin f.natDegree := ⟨0, by omega⟩
  have hi' : b i = z := by simp [b, i]
  have hj' : b j = 1 := by simp [b, j]
  refine ⟨b.coord i, ?_, ?_⟩
  · rw [← hj']
    simp [Basis.coord_apply, b.repr_self, i, j]
  · change b.coord i z = _
    rw [← hi']
    simp [Basis.coord_apply]

/-- The monic-relation criterion for the binomial that defines a Frobenius extension. -/
theorem exists_linearCoefficient {A : Subring D} (t : D) (n : ℕ) (hn : 1 < n)
    (hpow : t ^ n ∈ A) (hlin : LinearIndependent A (fun i : Fin n => t ^ (i : ℕ))) :
    ∃ coeff : (Algebra.adjoin A ({t} : Set D)) →ₗ[A] A, coeff 1 = 0 ∧
      coeff ⟨t, Algebra.self_mem_adjoin_singleton A t⟩ = 1 := by
  let f := X ^ n - Polynomial.C (⟨t ^ n, hpow⟩ : A)
  have hdeg : f.natDegree = n := by simp [f]
  apply exists_linearCoefficient_of_monic t f (monic_X_pow_sub_C _ (by omega))
  · simpa only [hdeg] using hn
  · simp [f, aeval_def]
    exact sub_self _
  · have aux : ∀ j : ℕ, j = n → LinearIndependent A (fun i : Fin j => t ^ (i : ℕ)) := by
      rintro j rfl
      exact hlin
    exact aux _ hdeg

end Coefficient

section PrimitiveElement

variable {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [IsDomain D] in
/-- If the fraction field is imperfect, an element of the given domain
already has no p-th root in the entire fraction field. -/
theorem exists_primitive_of_imperfect (hK : ¬ PerfectRing K p) :
    ∃ t : D, ∀ z : K, z ^ p ≠ algebraMap D K t := by
  by_contra! hall
  apply hK (PerfectRing.ofSurjective K p ?_)
  intro x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective D x
  obtain ⟨z, hz⟩ := hall a
  obtain ⟨w, hw⟩ := hall b
  exact ⟨z / w, by change (z / w) ^ p = _; rw [div_pow, hz, hw]⟩

/-- Atomicity and integral closedness force a domain with perfect
fraction field in prime characteristic to be a field. -/
theorem isField_of_atomic_perfect_fraction [IsIntegrallyClosed D] [PerfectRing K p]
    (hD : Factorization.IsAtomicDomain D) : IsField D := by
  have hp : p.Prime := Fact.out
  have hroot (d : D) : ∃ z : D, z ^ p = d := by
    obtain ⟨x, hx⟩ := surjective_frobenius K p (algebraMap D K d)
    change x ^ p = algebraMap D K d at hx
    have hint : IsIntegral D (x ^ p) := hx ▸ isIntegral_algebraMap
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hp.pos hint
    exact ⟨z, (IsFractionRing.injective D K) (by rw [map_pow, hz, hx])⟩
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  intro a ha
  obtain ⟨s, hs, hprod⟩ := hD a ha
  have hzero : s = 0 := Multiset.eq_zero_of_forall_notMem fun b hb => by
    obtain ⟨z, hz⟩ := hroot b
    exact (not_irreducible_pow hp.ne_one) (hz ▸ hs b hb : Irreducible (z ^ p))
  have hu : IsUnit a := hprod.isUnit_iff.mp (by simp [hzero])
  exact hu.exists_right_inv

end PrimitiveElement

section FrobeniusPair

variable {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] {p : ℕ} [Fact p.Prime] [CharP D p] [CharP K p]

/-- The named pair lies in an actual unital subring of
the original domain. Its first member is the pth power of the initial
endpoint and its second is the same element multiplied by a primitive t. -/
theorem exists_bad_pair_of_imperfect_chain (hK : ¬ PerfectRing K p)
    (a b : ℕ → D) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, ¬ IsUnit (b i))
    (hchain : ∀ i, a i = a (i+1) * b i) :
    ∃ (t : D) (S : Subring D) (x y : S),
      (∀ z : K, z ^ p ≠ algebraMap D K t) ∧
      (x : D) = a 0 ^ p ∧ (y : D) = t * a 0 ^ p ∧ BadResidualPair x y := by
  classical
  obtain ⟨t, hprim⟩ := exists_primitive_of_imperfect (D := D) hK
  let A := (frobenius D p).range
  let C := Algebra.adjoin A ({t} : Set D)
  let tC : C := ⟨t, Algebra.self_mem_adjoin_singleton A t⟩
  have htp : t ^ p ∈ A := ⟨t, rfl⟩
  have hprim' : algebraMap D K t ∉ CharP.pthPowers K p :=
    fun ⟨z, hz⟩ => hprim z hz
  obtain ⟨coeff, h1, ht⟩ := exists_linearCoefficient t p (Fact.out : p.Prime).one_lt
    htp (linearIndependent_frobeniusPowers (K := K) t hprim')
  let e (i : ℕ) : A := (frobenius D p).rangeRestrict (a i)
  let b' (i : ℕ) : A := (frobenius D p).rangeRestrict (b i)
  have hstep (i : ℕ) : e i = e (i+1) * b' i := by
    simpa only [e, b', map_mul] using congrArg (frobenius D p).rangeRestrict (hchain i)
  have hdiv (i : ℕ) : e (i+1) ∣ e i := ⟨b' i, hstep i⟩
  have hne : algebraMap A C (e 0) ≠ 0 := fun h =>
    pow_ne_zero p (ha 0) (congrArg Subtype.val h)
  have hnu (i : ℕ) : ¬ IsUnit (algebraMap A C (b' i)) := fun h =>
    hb i ((isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp (h.map C.val.toRingHom))
  have ht0 : tC ≠ 0 := by
    intro h
    have he : t = 0 := congrArg Subtype.val h
    exact hprim 0 (by rw [he, map_zero, zero_pow (Fact.out : p.Prime).ne_zero])
  obtain ⟨x, y, hx, hy, hpair⟩ :=
    exists_bad_pair_of_mul_detects_endpoint (hd := hdiv) b' hstep hne hnu tC ht0
      (fun _ => exists_endpoint_dvd_of_mul_mem coeff h1 ht)
  let S := strictChainSubring (C := C) e hdiv
  let emb := C.val.toRingHom
  let eqv := S.equivMapOfInjective emb (Subtype.val_injective)
  exact ⟨t, S.map emb, eqv x, eqv y, hprim, congrArg Subtype.val hx,
    congrArg Subtype.val hy, hpair.map_equiv eqv⟩

/-- Imperfection and failure of ACCP force failure of both hereditary
strengthenings, whether or not the ambient domain itself is atomic. -/
theorem not_hereditarilyStronglyAtomic_of_imperfect (hK : ¬ PerfectRing K p)
    (hchain : ¬ WfDvdMonoid D) :
    ¬ IsHereditarilyStronglyAtomic D ∧ ¬ IsHereditarilyWeakACCP D := by
  obtain ⟨a, b, ha, hb, hstep⟩ := not_wfDvdMonoid_iff_exists_nonunit_chain.mp hchain
  obtain ⟨_, S, x, y, _, _, _, hbad⟩ := exists_bad_pair_of_imperfect_chain hK a b ha hb hstep
  have hstrong := hbad.not_stronglyAtomic
  exact ⟨fun H => hstrong (H S), fun H => hstrong ((H S).isStronglyAtomicDomain)⟩

include p K in
/-- The strict-chain pair obstruction, including the perfect-fraction-field case. -/
theorem wfDvdMonoid_of_normal_hereditarilyStronglyAtomic [IsIntegrallyClosed D]
    (hstrong : IsHereditarilyStronglyAtomic D) : WfDvdMonoid D := by
  by_contra hn
  by_cases hK : PerfectRing K p
  · let := hK
    have hatom : IsAtomicDomain D :=
      (isAtomicDomain_ringEquiv_iff (Subring.topEquiv : (⊤ : Subring D) ≃+* D)).mpr (hstrong ⊤).1
    have hfield := isField_of_atomic_perfect_fraction (K := K) (p := p) hatom
    let := hfield.toField
    exact hn inferInstance
  · exact (not_hereditarilyStronglyAtomic_of_imperfect hK hn).1 hstrong

include p K in
/-- Hereditary weak ACCP has the same consequence for a normal domain. -/
theorem wfDvdMonoid_of_normal_hereditarilyWeakACCP [IsIntegrallyClosed D]
    (hweak : IsHereditarilyWeakACCP D) : WfDvdMonoid D :=
  wfDvdMonoid_of_normal_hereditarilyStronglyAtomic (K := K) (p := p)
    hweak.isHereditarilyStronglyAtomic

end FrobeniusPair

end HereditaryAtomicity.PrimeCounterexample

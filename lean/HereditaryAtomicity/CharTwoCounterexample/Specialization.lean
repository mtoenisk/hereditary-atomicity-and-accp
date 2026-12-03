import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Frobenius

/-!
# Prime-degree parameters for ordinary covers

The ordinary cover needs two kinds of parameters. The first two constants only
avoid finite sets, so finite-field extensions already supply them. For the last
constant one must prescribe an arithmetic Frobenius class simultaneously at the
protected fibres. We isolate the fixed-degree counting assertion of
Cojocaru–David, Theorem 21, and deduce prime-degree selection from its eventual
positivity. The counting assertion is an explicit hypothesis of that deduction.
-/

namespace HereditaryAtomicity.CharTwoCounterexample

open Polynomial Filter

/-- Choose a large prime in the constant-field-compatible progression while avoiding
all extension degrees reserved by earlier stages. -/
theorem exists_prime_degree_avoiding (h bound : ℕ) (hh : h ≠ 0)
    (forbidden : Finset ℕ) :
    ∃ n > bound, n.Prime ∧ n ≡ 1 [MOD h] ∧ n ∉ forbidden := by
  obtain ⟨n, hn, hp, hc⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max bound (forbidden.sup id)) hh (Nat.coprime_one_left h)
  refine ⟨n, (le_max_left ..).trans_lt hn, hp, hc, fun hmem ↦ ?_⟩
  exact (not_lt_of_ge (Finset.le_sup (f := id) hmem)) ((le_max_right ..).trans_lt hn)

variable (k : Type*) [Field k] [Finite k]

/-- Every positive degree occurs as the degree of an element of a fixed algebraic
closure. This gives the individual finite-field parameters for ordinary covers. -/
theorem exists_constant_of_degree (n : ℕ) (hn : n ≠ 0) :
    ∃ α : AlgebraicClosure k, (minpoly k α).natDegree = n := by
  let ⟨p, hp⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : NeZero n := ⟨hn⟩
  let L := FiniteField.Extension k p n
  let b := Field.powerBasisOfFiniteOfSeparable k L
  let P := minpoly k b.gen
  have hgen := Algebra.IsIntegral.isIntegral (R := k) b.gen
  have hdeg : P.natDegree = n := by
    calc
      P.natDegree = b.dim := b.natDegree_minpoly
      _ = Module.finrank k L := b.finrank.symm
      _ = n := FiniteField.finrank_extension k p n
  have hirr : Irreducible P := minpoly.irreducible hgen
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure k) P
    (Polynomial.degree_pos_of_irreducible hirr).ne'
  exact ⟨α, (congrArg Polynomial.natDegree
    (minpoly.eq_of_irreducible_of_monic hirr hα (minpoly.monic hgen)).symm).trans hdeg⟩

/-- Choose a constant of large prime relative degree outside finitely many geometric
values and finitely many reserved extension degrees. Apply successively for β and η. -/
theorem exists_prime_degree_constant_avoiding (bound : ℕ) (degrees : Finset ℕ)
    (values : Finset (AlgebraicClosure k)) :
    ∃ α : AlgebraicClosure k, α ∉ values ∧
      bound < (minpoly k α).natDegree ∧ (minpoly k α).natDegree.Prime ∧
      (minpoly k α).natDegree ∉ degrees := by
  classical
  let valueDegree := fun α : AlgebraicClosure k ↦ (minpoly k α).natDegree
  obtain ⟨n, hn, hp, _, hex⟩ := exists_prime_degree_avoiding 1
    (max bound (values.sup valueDegree)) one_ne_zero degrees
  obtain ⟨α, hα⟩ := exists_constant_of_degree k n hp.ne_zero
  refine ⟨α, ?_, by simpa only [hα] using (le_max_left ..).trans_lt hn,
    hα ▸ hp, hα ▸ hex⟩
  intro hmem
  have hle := Finset.le_sup (f := valueDegree) hmem
  change (minpoly k α).natDegree ≤ values.sup valueDegree at hle
  rw [hα] at hle
  exact (not_lt_of_ge hle) ((le_max_right ..).trans_lt hn)

/-- A point-count alternative for the prime-degree case. Above a prime-degree
constant extension a parameter of smaller degree belongs to the base field.
On a twist whose affine parameter map has fibres of size at most `d`, more than
`d * (#k + #bad)` rational points therefore give a full-degree, allowed
parameter. This step uses neither an asymptotic estimate nor a Frobenius oracle. -/
theorem exists_full_degree_parameter_of_many_points
    {L : Type*} [Field L] [Algebra k L] [FiniteDimensional k L] [DecidableEq L]
    (hprime : (Module.finrank k L).Prime)
    {X : Type*} (points : Finset X) (parameter : X → L) (bad : Finset L) (d : ℕ)
    (hfibre : ∀ y, (points.filter fun x ↦ parameter x = y).card ≤ d)
    (hcount : d * (Nat.card k + bad.card) < points.card) :
    ∃ x ∈ points, parameter x ∉ bad ∧
      (minpoly k (parameter x)).natDegree = Module.finrank k L := by
  classical
  let _ := Fintype.ofFinite k
  let base := Finset.univ.image (algebraMap k L)
  by_contra hnone
  have mapsTo : ∀ x ∈ points, parameter x ∈ base ∪ bad := by
    intro x hx
    by_cases hb : parameter x ∈ bad
    · exact Finset.mem_union_right _ hb
    have hdiv := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := k) (parameter x))
    rcases (Nat.dvd_prime hprime).mp hdiv with hdeg | hdeg
    · obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.mp hdeg
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
    · exact False.elim (hnone ⟨x, hx, hb, hdeg⟩)
  have hbase : base.card ≤ Nat.card k := by
    simpa only [Finset.card_univ, Fintype.card_eq_nat_card] using
      (Finset.card_image_le (f := algebraMap k L) (s := Finset.univ))
  have hcard := Finset.card_le_mul_card_image_of_maps_to mapsTo d (fun y _ ↦ hfibre y)
  exact (not_le_of_gt hcount) (hcard.trans (Nat.mul_le_mul_left d
    ((Finset.card_union_le ..).trans (Nat.add_le_add_right hbase _))))

variable {k} (S : Type*) [CommRing S] [Algebra k[X] S]

/-- A monic irreducible polynomial gives an affine prime of the parameter line.
On the normalization `S` of a Galois extension, one prime above it is unramified
and admits an arithmetic Frobenius in the specified conjugacy class. -/
def IsFrobeniusPlace (g : S ≃ₐ[k[X]] S) (P : k[X]) : Prop :=
  P.Monic ∧ Irreducible P ∧
    ∃ Q : PrimeSpectrum S, Q.asIdeal.under k[X] = Ideal.span {P} ∧
      Algebra.IsUnramifiedAt k[X] Q.asIdeal ∧
      ∃ σ : S ≃ₐ[k[X]] S, IsConj g σ ∧ σ.toAlgHom.IsArithFrobAt Q.asIdeal

/-- Count base places, each once regardless of the number of primes above it. -/
noncomputable def frobeniusPlaceCount (g : S ≃ₐ[k[X]] S) (n : ℕ) : ℕ :=
  Nat.card {P : k[X] // P.natDegree = n ∧ IsFrobeniusPlace S g P}

/-- The fixed-degree count is positive exactly when a place of that degree exists.
Finiteness follows by writing each monic polynomial using its lower coefficients. -/
theorem frobeniusPlaceCount_pos_iff (g : S ≃ₐ[k[X]] S) (n : ℕ) :
    0 < frobeniusPlaceCount S g n ↔ ∃ P : k[X], P.natDegree = n ∧ IsFrobeniusPlace S g P := by
  let A := {P : k[X] // P.natDegree = n ∧ IsFrobeniusPlace S g P}
  let coefficients := (Polynomial.monicEquivDegreeLT (R := k) n).trans
    (Polynomial.degreeLTEquiv k n).toEquiv
  have : Finite A := Finite.of_injective
    (fun P : A ↦ coefficients ⟨P.val, P.property.2.1, P.property.1⟩)
    (fun x y hxy ↦ Subtype.ext (congrArg
      (fun P : {P : k[X] // P.Monic ∧ P.natDegree = n} ↦ P.val) (coefficients.injective hxy)))
  exact ⟨fun hp ↦ (Nat.card_pos_iff.mp hp).1.elim fun P ↦ ⟨P.val, P.property⟩,
    fun ⟨P, hP⟩ ↦ Nat.card_pos_iff.mpr ⟨⟨⟨P, hP⟩⟩, this⟩⟩

/-- The arithmetic part of the selection of ordinary-cover parameters. The hypothesis is the fixed-degree
positive-count consequence of function-field Chebotarev for the chosen conjugacy class.
Here `h` is the relative degree of the full constants and the class acts on them by the
arithmetic Frobenius. Dirichlet gives a prime degree in the compatible progression.
Taking it above the degrees of the excluded polynomials avoids every excluded place. -/
theorem exists_prime_degree_frobenius_place (g : S ≃ₐ[k[X]] S) (h : ℕ) (hh : h ≠ 0)
    (hcount : ∀ᶠ n in atTop, n ≡ 1 [MOD h] → 0 < frobeniusPlaceCount S g n)
    (bound : ℕ) (degrees : Finset ℕ) (places : Finset k[X]) :
    ∃ P : k[X], IsFrobeniusPlace S g P ∧ bound < P.natDegree ∧
      P.natDegree.Prime ∧ P.natDegree ≡ 1 [MOD h] ∧ P.natDegree ∉ degrees ∧ P ∉ places := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcount
  obtain ⟨n, hn, hp, hc, hex⟩ := exists_prime_degree_avoiding h
    (max N (max bound (places.sup Polynomial.natDegree))) hh degrees
  have hnN : N < n := (le_max_left ..).trans_lt hn
  have hn' : max bound (places.sup Polynomial.natDegree) < n := (le_max_right ..).trans_lt hn
  obtain ⟨P, hdeg, hFrob⟩ := (frobeniusPlaceCount_pos_iff S g n).mp (hN n hnN.le hc)
  refine ⟨P, hFrob, hdeg ▸ (le_max_left ..).trans_lt hn', hdeg ▸ hp,
    hdeg ▸ hc, hdeg ▸ hex, fun hmem ↦ ?_⟩
  exact (not_lt_of_ge (Finset.le_sup (f := Polynomial.natDegree) hmem))
    (hdeg ▸ (le_max_right ..).trans_lt hn')

/-- Realize the selected closed point as a value of the parameter in the geometric
constant field. Excluding minimal polynomials excludes all conjugates of the forbidden
values at once. -/
theorem exists_prime_degree_frobenius_parameter (g : S ≃ₐ[k[X]] S) (h : ℕ) (hh : h ≠ 0)
    (hcount : ∀ᶠ n in atTop, n ≡ 1 [MOD h] → 0 < frobeniusPlaceCount S g n)
    (bound : ℕ) (degrees : Finset ℕ) (values : Finset (AlgebraicClosure k)) :
    ∃ α : AlgebraicClosure k, IsFrobeniusPlace S g (minpoly k α) ∧
      bound < (minpoly k α).natDegree ∧ (minpoly k α).natDegree.Prime ∧
      (minpoly k α).natDegree ≡ 1 [MOD h] ∧ (minpoly k α).natDegree ∉ degrees ∧ α ∉ values := by
  classical
  obtain ⟨P, hP, hbound, hp, hc, hex, hbad⟩ := exists_prime_degree_frobenius_place S g h hh
    hcount bound degrees (values.image (minpoly k))
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure k) P
    (Polynomial.degree_pos_of_irreducible hP.2.1).ne'
  have heq := minpoly.eq_of_irreducible_of_monic hP.2.1 hα hP.1
  refine ⟨α, heq ▸ hP, heq ▸ hbound, heq ▸ hp, heq ▸ hc, heq ▸ hex, fun hmem ↦ ?_⟩
  exact hbad (Finset.mem_image.mpr ⟨α, hmem, heq.symm⟩)

end HereditaryAtomicity.CharTwoCounterexample

import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Frobenius descent along the diagonal

Pairs of field-valued points of an algebra that agree on its base are points of
its tensor square.  If they agree on a given element, the difference of its
two copies on the tensor square is nilpotent.  For an effective extension this
gives an actual power in the image of the base ring.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open scoped TensorProduct

universe u v

variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]

/-- Test agreement of two field-valued points on one element by evaluating the
two projections of the tensor square in the residue field of each prime. -/
theorem isNilpotent_diagonal_of_field_points (b : B)
    (h : ∀ (K : Type v) [Field K] (f g : B →+* K),
      f.comp (algebraMap R B) = g.comp (algebraMap R B) → f b = g b) :
    IsNilpotent (Algebra.TensorProduct.includeLeftSubRight R B b) := by
  apply nilpotent_iff_mem_prime.mpr
  intro P hP
  let : P.IsPrime := hP
  let q := algebraMap (B ⊗[R] B) P.ResidueField
  let l : B →+* B ⊗[R] B := Algebra.TensorProduct.includeLeftRingHom
  let r : B →+* B ⊗[R] B := Algebra.TensorProduct.includeRight.toRingHom
  have hbase : l.comp (algebraMap R B) = r.comp (algebraMap R B) :=
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  have hagree := h P.ResidueField (q.comp l) (q.comp r)
    (congrArg (RingHom.comp q) hbase)
  apply (Ideal.algebraMap_residueField_eq_zero (I := P)).mp
  change q (l b - r b) = 0
  rw [map_sub, sub_eq_zero]
  exact hagree

/-- On a finite-type tensor square, it suffices to test points in one
algebraically closed field over the ground field. Nilpotents are detected by
intersecting the maximal ideals, whose residues are algebraic over the ground
field by the weak Nullstellensatz. -/
theorem isNilpotent_diagonal_of_geometric_points
    (k Ω : Type*) [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    [Algebra k (B ⊗[R] B)] [Algebra.FiniteType k (B ⊗[R] B)] (b : B)
    (h : ∀ f g : B →+* Ω,
      f.comp (algebraMap R B) = g.comp (algebraMap R B) → f b = g b) :
    IsNilpotent (Algebra.TensorProduct.includeLeftSubRight R B b) := by
  let T := B ⊗[R] B
  have : IsJacobsonRing T := isJacobsonRing_of_finiteType (A := k)
  change Algebra.TensorProduct.includeLeftSubRight R B b ∈ (⊥ : Ideal T).radical
  rw [Ideal.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  rintro P ⟨_, hP⟩
  let : P.IsMaximal := hP
  let : Field (T ⧸ P) := Ideal.Quotient.field P
  let : Module.Finite k (T ⧸ P) := finite_of_finite_type_of_isJacobsonRing k _
  let ι : (T ⧸ P) →ₐ[k] Ω := IsAlgClosed.lift
  let q := Ideal.Quotient.mk P
  let point := ι.toRingHom.comp q
  let l : B →+* T := Algebra.TensorProduct.includeLeftRingHom
  let r : B →+* T := Algebra.TensorProduct.includeRight.toRingHom
  have hbase : l.comp (algebraMap R B) = r.comp (algebraMap R B) :=
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  have hagree := h (point.comp l) (point.comp r) (congrArg (RingHom.comp point) hbase)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (l b - r b) = 0
  rw [map_sub, sub_eq_zero]
  exact ι.injective hagree

/-- Under exact descent along an algebra, nilpotence on the diagonal gives
membership of an individual Frobenius power in the base ring. -/
theorem exists_pow_mem_range_of_effective_of_nilpotent
    (p : ℕ) [Fact p.Prime] [CharP B p] (hRB : Algebra.IsEffective R B) (b : B)
    (hb : IsNilpotent (Algebra.TensorProduct.includeLeftSubRight R B b)) :
    ∃ n : ℕ, b ^ p ^ n ∈ Set.range (algebraMap R B) := by
  nontriviality B
  let l : B →+* B ⊗[R] B := Algebra.TensorProduct.includeLeftRingHom
  let r : B →+* B ⊗[R] B := Algebra.TensorProduct.includeRight.toRingHom
  have : Nontrivial (B ⊗[R] B) :=
    (Algebra.TensorProduct.lmul'' R (S := B)).toRingHom.domain_nontrivial
  have : CharP (B ⊗[R] B) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by simpa only [map_natCast, map_zero] using congrArg l (CharP.cast_eq_zero B p))
  obtain ⟨n, hn⟩ := hb
  change (l b - r b) ^ n = 0 at hn
  have hn' := pow_eq_zero_of_le (Nat.lt_pow_self (n := n) (Fact.out : p.Prime).one_lt).le hn
  refine ⟨n, (hRB _).mp ?_⟩
  change l (b ^ p ^ n) - r (b ^ p ^ n) = 0
  simpa only [map_pow, sub_pow_char_pow] using hn'

/-- A faithfully flat algebra whose field-valued points agreeing on the base
agree on `b` contains a Frobenius power of `b` coming from the base. -/
theorem exists_pow_mem_range_of_faithfullyFlat_of_field_points
    (p : ℕ) [Fact p.Prime] [CharP B p] [Module.FaithfullyFlat R B] (b : B)
    (h : ∀ (K : Type v) [Field K] (f g : B →+* K),
      f.comp (algebraMap R B) = g.comp (algebraMap R B) → f b = g b) :
    ∃ n : ℕ, b ^ p ^ n ∈ Set.range (algebraMap R B) :=
  exists_pow_mem_range_of_effective_of_nilpotent p
    (Algebra.IsEffective.of_faithfullyFlat R B) b (isNilpotent_diagonal_of_field_points b h)

/-- Raising to a further Frobenius power does not change membership in the
relative perfect closure. -/
private theorem mem_perfectClosure_of_pow_mem
    (p : ℕ) [Fact p.Prime] [CharP B p] (b : B) (n : ℕ)
    (h : b ^ p ^ n ∈ Subalgebra.perfectClosure R B p) :
    b ∈ Subalgebra.perfectClosure R B p := by
  obtain ⟨m, hm⟩ := h
  exact ⟨n + m, by rwa [pow_add, pow_mul]⟩

/-- Conductor reduction for a possibly nonflat extension. If the error in a
residue-field power lift is in the radical of an ideal already lying in the
perfect closure, it can be killed by a further Frobenius power. -/
theorem exists_pow_mem_range_of_residue_lift
    (p : ℕ) [Fact p.Prime] [CharP B p] (J : Ideal B)
    (hJ : ∀ x ∈ J, x ∈ Subalgebra.perfectClosure R B p)
    (b c : B) (hc : c ∈ Subalgebra.perfectClosure R B p) (n : ℕ)
    (h : b ^ p ^ n - c ∈ J.radical) :
    ∃ e : ℕ, b ^ p ^ e ∈ Set.range (algebraMap R B) := by
  obtain ⟨m, hm⟩ := h
  have hle : m ≤ p ^ m := (Nat.lt_pow_self (n := m) (Fact.out : p.Prime).one_lt).le
  have hpow : (b ^ p ^ n - c) ^ p ^ m ∈ J := by
    rw [← Nat.sub_add_cancel hle, pow_add]
    exact J.mul_mem_left _ hm
  have hdiff := hJ _ hpow
  rw [sub_pow_char_pow] at hdiff
  have htotal := (Subalgebra.perfectClosure R B p).add_mem hdiff
    ((Subalgebra.perfectClosure R B p).pow_mem hc (p ^ m))
  rw [sub_add_cancel] at htotal
  exact mem_perfectClosure_of_pow_mem p b n
    (mem_perfectClosure_of_pow_mem p (b ^ p ^ n) m htotal)

/-- Algebraic step in Stacks 0CNF in characteristic `p`. The hypothesis is
the elementary-extension conclusion of Stacks 0CNC, stated for intermediate
algebras. The argument works for nonflat extensions and rings with nilpotents. -/
theorem exists_pow_mem_range_of_elementary_extensions
    (p : ℕ) [Fact p.Prime] [CharP B p]
    (helem : ∀ C : Subalgebra R B, C ≠ ⊤ →
      ∃ b : B, b ∉ C ∧ (b ^ 2 ∈ C ∧ b ^ 3 ∈ C ∨
        ∃ l : ℕ, l.Prime ∧ (l : B) * b ∈ C ∧ b ^ l ∈ C)) (b : B) :
    ∃ n : ℕ, b ^ p ^ n ∈ Set.range (algebraMap R B) := by
  let C := Subalgebra.perfectClosure R B p
  suffices C = ⊤ by
    change b ∈ C
    simp [this]
  by_contra hproper
  obtain ⟨x, hx, hsq | hprime⟩ := helem C hproper
  · have hpow (n : ℕ) : x ^ (n + 2) ∈ C := by
      induction n using Nat.twoStepInduction with
      | zero => exact hsq.1
      | one => exact hsq.2
      | more n h _ => exact (pow_add x (n + 2) 2) ▸ C.mul_mem h hsq.1
    have hxp : x ^ p ^ 1 ∈ C := by
      rw [pow_one, ← Nat.sub_add_cancel (Fact.out : p.Prime).two_le]
      exact hpow _
    exact hx (mem_perfectClosure_of_pow_mem p x 1 hxp)
  · obtain ⟨l, hl, hlx, hxpow⟩ := hprime
    by_cases heq : l = p
    · subst l
      exact hx (mem_perfectClosure_of_pow_mem p x 1 (by simpa using hxpow))
    · have hcop := (Nat.coprime_primes hl (Fact.out : p.Prime)).mpr heq
      have hbez := congrArg (Int.castRingHom B) (Nat.gcd_eq_gcd_ab l p)
      simp only [hcop.gcd_eq_one, Nat.cast_one, map_one, map_add, map_mul,
        Int.coe_castRingHom, Int.cast_natCast, CharP.cast_eq_zero B p,
        zero_mul, add_zero] at hbez
      apply hx
      have hprod := C.mul_mem (C.intCast_mem (l.gcdA p)) hlx
      simpa only [← mul_assoc, mul_comm ((l.gcdA p : ℤ) : B) (l : B),
        ← hbez, one_mul] using hprod

end HereditaryAtomicity.PrimeCounterexample

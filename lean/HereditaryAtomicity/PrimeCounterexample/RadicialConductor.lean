import HereditaryAtomicity.PrimeCounterexample.RadicialLocalization
import HereditaryAtomicity.PrimeCounterexample.RadicialResidue
import HereditaryAtomicity.PrimeCounterexample.RadicialPoints
import HereditaryAtomicity.PrimeCounterexample.RadicialSupport

/-!
# Frobenius descent for finite radicial algebras

The conductor of the relative perfect closure is a radical ideal of the
ambient algebra. At a minimal prime of this conductor, point separation
supplies a residue-field Frobenius lift. Clearing the residue error puts each
element in the relative perfect closure after a scalar multiplication. Finitely
many module generators give one scalar for the entire algebra, contradicting
the choice of the prime. This argument allows nonflat maps and nilpotents.
-/

namespace HereditaryAtomicity.PrimeCounterexample

universe u v
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]

/-- The largest ideal of the ambient algebra contained in `C`. -/
def subalgebraConductor (C : Subalgebra R B) : Ideal B where
  carrier := {x | ∀ b : B, x * b ∈ C}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy b
    rw [add_mul]
    exact C.add_mem (hx b) (hy b)
  smul_mem' := by
    intro r x hx b
    change (r * x) * b ∈ C
    simpa only [mul_left_comm, mul_assoc] using hx (r * b)

private theorem mem_subalgebra_of_mem_conductor (C : Subalgebra R B) {x : B}
    (hx : x ∈ subalgebraConductor C) : x ∈ C :=
  (mul_one x) ▸ hx 1

/-- The conductor of the relative perfect closure is radical. A power of
`x` in the conductor lets us test the Frobenius powers of all products `x * b`. -/
theorem isRadical_conductor_perfectClosure (p : ℕ) [Fact p.Prime] [CharP B p] :
    (subalgebraConductor (Subalgebra.perfectClosure R B p)).IsRadical := by
  let C := Subalgebra.perfectClosure R B p
  apply (Ideal.isRadical_iff_pow_one_lt p (Fact.out : p.Prime).one_lt).mpr
  intro x hx b
  obtain ⟨n, hn⟩ := hx (b ^ p)
  refine ⟨1 + n, ?_⟩
  rw [pow_add, pow_one p, pow_mul, mul_pow]
  exact hn

/-- A finite radicial algebra in characteristic `p` has elementwise Frobenius
return. The two radicial inputs are injectivity on primes and uniqueness of
field-valued points. The exponents may depend on the element. -/
theorem exists_pow_mem_range_of_finite_of_radicial
    (p : ℕ) [Fact p.Prime] [CharP B p] [Module.Finite R B]
    (hinj : Function.Injective (PrimeSpectrum.comap (algebraMap R B)))
    (hpoint : ∀ (K : Type v) [Field K] (f g : B →+* K),
      f.comp (algebraMap R B) = g.comp (algebraMap R B) → f = g) (b : B) :
    ∃ n : ℕ, b ^ p ^ n ∈ Set.range (algebraMap R B) := by
  let C := Subalgebra.perfectClosure R B p
  let J := subalgebraConductor C
  by_contra hfail
  have hb : b ∉ C := hfail
  have hproper : J ≠ ⊤ := by
    intro heq
    have h1 : (1 : B) ∈ J := heq ▸ Submodule.mem_top
    exact hb (by simpa only [one_mul] using (h1 b))
  obtain ⟨Q, hQ⟩ := Ideal.nonempty_minimalPrimes hproper
  let : Q.IsPrime := hQ.isPrime
  have hden (x : B) : ∃ s : R, algebraMap R B s ∉ Q ∧ algebraMap R B s * x ∈ C := by
    obtain ⟨n, s, t, hs, hres⟩ := exists_denominator_pow_sub_mem_prime_of_field_points p Q x
      (fun K _ f g hfg => DFunLike.congr_fun (hpoint K f g hfg) x)
    obtain ⟨a, ha, herr⟩ := exists_scalar_mul_mem_of_radical_minimalPrime hinj J Q
      (isRadical_conductor_perfectClosure p) hQ hres
    have hscaled : algebraMap R B (a * s) * x ^ p ^ n ∈ C := by
      have h := C.add_mem (mem_subalgebra_of_mem_conductor C herr) (C.algebraMap_mem (a * t))
      simpa only [map_mul, mul_sub, ← mul_assoc, sub_add_cancel] using h
    refine ⟨a * s, ?_, ?_⟩
    · rw [map_mul]
      exact Q.primeCompl.mul_mem ha hs
    · have hsm := C.algebraMap_mem (a * s)
      have hpos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
      have hpow : (algebraMap R B (a * s) * x) ^ p ^ n ∈ C := by
        have h := C.mul_mem (C.pow_mem hsm (p ^ n - 1)) hscaled
        rwa [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos, ← mul_pow] at h
      obtain ⟨k, hk⟩ := hpow
      exact ⟨n + k, by rwa [pow_add, pow_mul]⟩
  have : Module.Finite C B := Module.Finite.of_restrictScalars_finite R C B
  obtain ⟨s, hs, hall⟩ := exists_conductor_outside_prime_of_finite (R := C) Q (fun x => by
    obtain ⟨a, ha, hx⟩ := hden x
    exact ⟨algebraMap R C a, ha, ⟨⟨_, hx⟩, rfl⟩⟩)
  apply hs
  apply hQ.le
  intro x
  obtain ⟨c, hc⟩ := hall x
  exact hc ▸ c.property

section FieldPoints

open AlgebraicGeometry
open scoped TensorProduct

variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E] [Module.Finite A E]

/-- A finite map with unique field-valued lifts has elementwise Frobenius descent. -/
theorem exists_pow_mem_range_of_finite_of_field_points
    (p : ℕ) [Fact p.Prime] [CharP E p]
    (h : ∀ (K : Type u) [Field K] (f g : E →+* K),
      f.comp (algebraMap A E) = g.comp (algebraMap A E) → f = g) (x : E) :
    ∃ n : ℕ, x ^ p ^ n ∈ Set.range (algebraMap A E) :=
  exists_pow_mem_range_of_finite_of_radicial p (injective_comap_of_field_points _ h) h x

/-- The ring-level Frobenius implication of Stacks 0CNF for finite maps in prime
characteristic. Universal injectivity suffices even when the base map has kernel. -/
theorem exists_pow_mem_range_of_finite_of_universallyInjective
    (p : ℕ) [Fact p.Prime] [CharP E p]
    (h : UniversallyInjective (Spec.map (CommRingCat.ofHom (algebraMap A E)))) (x : E) :
    ∃ n : ℕ, x ^ p ^ n ∈ Set.range (algebraMap A E) :=
  exists_pow_mem_range_of_finite_of_field_points p
    ((universallyInjective_spec_iff_field_points _).mp h) x

/-- At a finite stage, uniqueness of lifts into a single algebraically closed
field suffices when the tensor square is of finite type over its ground field. -/
theorem exists_pow_mem_range_of_finite_of_geometric_points
    (p : ℕ) [Fact p.Prime] [CharP E p]
    (k Ω : Type*) [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    [Algebra k (E ⊗[A] E)] [Algebra.FiniteType k (E ⊗[A] E)]
    (h : ∀ f g : E →+* Ω, f.comp (algebraMap A E) = g.comp (algebraMap A E) → f = g)
    (x : E) : ∃ n : ℕ, x ^ p ^ n ∈ Set.range (algebraMap A E) :=
  exists_pow_mem_range_of_finite_of_field_points p
    (fun _ _ f g => field_points_unique_of_geometric_points k Ω h f g) x

end FieldPoints

end HereditaryAtomicity.PrimeCounterexample

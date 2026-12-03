import HereditaryAtomicity.CharTwoCounterexample.FibreDescent
import HereditaryAtomicity.PrimeCounterexample.SeminormalObstruction
import HereditaryAtomicity.PrimeCounterexample.CommonDivisorPartialNormalization
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.Locus

/-! # Recovering the marked stalk from a block and Frobenius powers

Take the base algebra to be the block coordinate ring. At an unramified
point with perfect closed residue field, the intermediate algebra containing
all fixed Frobenius powers has a single common denominator regular there.
-/

namespace HereditaryAtomicity.PrimeCounterexample

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- In the geometric application the scalar map sends the polynomial
coordinate to the chosen unscaled block. -/
def blockFrobeniusOrder (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
    (p d : ℕ) : Subalgebra R B := Algebra.adjoin R (Set.range (fun x : B => x^(p^d)))

theorem blockFrobeniusOrder_pow_mem (p d : ℕ) (x : B) :
    x^(p^d) ∈ blockFrobeniusOrder R B p d :=
  Algebra.subset_adjoin ⟨x,rfl⟩

/-- The fibre of the block algebra at an unramified closed point is
exactly that point, with its reduced scheme structure. -/
theorem blockFrobeniusOrder_fiber_eq (p d : ℕ) [Fact p.Prime] [Algebra.FiniteType R B]
    (q : Ideal B) [q.IsMaximal] [Algebra.IsUnramifiedAt R q] :
    (q.under (blockFrobeniusOrder R B p d)).map (algebraMap (blockFrobeniusOrder R B p d) B) = q := by
  let C := blockFrobeniusOrder R B p d
  let P := q.under C
  let I := P.map (algebraMap C B)
  let : Algebra.FiniteType C B := .of_restrictScalars_finiteType R C B
  let : Algebra.IsUnramifiedAt C q := .of_restrictScalars R q
  let := Localization.AtPrime.algebraOfLiesOver P q
  have hlocal := ((Algebra.isUnramifiedAt_iff_map_eq C P q).mp inferInstance).2
  have hI : I ≤ q := Ideal.map_le_iff_le_comap.mpr le_rfl
  apply hI.antisymm
  apply Ideal.le_of_localization_maximal
  intro M hM
  by_cases hIM : I ≤ M
  · have hqM : q ≤ M := by
      intro x hx
      let c : C := ⟨x^(p^d),blockFrobeniusOrder_pow_mem p d x⟩
      have hc : c ∈ P := q.pow_mem_of_mem hx _ (pow_pos (Fact.out : p.Prime).pos _)
      exact hM.isPrime.mem_of_pow_mem _ (hIM (Ideal.mem_map_of_mem (algebraMap C B) hc))
    have he := Ideal.IsMaximal.eq_of_le (inferInstance : q.IsMaximal) hM.ne_top hqM
    subst M
    change q.map _ ≤ (P.map (algebraMap C B)).map _
    rw [Localization.AtPrime.map_eq_maximalIdeal,Ideal.map_map,← IsScalarTower.algebraMap_eq]
    exact hlocal.ge
  · simp [IsLocalization.AtPrime.map_eq_top_of_not_le _ hIM]

/-- A single scalar congruent to one at the marked point clears the
entire normalized stage into the algebra of the block and the powers. -/
theorem exists_marked_block_denominator (p d : ℕ) [Fact p.Prime] [CharP B p]
    [Algebra.FiniteType R B] (q : Ideal B) [q.IsMaximal] [Algebra.IsUnramifiedAt R q]
    [Finite (B ⧸ q)] : ∃ c : blockFrobeniusOrder R B p d, (c : B) ∉ q ∧
      ∀ x : B, (c : B)*x ∈ blockFrobeniusOrder R B p d := by
  let C := blockFrobeniusOrder R B p d
  let P := q.under C
  let : Field (B ⧸ q) := Ideal.Quotient.field q
  let : CharP (B ⧸ q) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    simpa only [map_natCast,map_zero] using congrArg (Ideal.Quotient.mk q) (CharP.cast_eq_zero B p))
  let : Algebra.FiniteType C B := .of_restrictScalars_finiteType R C B
  let : Algebra.IsIntegral C B := ⟨fun x =>
    (isIntegral_algebraMap (R := C) (A := B) (x := ⟨x^(p^d),blockFrobeniusOrder_pow_mem p d x⟩)).of_pow
      (pow_pos (Fact.out : p.Prime).pos d)⟩
  let : Module.Finite C B := Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨inferInstance,inferInstance⟩
  have hsur : Function.Surjective ((Ideal.Quotient.mk (P.map (algebraMap C B))).comp (algebraMap C B)) := by
    rw [show P.map (algebraMap C B) = q from blockFrobeniusOrder_fiber_eq p d q]
    intro x
    obtain ⟨y,hy⟩ := (iterateFrobeniusEquiv (B ⧸ q) p d).surjective x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨⟨z^(p^d),blockFrobeniusOrder_pow_mem p d z⟩,?_⟩
    change Ideal.Quotient.mk q (z^(p^d)) = x
    exact (map_pow _ _ _).trans hy
  obtain ⟨c,hc,hclear⟩ := CharTwoCounterexample.exists_denominator_of_surjective_quotient P hsur
  refine ⟨c,fun h => (inferInstance : P.IsPrime).ne_top ((Ideal.eq_top_iff_one P).mpr
    (by simpa using P.sub_mem h hc)),?_⟩
  intro x
  obtain ⟨v,hv⟩ := hclear x
  exact hv ▸ v.property

/-- A prime of the chain subring has a compatible prime on every normalized
stage with pointwise Frobenius return. A shared nonzero marked endpoint
makes that prime a closed point on the normalized curve. -/
theorem exists_compatible_closed_point {Ω : Type*} [Field Ω] [Algebra R Ω]
    (p : ℕ) [Fact p.Prime] (A : Subalgebra R Ω) [IsDedekindDomain A]
    (S : Subring Ω) (P : Ideal S) [P.IsPrime]
    (hR : ∀ r : R, algebraMap R Ω r ∈ S)
    (hret : ∀ x ∈ A, ∃ n : ℕ, x^(p^n) ∈ S)
    (a : A) (ha : a ≠ 0) (haS : (a : Ω) ∈ S) (haP : (⟨(a : Ω),haS⟩ : S) ∈ P) :
    ∃ q : IsDedekindDomain.HeightOneSpectrum A,
      ∀ x : A, ∀ h : (x : Ω) ∈ S, x ∈ q.asIdeal ↔ (⟨(x : Ω),h⟩ : S) ∈ P := by
  let C : Subalgebra R A :=
    { S.comap A.val.toRingHom with algebraMap_mem' := hR }
  let f : C →+* S := (A.val.toRingHom.comp C.val.toRingHom).codRestrict S (fun x => x.property)
  let I := P.comap f
  let : I.IsPrime := Ideal.comap_isPrime _ _
  let : Algebra.IsIntegral C A := ⟨fun x => by
    obtain ⟨n,hn⟩ := hret x x.property
    exact (isIntegral_algebraMap (R := C) (A := A) (x := ⟨x^(p^n),hn⟩)).of_pow
      (pow_pos (Fact.out : p.Prime).pos n)⟩
  obtain ⟨q,-,hq,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal A)
    (by simp [← RingHom.ker_eq_comap_bot])
  have hcomp (x : A) (h : (x : Ω) ∈ S) : x ∈ q ↔ (⟨(x : Ω),h⟩ : S) ∈ P := by
    change (⟨x,h⟩ : C) ∈ q.under C ↔ (⟨x,h⟩ : C) ∈ I
    rw [he]
  exact ⟨⟨q,hq,fun h => ha (show a ∈ (⊥ : Ideal A) from h ▸ (hcomp a haS).mpr haP)⟩,hcomp⟩

/-- A normalized stage and the chosen strict-chain subring can be
incomparable. Intersecting them first makes pointwise Frobenius return
uniform on that stage. The common denominator is then an actual element
of the chain subring, regular at the specified prime. -/
theorem normalized_stage_le_chain_stalk {Ω : Type*} [Field Ω] [Algebra R Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (A : Subalgebra R Ω) [Algebra.FiniteType R A]
    (S : Subring Ω) (P : Ideal S) [P.IsPrime] (q : Ideal A) [q.IsMaximal]
    [Finite (A ⧸ q)] [Algebra.IsUnramifiedAt R q]
    (hR : ∀ r : R, algebraMap R Ω r ∈ S)
    (hret : ∀ x ∈ A, ∃ n : ℕ, x^(p^n) ∈ S)
    (hpoint : ∀ x : A, ∀ h : (x : Ω) ∈ S, (⟨(x : Ω),h⟩ : S) ∈ P → x ∈ q) :
    A.toSubring ≤ (LocalSubring.ofPrime S P).toSubring := by
  let C : Subalgebra R A :=
    { S.comap A.val.toRingHom with algebraMap_mem' := hR }
  let : CharP A p := A.val.toRingHom.charP Subtype.val_injective p
  let : Algebra.FiniteType C A := .of_restrictScalars_finiteType R C A
  obtain ⟨n,hn⟩ := exists_uniform_frobenius_return (R := C) (B := A) p (fun x => by
    obtain ⟨n,hn⟩ := hret x x.property
    exact ⟨n,⟨x^(p^n),hn⟩,rfl⟩)
  have hC : blockFrobeniusOrder R A p n ≤ C := by
    apply Algebra.adjoin_le
    rintro _ ⟨x,rfl⟩
    obtain ⟨b,hb⟩ := hn x
    change x^(p^n) ∈ C
    rw [← hb]
    exact b.property
  obtain ⟨c,hcq,hclear⟩ := exists_marked_block_denominator (R := R) p n q
  let d : S := ⟨((c : A) : Ω),hC c.property⟩
  have hd : d ∉ P := fun h => hcq (hpoint c (hC c.property) h)
  intro x hx
  exact (CommonDivisorCover.mem_stalk_iff S P).mpr ⟨d,hd,hC (hclear (⟨x,hx⟩ : A))⟩

end HereditaryAtomicity.PrimeCounterexample

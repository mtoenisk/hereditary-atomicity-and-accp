import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreRamification
import HereditaryAtomicity.PrimeCounterexample.ProtectedMultiplicities

/-!
# Persistence of the actual zero divisor in a tower of finite curves

Zeros are height-one primes of the stage containing the fixed dividend.
Their contractions are surjective by lying over. A reduced protected fibre
transports the exact normalized order at each zero. Seed degrees are measured
at the contracted ideal and hence are automatically preserved.
-/

namespace HereditaryAtomicity.PrimeCounterexample.ProtectedOrderPropagation

open IsDedekindDomain CharTwoCounterexample.SmallDivisorDescent OrdinaryFibreRamification
open scoped WithZero

noncomputable section

abbrev Zeros {A : Type*} [CommRing A] (f : A) := {P : HeightOneSpectrum A // f ∈ P.asIdeal}

private theorem finite_zeros {A : Type*} [CommRing A] [IsDedekindDomain A]
    (f : A) (hf : f ≠ 0) : Finite (Zeros f) := by
  have h := Ideal.finite_factors (I := Ideal.span {f}) (by simpa using hf)
  have h' : {P : HeightOneSpectrum A | f ∈ P.asIdeal}.Finite :=
    h.subset fun P hP => Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hP)
  exact h'

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]

/-- The contraction of an actual zero of a pullback. -/
def contract {f : A} {g : B} (hg : g = algebraMap A B f) (Q : Zeros g) : Zeros f :=
  ⟨Q.val.under A, by exact hg ▸ Q.property⟩

theorem contract_surjective {f : A} {g : B} (hg : g = algebraMap A B f) :
    Function.Surjective (contract hg) := by
  intro P
  obtain ⟨I, hmax, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) P.val.asIdeal
  let q : P.val.asIdeal.primesOver B := ⟨I, hmax.isPrime, hover⟩
  let Q := above P.val q
  let := hover
  have hQ : g ∈ Q.asIdeal := hg ▸ (I.mem_of_liesOver P.val.asIdeal f).mp P.property
  exact ⟨⟨Q, hQ⟩, Subtype.ext (HeightOneSpectrum.ext hover.over.symm)⟩

/-- A positive finite order at a zero of a nonzero dividend. -/
theorem zero_order_pos (f : A) (hf : f ≠ 0) (P : Zeros f) : 0 < (ord P.val f).toNat := by
  have hle := P.val.intValuation_le_one f
  have hne : P.val.intValuation f ≠ 1 :=
    fun h => (HeightOneSpectrum.intValuation_eq_one_iff.mp h) P.property
  have hlt : (P.val.intValuation f).log < (1 : ℤᵐ⁰).log :=
    (WithZero.log_lt_log (P.val.intValuation_ne_zero _ hf) one_ne_zero).mpr (lt_of_le_of_ne hle hne)
  simp only [WithZero.log_one] at hlt
  dsimp only [ord]
  omega

/-- The protected order on the upper zero equals that at its contraction. -/
theorem contract_preserves_order {f : A} {g : B} (hg : g = algebraMap A B f) (Q : Zeros g)
    (hred : ((contract hg Q).val.asIdeal.map (algebraMap A B)).IsRadical) :
    ord Q.val g = ord (contract hg Q).val f := by
  let P := (contract hg Q).val
  let : Q.val.asIdeal.LiesOver P.asIdeal := ⟨rfl⟩
  let q : P.asIdeal.primesOver B := ⟨Q.val.asIdeal, Q.val.isPrime, inferInstance⟩
  exact hg ▸ ord_eq_of_radical_map P q hred f

section Tower

variable {S : Type*} [CommRing S] (D : ℕ → Type*) [∀ i, CommRing (D i)]
    [∀ i, IsDedekindDomain (D i)] [∀ i, Algebra (D i) (D (i+1))]
    [∀ i, Module.Finite (D i) (D (i+1))] [∀ i, FaithfulSMul (D i) (D (i+1))]
    [∀ i, Algebra S (D i)] [∀ i, IsScalarTower S (D i) (D (i+1))]

/-- After the maximum of the starting stage and the original seed degrees
minus one, the largest zero multiplicity is positive, attained, and unchanged
at all later stages. The fibre hypothesis only concerns protected seed degrees. -/
theorem eventual_maximum (f : ∀ i, D i) (hf : ∀ i, f i ≠ 0)
    (hpull : ∀ i, f (i+1) = algebraMap (D i) (D (i+1)) (f i))
    (degree : Ideal S → ℕ)
    (hred : ∀ i (P : Zeros (f i)), degree (P.val.asIdeal.under S) ≤ i+1 →
      (P.val.asIdeal.map (algebraMap (D i) (D (i+1)))).IsRadical)
    (j : ℕ) (hunit : ¬ IsUnit (f j)) :
    ∃ c ≥ j, (∀ P : Zeros (f c), degree (P.val.asIdeal.under S) ≤ c+1) ∧
      ∃ R : ℕ, 0 < R ∧ ∀ i ≥ c,
        IsGreatest (Set.range (fun P : Zeros (f i) => (ord P.val (f i)).toNat)) R := by
  classical
  let Z (i : ℕ) := Zeros (f i)
  let (i : ℕ) : Fintype (Z i) := @Fintype.ofFinite _ (finite_zeros (f i) (hf i))
  let d (i) (P : Z i) := degree (P.val.asIdeal.under S)
  let o (i) (P : Z i) := (ord P.val (f i)).toNat
  let down (i) : Z (i+1) → Z i := contract (hpull i)
  let c := max j (Finset.univ.sup (d j) - 1)
  have hc := Nat.le_max_left j (Finset.univ.sup (d j) - 1)
  obtain ⟨hdeg,hfrozen⟩ := DivisorCutoff.frozen_multiplicities (Z := Z) d o down
    (fun i => contract_surjective (hpull i)) (fun i P => by
      change degree (P.val.asIdeal.under S) = degree ((P.val.asIdeal.under (D i)).under S)
      rw [Ideal.under_under]) (fun i Q hQ =>
      congrArg Int.toNat (contract_preserves_order (hpull i) Q (hred i (down i Q) hQ))) j
  have hne (i : ℕ) (hi : j ≤ i) : Nonempty (Z i) := by
    induction i, hi using Nat.le_induction with
    | base =>
      obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal (Ideal.span {f j}) (by simpa using hunit)
      have hmem : f j ∈ I := hle (Ideal.subset_span (Set.mem_singleton _))
      exact ⟨⟨⟨I,hI.isPrime,fun h => hf j (by simpa [h] using hmem)⟩,hmem⟩⟩
    | succ i _ ih =>
      obtain ⟨P⟩ := ih
      obtain ⟨Q, _⟩ := contract_surjective (hpull i) P
      exact ⟨Q⟩
  let : Nonempty (Z c) := hne c hc
  obtain ⟨hpos, hmax⟩ := DivisorCutoff.max_multiplicity_after_cutoff (Z := Z) o c
    (zero_order_pos (f c) (hf c)) hfrozen
  exact ⟨c, hc, hdeg, _, hpos, hmax⟩

end Tower
end
end HereditaryAtomicity.PrimeCounterexample.ProtectedOrderPropagation

import HereditaryAtomicity.PrimeCounterexample.CurveSeed
import HereditaryAtomicity.PrimeCounterexample.ProtectedOrderPropagation

/-! # Finite zero sets and their bounds on later affine stages

The original zeros give a single seed-degree bound for all their lifts.
Once those seed degrees are protected, reduced fibres preserve every
upper multiplicity bound, including the vacuous bound for a unit.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open IsDedekindDomain CharTwoCounterexample.SmallDivisorDescent ProtectedOrderPropagation

private theorem finite_zero_set {A : Type*} [CommRing A] [IsDedekindDomain A] (f : A) (hf : f ≠ 0) :
    {P : HeightOneSpectrum A | f ∈ P.asIdeal}.Finite :=
  (Ideal.finite_factors (I := Ideal.span {f}) (by simpa using hf)).subset
    fun P hP => Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hP)

/-- A uniform natural upper bound for the order of a nonzero affine function
at all of its zeros, with no nonunit assumption. -/
theorem exists_zero_order_bound {A : Type*} [CommRing A] [IsDedekindDomain A] (f : A) (hf : f ≠ 0) :
    ∃ N : ℕ, ∀ P : HeightOneSpectrum A, f ∈ P.asIdeal → ord P f ≤ N := by
  classical
  let h := finite_zero_set f hf
  refine ⟨h.toFinset.sup (fun P => (ord P f).toNat), fun P hP => ?_⟩
  have hm := Finset.le_sup (s := h.toFinset) (f := fun P => (ord P f).toNat) (h.mem_toFinset.mpr hP)
  omega

/-- All primes containing the dividend on this stage lie over a bounded
list on the polynomial seed. The bound refers to the seed residue degree. -/
theorem exists_seed_degree_bound (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [IsDedekindDomain A]
    [Algebra (CurveSeed.Ring p) A] (f : A) (hf : f ≠ 0) :
    ∃ d : ℕ, ∀ P : HeightOneSpectrum A, f ∈ P.asIdeal →
      Module.finrank (ZMod p) (CurveSeed.Ring p ⧸ P.asIdeal.under (CurveSeed.Ring p)) ≤ d := by
  classical
  let h := finite_zero_set f hf
  let degree (P : HeightOneSpectrum A) := Module.finrank (ZMod p)
    (CurveSeed.Ring p ⧸ P.asIdeal.under (CurveSeed.Ring p))
  exact ⟨h.toFinset.sup degree, fun P hP => Finset.le_sup (s := h.toFinset) (f := degree)
    (h.mem_toFinset.mpr hP)⟩

section Embedded

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
variable {A B : Subalgebra R K} [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite R B]

/-- Over reduced fibres the individual orders at a later stage inherit
any upper bound at the preceding stage. -/
theorem order_bound_of_radical_inclusion (h : A ≤ B) (f : A) {N : ℕ}
    (hord : ∀ P : HeightOneSpectrum A, f ∈ P.asIdeal → ord P f ≤ N)
    (hred : ∀ P : HeightOneSpectrum A, f ∈ P.asIdeal →
      (P.asIdeal.map (Subalgebra.inclusion h).toRingHom).IsRadical)
    (Q : HeightOneSpectrum B) (hQ : Subalgebra.inclusion h f ∈ Q.asIdeal) :
    ord Q (Subalgebra.inclusion h f) ≤ N := by
  let i := Subalgebra.inclusion h
  let := i.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subalgebra.inclusion_injective h)
  let : Module.Finite A B := Module.Finite.of_restrictScalars_finite R A B
  let q : Zeros (algebraMap A B f) := ⟨Q,hQ⟩
  let q' := contract (f := f) rfl q
  exact (contract_preserves_order (f := f) rfl q (hred q'.val q'.property)).le.trans
    (hord q'.val q'.property)

end Embedded

/-- A bound on seed degrees at the original stage protects its dividend's
zeros on every later finite stage, without an assumption on residue degrees
in the later stage. -/
theorem zero_mem_pointsOverDegreeLE_of_inclusion {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra (CurveSeed.Ring p) K]
    {A B : Subalgebra (CurveSeed.Ring p) K} [IsDedekindDomain A] [IsDedekindDomain B]
    [Module.Finite (CurveSeed.Ring p) B] (h : A ≤ B) (f : A) {d n : ℕ}
    (hdeg : ∀ P : HeightOneSpectrum A, f ∈ P.asIdeal →
      Module.finrank (ZMod p) (CurveSeed.Ring p ⧸ P.asIdeal.under (CurveSeed.Ring p)) ≤ d)
    (hd : d ≤ n) (Q : HeightOneSpectrum B) (hQ : Subalgebra.inclusion h f ∈ Q.asIdeal) :
    Q.asIdeal ∈ CurveSeed.pointsOverDegreeLE p B n := by
  let R := CurveSeed.Ring p
  let := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subalgebra.inclusion_injective h)
  let : Module.Finite A B := Module.Finite.of_restrictScalars_finite R A B
  have hdown : f ∈ (Q.under A).asIdeal := hQ
  have hb := (hdeg (Q.under A) hdown).trans hd
  change Module.finrank (ZMod p) (R ⧸ (Q.asIdeal.under A).under R) ≤ n at hb
  rw [Ideal.under_under] at hb
  exact CurveSeed.mem_pointsOverDegreeLE_of_liesOver p B (P := Q.asIdeal.under R) hb

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

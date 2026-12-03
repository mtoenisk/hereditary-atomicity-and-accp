import HereditaryAtomicity.PrimeCounterexample.ArtinSchreierPole
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Irreducibility from a pole of order prime to the characteristic -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial WithZero IsDedekindDomain
open scoped IntermediateField

theorem normalization_torsionFree_over_base (A K L : Type*) [CommRing A] [IsDomain A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] : Module.IsTorsionFree A (integralClosure A L) := by
  have : Module.IsTorsionFree A L := .trans_faithfulSMul A K L
  exact IsIntegralClosure.isTorsionFree (A := integralClosure A L) A L

/-- A single pole of order prime to the characteristic forces the whole
Artin–Schreier polynomial to be irreducible. The extension of the given
place is obtained from the integral closure in the field of one root. -/
theorem irreducible_artinSchreierPolynomial_of_pole {A K : Type*}
    [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) {p e m : ℕ} [Fact p.Prime] [CharP K p] (he : 0 < e)
    (hm : 0 < m) (hcop : p.Coprime m) {a : K} (hpole : v.valuation K a = exp (m : ℤ)) :
    Irreducible (artinSchreierPolynomial (p ^ e) a) := by
  classical
  let F := artinSchreierPolynomial (p ^ e) a
  have hF := artinSchreierPolynomial_isMonicOfDegree (p := p) he a
  have hq := Nat.one_lt_pow he.ne' (Fact.out : p.Prime).one_lt
  have hdeg : 0 < F.natDegree := lt_of_lt_of_eq (Nat.zero_lt_one.trans hq) hF.natDegree_eq.symm
  have hsep : F.Separable := (separable_def' F).mpr
    ⟨0, -1, by rw [show F.derivative = -1 from derivative_artinSchreierPolynomial he a]; simp⟩
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_aeval_eq_zero (k := AlgebraicClosure K) F
    (natDegree_pos_iff_degree_pos.mp hdeg).ne'
  have hint : IsIntegral K t := ⟨F, hF.monic, ht⟩
  have hdiv := minpoly.dvd K t ht
  let L := K⟮t⟯
  let t' : L := IntermediateField.AdjoinSimple.gen K t
  have hz : aeval t' F = 0 := by
    apply Subtype.ext
    change ((aeval (IntermediateField.AdjoinSimple.gen K t) F : K⟮t⟯) : AlgebraicClosure K) = 0
    rwa [IntermediateField.AdjoinSimple.coe_aeval_gen_apply]
  have ht' := (aeval_artinSchreierPolynomial_eq_zero_iff (p ^ e) a t').mp hz
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hint
  have : Algebra.IsSeparable K L := by
    apply (IntermediateField.isSeparable_adjoin_iff_isSeparable K (AlgebraicClosure K)).mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact hsep.of_dvd hdiv
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  let B := integralClosure A L
  have : Module.IsTorsionFree A B := normalization_torsionFree_over_base A K L
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A K L B
  have : Module.Finite A B := IsIntegralClosure.finite A K L B
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  obtain ⟨P, hP, hPv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) v.asIdeal
  let w : HeightOneSpectrum B := ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : w.asIdeal.LiesOver v.asIdeal := hPv
  let E := v.asIdeal.ramificationIdx' w.asIdeal
  have hE : 0 < E := Nat.pos_of_ne_zero
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot)
  have hdvd : p ^ e ∣ E := artinSchreier_ramification_dvd (v.valuation K) (w.valuation L)
    hq hE hm (hcop.pow_left e) (v.valuation_liesOver L w a).symm hpole ht'
  have hl : F.natDegree ≤ (minpoly K t).natDegree := calc
    F.natDegree = p ^ e := hF.natDegree_eq
    _ ≤ E := Nat.le_of_dvd hE hdvd
    _ ≤ Module.finrank K L := heightOne_ramification_le_finrank v w
    _ = (minpoly K t).natDegree := IntermediateField.adjoin.finrank hint
  have hEq : F = minpoly K t :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hF.monic hdiv hl
  change Irreducible F
  rw [hEq]
  exact minpoly.irreducible hint

end HereditaryAtomicity.PrimeCounterexample

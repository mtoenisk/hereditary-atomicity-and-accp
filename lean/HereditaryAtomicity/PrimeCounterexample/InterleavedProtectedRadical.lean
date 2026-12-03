import HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinarySeedRadical
import Mathlib.RingTheory.Ideal.GoingUp

/-! # Reduced fibres on the normalized ordinary stage of an interleaved tower -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn

open Polynomial OrdinaryPresentation OrdinaryFibreRamification
open scoped Polynomial WithZero

/-- An integral dividend divides a nonzero polynomial in the original seed.
This polynomial bounds the seed degrees of its zeros across all later orders. -/
theorem exists_seed_multiple {k A : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k[X] A]
    (f : A) (hf : f≠0) (hi : IsIntegral k[X] f) :
    ∃ g : k[X], g≠0 ∧ f ∣ algebraMap k[X] A g := by
  let I : Ideal A := Ideal.span {f}
  have hI : I.under k[X]≠⊥ := Ideal.under_ne_bot_of_integral_mem hf (Ideal.subset_span (Set.mem_singleton f)) hi
  obtain ⟨g,hg,hg₀⟩ := (I.under k[X]).ne_bot_iff.mp hI
  exact ⟨g,hg₀,Ideal.mem_span_singleton.mp hg⟩

/-- The fixed polynomial multiple controls the minimal polynomial of
the literal seed residue at any later raw prime containing the dividend. -/
theorem seed_minpoly_degree_of_multiple {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra k[X] A] [IsScalarTower k k[X] A] (P : Ideal A) [P.IsMaximal]
    {g : k[X]} (hg : g≠0) (hP : algebraMap k[X] A g ∈ P) :
    (minpoly k (Ideal.Quotient.mk P (algebraMap k[X] A X))).natDegree ≤ g.natDegree := by
  let : Field (A ⧸ P) := Ideal.Quotient.field P
  apply natDegree_le_of_dvd _ hg
  apply minpoly.dvd
  change aeval (algebraMap A (A ⧸ P) (algebraMap k[X] A X)) g=0
  simp only [aeval_algebraMap_apply,aeval_X_left_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hP

variable {p : ℕ} [Fact p.Prime] {A B D : Type*} [CommRing A] [IsDomain A]
    [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [CharP B p] [CommRing D] {ι : Type*} [Fintype ι]
    {j : A →+* D} {seed e : A} {x y : D} {I : ι ↪ Ideal A}
    {k : Subfield (AlgebraicClosure (ZMod p))} [Fintype k] {i : ℕ}
    (q : Round p j seed e x y I k i)

local notation "π" => algebraMap A B
local notation "E" => Ring (π e) 0 (q.lower.map π) q.choice.m q.choice.n

set_option maxHeartbeats 700000 in
/-- Each protected contraction gives a reduced fibre in the normalized
presentation with the actual corrected lower polynomial. -/
theorem Round.normalized_protected_radical (hF : q.lower.natDegree<q.choice.n)
    (J : Ideal B) [J.IsMaximal] (covered : (minpoly (ZMod p) (Ideal.Quotient.mk (J.under A) seed)).natDegree ≤ i) :
    (J.map (algebraMap B E)).IsRadical := by
  let L := B ⧸ J
  let : Field L := Ideal.Quotient.field J
  let ψ : B →+* L := Ideal.Quotient.mk J
  let : CharP L p := (CharP.charP_iff_prime_eq_zero (R := L) (Fact.out : p.Prime)).mpr (by
    simpa only [map_natCast,map_zero] using congrArg ψ (CharP.cast_eq_zero B p))
  let φ := ψ.comp π
  have hP : (J.under A).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal J
  obtain ⟨a,ha⟩ := q.covers _ hP covered
  have hφ : RingHom.ker φ = I a := (show RingHom.ker φ=J.under A from Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem).trans ha
  have hs := q.choice.specialize_separable φ (ha ▸ hP) hφ
  have hpoly := congrArg (Polynomial.map (pointResidueHom φ hφ)) (q.residue a)
  simp only [map_pointResidueHom_map_quotient] at hpoly
  have eqp : (q.lower.map π).map ψ=q.choice.lower.map φ := (Polynomial.map_map ..).trans hpoly
  have hj : RingHom.ker (algebraMap B L)=J := Ideal.mk_ker
  rw [← hj]
  apply radical_map_of_reduced_fibre (k := L) (Ideal.Quotient.mk_surjective (I := J))
  apply reduced_specialization (π e) 0 (q.lower.map π) q.choice.m_pos (natDegree_map_le.trans_lt hF)
  · intro hz
    change φ e = 0 at hz
    refine ⟨?_,fun h => q.choice.tame ((CharP.cast_eq_zero_iff L p q.choice.m).mp h),?_⟩
    · simp [coeff_map,q.constant]
    · change (endpointZeroPolynomial (ψ 0) ((q.lower.map π).map ψ) q.choice.n).Separable
      rw [eqp]
      simpa only [ordinarySpecialization,ite_eq_left hz,endpointZeroPolynomial,map_zero,sub_zero] using hs
  · intro hn
    change φ e ≠ 0 at hn
    change (ratioEliminant (φ e) (ψ 0) ((q.lower.map π).map ψ) q.choice.m q.choice.n).Separable
    rw [eqp]
    simpa only [ordinarySpecialization,ite_eq_right hn,map_zero] using hs


/-- A cutoff chosen once in the dividend's source order protects its zeroes
in every normalized ordinary successor, including after pure steps. -/
theorem Round.normalized_radical_of_seed_multiple [Algebra (ZMod p)[X] A]
    [IsScalarTower (ZMod p) (ZMod p)[X] A]
    (hs : seed=algebraMap (ZMod p)[X] A X)
    {A₀ : Type*} [CommRing A₀] [Algebra (ZMod p)[X] A₀]
    (lift : A₀ →ₐ[(ZMod p)[X]] A) (f : A₀) {g : (ZMod p)[X]}
    (hg : g≠0) (multiple : f ∣ algebraMap (ZMod p)[X] A₀ g) (cut : g.natDegree ≤ i)
    (hF : q.lower.natDegree<q.choice.n) (J : Ideal B) [J.IsMaximal] (hz : π (lift f) ∈ J) :
    (J.map (algebraMap B E)).IsRadical := by
  let P := J.under A
  let : P.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal J
  have hdiv := map_dvd lift multiple
  rw [lift.commutes] at hdiv
  have hmem : algebraMap (ZMod p)[X] A g ∈ P := P.mem_of_dvd hdiv hz
  apply q.normalized_protected_radical hF
  rw [hs]
  exact (seed_minpoly_degree_of_multiple P hg hmem).trans cut

end HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn

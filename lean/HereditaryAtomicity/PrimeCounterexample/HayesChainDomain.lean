import HereditaryAtomicity.PrimeCounterexample.HayesAffineTower
import HereditaryAtomicity.PrimeCounterexample.ArtinSchreierIrreducible
import Mathlib.FieldTheory.SeparableDegree

/-! # Integral Artin–Schreier chains with a marked pole

A stage is represented inside a field carrying a discrete place. If the next
right-hand side has positive pole order prime to the characteristic, the
adjoined root generates the entire extension of the prescribed degree. At a
prolongation the old scale's order is multiplied by that degree, and the new
root's pole order is the former right-hand side's order.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial WithZero IsDedekindDomain
open scoped IntermediateField

universe u
variable {A : Type u} [CommRing A] {p e : ℕ} [Fact p.Prime]

/-- A realization of the current affine stage in a valued field. The two
orders belong to the fixed coefficient and to the next right-hand side. -/
structure ArtinSchreierStage.Pole (s : ArtinSchreierStage A) (p : ℕ) (c : A) where
  K : Type u
  [field : Field K]
  [charP : CharP K p]
  coord : s.ring →+* K
  injective : Function.Injective coord
  V : Type u
  [ring : CommRing V]
  [dedekind : IsDedekindDomain V]
  [algebra : Algebra V K]
  [fractions : IsFractionRing V K]
  point : HeightOneSpectrum V
  scaleOrder : ℕ
  nextOrder : ℕ
  positive : 0 < nextOrder
  coprime : p.Coprime nextOrder
  scaleVal : point.valuation K (coord (algebraMap A s.ring c)) = exp (scaleOrder : ℤ)
  nextVal : point.valuation K (coord (algebraMap A s.ring c * s.last)) = exp (nextOrder : ℤ)

namespace ArtinSchreierStage.Pole

attribute [instance] field charP ring dedekind algebra fractions

private theorem injective_map_adjoin {B K : Type*} [CommRing B] [Field K]
    (j : B →+* K) (hj : Function.Injective j) (f : B[X]) (hm : f.Monic)
    (F : K[X]) (hF : f.map j = F) :
    Function.Injective (AdjoinRoot.map j f F hF.symm.dvd) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
  have hmk : AdjoinRoot.map j f F hF.symm.dvd (AdjoinRoot.mk f a) =
      AdjoinRoot.mk F (a.map j) := by
    rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← AdjoinRoot.aeval_eq, aeval_def, eval₂_map]
    rfl
  rw [hmk, AdjoinRoot.mk_eq_zero, AdjoinRoot.mk_eq_zero, ← hF]
  exact (map_dvd_map j hj hm).mp

variable {s : ArtinSchreierStage A} {c : A}

/-- Each root step preserves the marked pole and raises its ramification
index by exactly the degree of the additive polynomial. -/
theorem next (P : s.Pole p c) (he : 0 < e) : Nonempty ((s.next (p^e) c).Pole p c) := by
  classical
  let q := p^e
  let a := algebraMap A s.ring c * s.last
  let f := artinSchreierPolynomial q a
  let F := artinSchreierPolynomial q (P.coord a)
  have : CharP s.ring p := P.coord.charP P.injective p
  have hf := (artinSchreierPolynomial_isMonicOfDegree (p := p) he a).monic
  have hF := artinSchreierPolynomial_isMonicOfDegree (p := p) he (P.coord a)
  have hmap : f.map P.coord = F := by simp only [f, F, artinSchreierPolynomial,
    Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  have hirr : Irreducible F :=
    irreducible_artinSchreierPolynomial_of_pole P.point he P.positive P.coprime P.nextVal
  let : Fact (Irreducible F) := ⟨hirr⟩
  let L := AdjoinRoot F
  have : CharP L p := charP_of_injective_algebraMap (algebraMap P.K L).injective p
  let t : L := AdjoinRoot.root F
  let j := AdjoinRoot.map P.coord f F hmap.symm.dvd
  have hj : Function.Injective j := injective_map_adjoin P.coord P.injective f hf F hmap
  have heq : t^q - t = algebraMap P.K L (P.coord a) := by
    apply (aeval_artinSchreierPolynomial_eq_zero_iff q (P.coord a) t).mp
    exact (AdjoinRoot.aeval_eq F).trans AdjoinRoot.mk_self
  have hgen : P.K⟮t⟯ = ⊤ := IntermediateField.adjoin_root_eq_top F
  have hsep : F.Separable := (separable_def' F).mpr
    ⟨0, -1, by rw [show F.derivative = -1 from derivative_artinSchreierPolynomial he _]; simp⟩
  let : Algebra.IsSeparable P.K L := by
    apply (IntermediateField.isSeparable_top P.K L).mp
    rw [← hgen]
    apply (IntermediateField.isSeparable_adjoin_iff_isSeparable P.K L).mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact hsep.of_dvd (minpoly.dvd P.K t ((aeval_artinSchreierPolynomial_eq_zero_iff q _ t).mpr heq))
  let : FiniteDimensional P.K L := hF.monic.finite_adjoinRoot
  let W := integralClosure P.V L
  have : Module.IsTorsionFree P.V W := normalization_torsionFree_over_base P.V P.K L
  have : IsDedekindDomain W := IsIntegralClosure.isDedekindDomain P.V P.K L W
  have : Module.Finite P.V W := IsIntegralClosure.finite P.V P.K L W
  have : IsFractionRing W L := IsIntegralClosure.isFractionRing_of_finite_extension P.V P.K L W
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := W) P.point.asIdeal
  let w : HeightOneSpectrum W := ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot P.point.ne_bot Q⟩
  have : w.asIdeal.LiesOver P.point.asIdeal := hQv
  obtain ⟨_, hram, hroot⟩ := heightOne_artinSchreier_minpoly_of_pole P.point w he P.positive
    P.coprime P.nextVal heq hgen
  have hscale : w.valuation L (algebraMap P.K L (P.coord (algebraMap A s.ring c))) =
      exp ((q * P.scaleOrder : ℕ) : ℤ) := by
    rw [← P.point.valuation_liesOver L w, hram, P.scaleVal, ← exp_nsmul, Int.nsmul_eq_mul, Nat.cast_mul]
  have hroot' : w.valuation L t = exp (P.nextOrder : ℤ) := by
    have ht0 : w.valuation L t ≠ 0 := by
      intro hz
      rw [hz, log_zero] at hroot
      have := P.positive
      omega
    exact (WithZero.exp_log ht0).symm.trans (congrArg exp hroot)
  have hbase : j (algebraMap A (s.next q c).ring c) = algebraMap P.K L (P.coord (algebraMap A s.ring c)) :=
    AdjoinRoot.map_of ..
  have hlast : j (s.next q c).last = t := AdjoinRoot.map_root ..
  refine ⟨{
    K := L
    coord := j
    injective := hj
    V := W
    point := w
    scaleOrder := q * P.scaleOrder
    nextOrder := q * P.scaleOrder + P.nextOrder
    positive := Nat.add_pos_right _ P.positive
    coprime := ?_
    scaleVal := (congrArg (w.valuation L) hbase).trans hscale
    nextVal := ?_ }⟩
  · apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    have hdiv : p ∣ q * P.scaleOrder := (dvd_pow (dvd_refl p) he.ne').trans (dvd_mul_right q _)
    exact fun h => (Fact.out : p.Prime).coprime_iff_not_dvd.mp P.coprime ((Nat.dvd_add_right hdiv).mp h)
  · exact (congrArg (w.valuation L) (j.map_mul
      (algebraMap A (s.next q c).ring c) (s.next q c).last)).trans (by
        rw [hbase, hlast, map_mul, hscale, hroot', Nat.cast_add, exp_add])

/-- A marked pole certifies that every length of the actual affine chain is
an integral domain. No assumptions about the constant residue field are needed. -/
theorem chain (P : s.Pole p c) (he : 0 < e) (n : ℕ) : Nonempty ((s.chain (p^e) c n).Pole p c) := by
  induction n with
  | zero => exact ⟨P⟩
  | succ n ih =>
    rw [show s.chain (p^e) c (n+1) = (s.chain (p^e) c n).next (p^e) c from
      Function.iterate_succ_apply' _ _ _]
    exact ih.elim fun Q => Q.next he

omit [Fact p.Prime] in
theorem domain (P : s.Pole p c) : IsDomain s.ring :=
  P.injective.isDomain P.coord

theorem chain_domain (P : s.Pole p c) (he : 0 < e) (n : ℕ) :
    IsDomain (s.chain (p^e) c n).ring := (P.chain he n).elim domain

end ArtinSchreierStage.Pole
end HereditaryAtomicity.PrimeCounterexample

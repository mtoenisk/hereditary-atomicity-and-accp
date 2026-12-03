import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveBoundary

/-! # The ordinary mixed successor without transverse coordinates

In dimension one the right-hand side of the tagged equation is zero.
Restricting the constant coefficient of the cubic to be nonzero rules out
the simultaneous vanishing of both new coordinates at every prime.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedOrdinarySuccessor.Data

open Polynomial IsDedekindDomain MixedIncidence OrdinaryPresentation MixedOrdinary
open scoped Polynomial WithZero

variable {A ι k K V : Type*} [CommRing A] [Fintype ι] [Field k] [Algebra k A]
  [Algebra.FinitePresentation k A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]

/-- With no transverse coordinate, the cubic constant excludes the entire
common zero locus of the endpoint and ratio. The usual Newton-side
certificate then produces the normal successor on this explicit open. -/
theorem exists_zero_transverse_normal_open {p : ℕ} [CharP k p] [CharP K p]
    {S : Type*} [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] [IsNoetherianRing S]
    [Algebra S A] [Module.Finite S A] [Module.Flat S A]
    (D : Data A ι) (v : HeightOneSpectrum V) (hv : D.Boundary (k := k) (K := K) v)
    (hp : p.Prime) (adm : D.Admissible p) (he : D.e ≠ 0) (hb : D.b = 0)
    (hinf : ¬ Module.Finite k A) (hold : ∀ q : PrimeSpectrum A, q.asIdeal.height ≤ 1 →
      Algebra.IsSmoothAt k q.asIdeal) (hgen : Algebra.adjoin k (Set.range D.tag) = ⊤) :
    ∃ H : Parameters k, H ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c H ≠ 0 →
      c 0 ≠ 0 ∧ D.NormalStep (K := K) v c := by
  have hmc : (D.m : k) ≠ 0 := fun hz => adm.tame ((CharP.cast_eq_zero_iff k p D.m).mp hz)
  obtain ⟨a,ha,ho⟩ := exists_tagged_open_over_old_smooth_locus hinf hold D.e D.b he D.N
    D.m D.n adm.m_pos hmc D.tag hgen D.slot adm.slot_injective adm.slot_pos
    (fun c => taggedTail_natDegree_lt D.tag D.slot c adm.six_lt adm.slot_lt)
  refine ⟨a * MvPolynomial.X (0 : Fin 4), mul_ne_zero ha (MvPolynomial.X_ne_zero _),?_⟩
  intro c hc
  rw [map_mul,MvPolynomial.eval_X] at hc
  have h₀ := right_ne_zero_of_mul hc
  refine ⟨h₀,normalStep_of_smooth_height_one D (S := S) hp v hv adm he c ?_⟩
  intro Q hQ
  apply ho c (left_ne_zero_of_mul hc) Q hQ
  by_contra! hz
  have hmem := (old_equations_of_axis_zero D.e (D.b^D.N) (D.tail c) adm.m_pos
    (by have := adm.six_lt; omega) Q.asIdeal hz.1 hz.2).2
  have hcoeff : (D.tail c).coeff 0 = algebraMap k A (c 0) :=
    taggedTail_coeff_zero D.tag D.slot adm.slot_pos ..
  have hu : IsUnit (D.b ^ D.N - (D.tail c).coeff 0) := by
    rw [hb,zero_pow adm.pow_pos.ne',hcoeff,zero_sub]
    exact ((isUnit_iff_ne_zero.mpr h₀).map (algebraMap k A)).neg
  exact Q.isPrime.ne_top (Q.asIdeal.eq_top_of_isUnit_mem hmem (hu.map _))

end HereditaryAtomicity.PrimeCounterexample.MixedOrdinarySuccessor.Data

import HereditaryAtomicity.PrimeCounterexample.MixedOrdinarySuccessor
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreParameters
import Mathlib.FieldTheory.Finite.Valuation
import Mathlib.RingTheory.IntegralClosure.GoingDown

/-!
# Choosing the two exponents for a mixed ordinary boundary

All old tags and the transverse right side are fixed before the choice.
A bound on the finitely many coefficient poles works for every cubic in
the constants and allows an arbitrary loss budget and second-exponent cutoff.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedOrdinarySuccessor.Data

open scoped Polynomial WithZero
open Polynomial IsDedekindDomain

variable {A ι k K V : Type*} [CommRing A] [Fintype ι] [Field k] [Algebra k A]
  [Field K] [Algebra A K] [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]

def withExponents (D : Data A ι) (m n : ℕ) : Data A ι :=
  { D with m := m, n := n }

open scoped IntermediateField in
/-- The geometric constants are algebraic over the prime field, so every
valuation restricts trivially on their multiplicative group. -/
theorem valuation_constants_le_one (k₀ : Type*) [Field k₀] [Finite k₀]
    [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k] (φ : k →+* K) (u : Valuation K ℤᵐ⁰) (a : k) :
    u (φ a) ≤ 1 := by
  let E := k₀⟮a⟯
  let z : E := ⟨a,IntermediateField.mem_adjoin_simple_self k₀ a⟩
  let : FiniteDimensional k₀ E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := k₀) a)
  let : Finite E := Module.finite_of_finite k₀
  exact FiniteField.valuation_algebraMap_le_one (u.comap φ) z

/-- Choose the first exponent from the old coefficients. Once it is fixed,
every prescribed lower bound on the second exponent can be met with prime
total degree, arbitrarily small relative pole loss, and the actual Newton
side for all cubic corrections simultaneously. -/
theorem exists_boundary_exponents (D : Data A ι) {p : ℕ} (hp : p.Prime)
    (v : HeightOneSpectrum V) (hN : 0 < D.N) (hslot : Function.Injective D.slot)
    (hpos : ∀ i, 0 < D.slot i) (hpole : 0 < (v.valuation K (algebraMap A K D.e)).log)
    (hconst : ∀ x : k, v.valuation K (algebraMap A K (algebraMap k A x)) ≤ 1)
    (firstMin : ℕ) :
    ∃ m, firstMin < m ∧ ∀ secondMin loss : ℕ, ∃ n, secondMin < n ∧ loss*m < m+n ∧
      (D.withExponents m n).Admissible p ∧
      (D.withExponents m n).Boundary (k := k) (K := K) v := by
  classical
  let i := algebraMap A K
  let F := (D.tail (0 : Fin 4 → k)).map i
  let G := F - C (i (D.b^D.N))
  let u := v.valuation K
  let P := (u (i D.e)).log.natAbs
  let weights := fun j => (u (G.coeff j)).log.natAbs
  let W := G.support.sup weights
  let slotMax := Finset.univ.sup D.slot
  obtain ⟨m, hm, hpm, -⟩ := exists_pristine_pole_order hp (firstMin + 2*W + 1) 0
  refine ⟨m, by omega, ?_⟩
  intro secondMin loss
  obtain ⟨M, hM, hprime⟩ := Nat.exists_infinite_primes
    (2*m + 2*G.natDegree + slotMax + secondMin + loss*m + m*P + p + 7)
  let n := M-m
  have hsum : m+n = M := by dsimp [n]; omega
  have hn : secondMin < n := by dsimp [n]; omega
  have hslots : ∀ j, D.slot j < n := fun j => by
    have h : D.slot j ≤ slotMax := Finset.le_sup (f := D.slot) (Finset.mem_univ j)
    dsimp [n]
    omega
  have hbd : m*P < m+n := by omega
  refine ⟨n,hn,by omega,⟨hN,by change 0 < m; omega,by change 6 < n; dsimp [n]; omega,
    hpm, hsum ▸ hprime,by change p ≠ m+n; omega,hslot,hpos,hslots⟩,?_⟩
  apply boundary_of_zero_cubic (D.withExponents m n) v (show 0 < m by omega) hpole hbd hconst
  change OrdinaryInfinity.CoefficientSide u (i D.e) (i (D.b^D.N)) F m n
  have he : i D.e ≠ 0 := by
    intro hz
    change 0 < (u (i D.e)).log at hpole
    simp [hz] at hpole
  intro j hj
  change j ∈ G.support at hj
  change u (G.coeff j)^(m+n) ≤ u ((i D.e)^m)^(n-j)
  have hj' := le_natDegree_of_mem_supp j hj
  have hw : weights j ≤ W := Finset.le_sup (f := weights) hj
  have hnat : (m+n) * weights j ≤ (n-j)*m := calc
    _ = weights j*(m+n) := Nat.mul_comm _ _
    _ ≤ weights j*(2*(n-j)) := Nat.mul_le_mul_left _ (by dsimp [n]; omega)
    _ = (n-j)*(2*weights j) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  apply (WithZero.log_le_log (pow_ne_zero _ ((map_ne_zero u).mpr (mem_support_iff.mp hj)))
    (pow_ne_zero _ ((map_ne_zero u).mpr (pow_ne_zero _ he)))).mp
  change (u (G.coeff j)^(m+n)).log ≤ (u ((i D.e)^m)^(n-j)).log
  rw [u.map_pow]
  simp only [WithZero.log_pow,Int.nsmul_eq_mul]
  have habs : (u (G.coeff j)).log ≤ (weights j : ℤ) := Int.le_natAbs
  have hp1 : 1 ≤ (u (i D.e)).log := hpole
  calc
    _ ≤ (↑(m+n) : ℤ) * (weights j : ℤ) := mul_le_mul_of_nonneg_left habs (by positivity)
    _ ≤ ↑(n-j) * (m : ℤ) := by exact_mod_cast hnat
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa using mul_le_mul_of_nonneg_left hp1 (show 0 ≤ (m : ℤ) by positivity)) (by positivity)

/-- Starting from the retained-coordinate projection and the old geometric
stage, choose the two exponents in order and only then the geometric
exceptional equation. This is independent of the later field and cubic. -/
theorem exists_exponents_normal_step_open {p : ℕ} [CharP k p] [Algebra.FinitePresentation k A]
    [IsDomain A] [IsFractionRing A K] [CharP K p] (hp : p.Prime)
    (D : Data A ι) (v : HeightOneSpectrum V) (hN : 0 < D.N)
    (hslot : Function.Injective D.slot) (hpos : ∀ i, 0 < D.slot i)
    (hpole : 0 < (v.valuation K (algebraMap A K D.e)).log)
    (hconst : ∀ x : k, v.valuation K (algebraMap A K (algebraMap k A x)) ≤ 1)
    {S : Type*} [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] [IsNoetherianRing S]
    [Algebra S A] [Module.Finite S A] [Module.Flat S A]
    (s : ℕ) [Algebra (MixedIncidence.Retained s k)[X] A]
    [FaithfulSMul (MixedIncidence.Retained s k)[X] A]
    [IsScalarTower k (MixedIncidence.Retained s k)[X] A]
    [Algebra.HasGoingDown (MixedIncidence.Retained s k)[X] A]
    (hold : ∀ q : PrimeSpectrum A, q.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k q.asIdeal)
    (θ : k) (hgen : Algebra.adjoin k (Set.range D.tag) = ⊤)
    (he : algebraMap (MixedIncidence.Retained s k)[X] A X = D.e)
    (hb : algebraMap (MixedIncidence.Retained s k)[X] A
      (C (MixedOrdinary.transverse θ (fun j : Fin (s+1) =>
        (MvPolynomial.X j : MixedIncidence.Retained s k)))) = D.b)
    (firstMin : ℕ) :
    ∃ m, firstMin < m ∧ ∀ secondMin loss : ℕ, ∃ n, secondMin < n ∧ loss*m < m+n ∧
      let T := D.withExponents m n
      T.Admissible p ∧ T.Boundary (k := k) (K := K) v ∧
        ∃ H : MixedIncidence.Parameters k, H ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c H ≠ 0 →
          T.NormalStep (K := K) v c := by
  obtain ⟨m,hm,hn⟩ := D.exists_boundary_exponents hp v hN hslot hpos hpole hconst firstMin
  refine ⟨m,hm,fun nmin loss => ?_⟩
  obtain ⟨n,hmn,hl,ha,hv⟩ := hn nmin loss
  exact ⟨n,hmn,hl,ha,hv,(D.withExponents m n).exists_normal_step_open (S := S)
    hp v hv s hold θ ha hgen he hb⟩

end HereditaryAtomicity.PrimeCounterexample.MixedOrdinarySuccessor.Data

import HereditaryAtomicity.PrimeCounterexample.FibreInterpolation
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreChoice
import HereditaryAtomicity.PrimeCounterexample.OrdinaryInfinity

/-!
# Ordinary curve coefficients with simultaneous pole and residue control

The interpolation space is chosen before either exponent. Its single pole
bound applies to every free coefficient of the eventual equation.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open Polynomial
open scoped Polynomial WithZero

variable {p : ℕ} [Fact p.Prime]
variable {A K ι : Type*} [CommRing A] [Field K] [Algebra A K]
variable [Algebra (ZMod p) A] [Fintype ι]

/-- The choices for one round, including the arithmetic separation test on
the polynomials of the actual ring fibres. The constant of the lower
polynomial is one, so the right side of the ordinary equation is zero. -/
structure CurveEquation (p : ℕ) [Fact p.Prime] {A K ι : Type*} [CommRing A] [Field K]
    [Algebra A K] [Fintype ι] (e : A) (v : Valuation K ℤᵐ⁰)
    (I : ι ↪ Ideal A) (twists : Finset (AlgebraicClosure (ZMod p))ˣ) (round : ℕ) where
  m : ℕ
  n : ℕ
  lower : A[X]
  m_pos : 0 < m
  late : round ≤ m
  tame : ¬ p ∣ m
  prime : (m+n).Prime
  different : m+n ≠ p
  newtonDegree : m * (v (algebraMap A K e)).log.natAbs < m+n
  loss : 2 ^ (round+3) * m < m+n
  degree_lt : lower.natDegree < n
  constant : lower.coeff 0 = 1
  powers : ∀ j, ∃ a : A, lower.coeff j = a ^ p
  side : OrdinaryInfinity.CoefficientSide v (algebraMap A K e) 0 (lower.map (algebraMap A K)) m n
  irreducible : ∀ i, Irreducible (ordinarySpecialization (Ideal.Quotient.mk (I i) e)
    (lower.map (Ideal.Quotient.mk (I i))) m n)
  nonzero : ∀ i (φ : A →+* AlgebraicClosure (ZMod p)) (hφ : RingHom.ker φ = I i) y,
    (((ordinarySpecialization (Ideal.Quotient.mk (I i) e)
      (lower.map (Ideal.Quotient.mk (I i))) m n).map (pointResidueHom φ hφ)).IsRoot y) → y ≠ 0
  separates : ∀ i j (φ ψ : A →+* AlgebraicClosure (ZMod p))
    (hφ : RingHom.ker φ = I i) (hψ : RingHom.ker ψ = I j), φ ≠ ψ →
    ∀ y z : AlgebraicClosure (ZMod p),
      (((ordinarySpecialization (Ideal.Quotient.mk (I i) e)
        (lower.map (Ideal.Quotient.mk (I i))) m n).map (pointResidueHom φ hφ)).IsRoot y) →
      (((ordinarySpecialization (Ideal.Quotient.mk (I j) e)
        (lower.map (Ideal.Quotient.mk (I j))) m n).map (pointResidueHom ψ hψ)).IsRoot z) →
      z / y ∉ Units.val '' (twists : Set (AlgebraicClosure (ZMod p))ˣ)

omit [Fact p.Prime] [Algebra (ZMod p) A] in
private theorem lower_coeff {b : ℕ} (θ : Fin b → A) (j : ℕ) :
    (ordinaryCorrection p θ).coeff (j+1) = if hj : j < b then (θ ⟨j,hj⟩) ^ p else 0 := by
  by_cases hj : j < b
  · simp [ordinaryCorrection, coeff_one, coeff_X_mul, hj]
  · simp [ordinaryCorrection, coeff_one, coeff_X_mul, hj, ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj)]

omit [Fact p.Prime] [Algebra (ZMod p) A] in
private theorem lower_degree {b : ℕ} (θ : Fin b → A) : (ordinaryCorrection p θ).natDegree ≤ b := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  rintro (_ | j) hj
  · omega
  · rw [lower_coeff]
    simp only [dite_eq_right (show ¬ j < b by omega)]

/-- Choose the interpolation space, both exponents and the global pth-power
coefficients, simultaneously satisfying the Newton inequalities and all
prescribed degree and root-ratio conditions on the finite set. -/
theorem exists_curveEquation [Algebra.FiniteType (ZMod p) A] [CharP A p]
    (e : A) (v : Valuation K ℤᵐ⁰) (hP : 0 < (v (algebraMap A K e)).log)
    (I : ι ↪ Ideal A) (hI : ∀ i, (I i).IsMaximal)
    (hsu : ∀ i, ClosedPointHsuEstimate p (I i) (hI i))
    (twists : Finset (AlgebraicClosure (ZMod p))ˣ) (hFrob : ∀ x ∈ twists, x ^ p ∈ twists)
    (hinv : ∀ x ∈ twists, x⁻¹ ∈ twists) (round : ℕ) :
    Nonempty (CurveEquation p e v I twists round) := by
  classical
  let pole (a : A) := (v (algebraMap A K a)).log
  obtain ⟨V, Θ, _, hΘ, hV⟩ := exists_bounded_frobenius_interpolation_space
    (k := ZMod p) (p := p) pole I hI I.injective
  let m := p * (round + 32 * Θ.toNat + 1) + 1
  have hp := (Fact.out : p.Prime).pos
  have hm : 0 < m := Nat.succ_pos _
  have hpm : ¬ p ∣ m := fun h => (Fact.out : p.Prime).not_dvd_one
    ((Nat.dvd_add_right (Nat.dvd_mul_right p _)).mp h)
  have hmb : round + 32 * Θ.toNat + 1 ≤ p * (round + 32 * Θ.toNat + 1) :=
    Nat.le_mul_of_pos_left _ hp
  have hmθ : 32 * Θ.toNat ≤ m := by dsimp only [m]; omega
  have hcast : (32 : ℤ) * (Θ.toNat : ℤ) ≤ (m : ℤ) := by exact_mod_cast hmθ
  have hΘm : 32 * Θ ≤ (m : ℤ) := by omega
  let σ := ∑ i, Module.finrank (ZMod p) (A ⧸ I i)
  obtain ⟨M, hprime, hne, hdegree, hloss, hsize, hgrowth⟩ :=
    exists_pristine_round_prime p round m (pole e).natAbs twists.card σ
  let n := M - m
  have hM : m+n = M := by dsimp [n]; omega
  rw [← hM] at hprime hne hdegree hloss hsize hgrowth
  let b := n - ((m+n+31)/32)
  obtain ⟨hbpos, hbn, _⟩ := ordinary_fibre_coefficient_window hm hsize
  obtain ⟨f, ⟨θ, hθ, _⟩, hf, hnz, hsep⟩ :=
    exists_ordinary_fibres_with_global_parameters p I hI hsu V hV e hm hsize twists hFrob hinv hgrowth
  let c (j : Fin b) : A := θ j
  let F := ordinaryCorrection p c
  have h0 : F.coeff 0 = 1 := by simp [F, ordinaryCorrection]
  have hdeg : F.natDegree ≤ b := lower_degree c
  have he0 : algebraMap A K e ≠ 0 := fun h => by simp [h] at hP
  have hside : OrdinaryInfinity.CoefficientSide v (algebraMap A K e) 0 (F.map (algebraMap A K)) m n := by
    apply OrdinaryInfinity.coefficientSide_of_pole_bounds v (m := m) (n := n) (by omega) he0
    simp only [map_zero, sub_zero, Polynomial.coeff_map]
    intro j hj
    have hjF : j ≤ b := ((le_natDegree_of_mem_supp j hj).trans natDegree_map_le).trans hdeg
    have hwidth : m+n ≤ 32 * (n-j) := by dsimp [b] at hjF; omega
    have hval : 32 * (v (algebraMap A K (F.coeff j))).log ≤ (m : ℤ) := by
      cases j with
      | zero => simp [h0]
      | succ j =>
        have hj' : j < b := by omega
        have hc : F.coeff (j+1) = c ⟨j,hj'⟩ ^ p := by simp only [F, lower_coeff, dite_eq_left hj']
        rw [hc]
        exact (Int.mul_le_mul_of_nonneg_left (hΘ (θ ⟨j,hj'⟩)) (by decide)).trans hΘm
    have hPone : (1 : ℚ) ≤ (v (algebraMap A K e)).log := by exact_mod_cast hP
    have hw : ((m+n : ℕ) : ℚ) ≤ 32 * ((n-j : ℕ) : ℚ) := by exact_mod_cast hwidth
    have hc : 32 * ((v (algebraMap A K (F.coeff j))).log : ℚ) ≤ m := by exact_mod_cast hval
    apply (le_div_iff₀ (by positivity : (0 : ℚ) < m+n)).mpr
    have h1 := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℚ) ≤ m+n)
    have h2 := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℚ) ≤ m)
    have h3 := mul_le_mul_of_nonneg_left hPone (by positivity : (0 : ℚ) ≤ (n-j : ℕ) * (m : ℚ))
    push_cast at h2
    linarith only [h1, h2, h3]
  refine ⟨⟨m, n, F, hm, by dsimp [m]; omega, hpm, hprime, hne, hdegree, hloss,
    hdeg.trans_lt hbn, h0, ?_, hside, ?_, ?_, ?_⟩⟩
  · rintro (_ | j)
    · exact ⟨1, h0.trans (one_pow p).symm⟩
    · rw [show F.coeff (j+1) = _ from lower_coeff c j]
      split
      next h => exact ⟨_, rfl⟩
      next => exact ⟨0, (zero_pow hp.ne').symm⟩
  · intro i
    exact hθ i ▸ (hf i).2.2
  · intro i φ hφ y hy
    exact hnz i φ hφ y (hθ i ▸ hy)
  · intro i j φ ψ hφ hψ hne y z hy hz
    exact hsep i j φ ψ hφ hψ hne y z (hθ i ▸ hy) (hθ j ▸ hz)

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule

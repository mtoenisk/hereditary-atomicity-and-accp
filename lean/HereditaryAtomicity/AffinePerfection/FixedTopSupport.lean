import HereditaryAtomicity.AffinePerfection.HeightSupport
import HereditaryAtomicity.AffinePerfection.FrobeniusOrder

/-!
# Finite affine divisor support in a perfection

All divisors of a fixed nonzero top have zero affine order outside a common
finite set of height-one primes of the ordinary model. Each divisor has one
Frobenius level for all its coordinates.
-/

noncomputable section
open scoped nonZeroDivisors

namespace HereditaryAtomicity.AffinePerfection

section AffineDivisors
variable {A Ω : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field Ω] [Algebra A Ω]
variable (p : ℕ) [Fact p.Prime] [CharP Ω p] (hinj : Function.Injective (algebraMap A Ω))

/-- The normalized rational order of a nonzero element of an affine perfection
at an ordinary height-one point. -/
def perfectedHeightOneOrd (q : HeightOnePoint A) :
    (Subalgebra.perfectClosure A Ω p)⁰ →* Multiplicative ℚ :=
  extendFrobeniusOrder p (Fact.out : p.Prime).ne_zero (ordinaryNonzeroToPerfection p hinj)
    (ordinaryNonzeroToPerfection_injective p hinj) (exists_ordinary_nonzero_power p hinj)
    ((Nat.castAddMonoidHom ℚ).toMultiplicative.comp (heightOneOrd q))

/-- A single ordinary Frobenius power computes all coordinates of each divisor.
In particular all denominators are powers of p. -/
theorem exists_ordinary_heightOne_coordinates (x : (Subalgebra.perfectClosure A Ω p)⁰) :
    ∃ n : ℕ, ∃ a : A⁰, ordinaryNonzeroToPerfection p hinj a = x ^ p ^ n ∧
      ∀ q : HeightOnePoint A, (perfectedHeightOneOrd p hinj q x).toAdd =
        ((heightOneOrd q a).toAdd : ℚ) / (p : ℚ) ^ n := by
  obtain ⟨n, a, h⟩ := exists_ordinary_nonzero_power p hinj x
  exact ⟨n, a, h, fun q => extendFrobeniusOrder_apply _ _ _ _ _ _ h⟩

/-- The affine support of every factor of a fixed nonzero element of a
Noetherian affine perfection is contained in a single finite set of
height-one points. Divisibility is in the actual perfected ring. -/
theorem exists_finite_heightOne_support_of_dvd (z : (Subalgebra.perfectClosure A Ω p)⁰) :
    ∃ J : Set (HeightOnePoint A), J.Finite ∧ ∀ b : (Subalgebra.perfectClosure A Ω p)⁰,
      (b.val ∣ z.val) → ∀ q ∉ J, (perfectedHeightOneOrd p hinj q b).toAdd = 0 := by
  let w := fun q : HeightOnePoint A =>
    (Nat.castAddMonoidHom ℚ).toMultiplicative.comp (heightOneOrd q)
  have hf (a : A⁰) : {q | (w q a).toAdd ≠ 0}.Finite := by
    refine (finite_support_heightOneOrd a).subset ?_
    intro q hq h
    apply hq
    change ((heightOneOrd q a).toAdd : ℚ) = 0
    rw [h]
    rfl
  obtain ⟨J, hJ, h⟩ := exists_finite_order_support_of_dvd p (Fact.out : p.Prime).ne_zero
    _ (ordinaryNonzeroToPerfection_injective p hinj) (exists_ordinary_nonzero_power p hinj)
    w hf ∅ Set.finite_empty (fun q _ a => Nat.cast_nonneg (α := ℚ) (heightOneOrd q a).toAdd) z
  exact ⟨J, hJ, fun b hb => h b (nonZeroDivisors_dvd_iff_dvd_coe.mpr hb)⟩

end AffineDivisors
end HereditaryAtomicity.AffinePerfection

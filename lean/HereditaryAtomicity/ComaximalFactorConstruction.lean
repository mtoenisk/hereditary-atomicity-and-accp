import HereditaryAtomicity.DVRBase.ClopenComponents

/-! Integral complements from a generator modulo the square of an invertible ideal. -/
noncomputable section
namespace HereditaryAtomicity
open scoped nonZeroDivisors
variable {R : Type*} [CommRing R] [IsDomain R]

/-- An invertible integral ideal generated modulo its square by a is the
actual comaximal factor of (a). The complementary ideal is constructed as
(a) times the fractional inverse of I and proved integral. -/
theorem isComaximalFactor_of_isUnit_of_eq_span_sup_mul
    (I : Ideal R) (hI : IsUnit (I : FractionalIdeal R⁰ (FractionRing R)))
    (a : R) (hgen : I = Ideal.span {a} ⊔ I * I) : DVRBase.IsComaximalFactor a I := by
  let F := FractionalIdeal R⁰ (FractionRing R)
  let V : F := ↑hI.unit⁻¹
  let A : F := (Ideal.span {a} : Ideal R)
  have hIV : (I : F) * V = 1 := hI.mul_val_inv
  have hVI : V * (I : F) = 1 := hI.val_inv_mul
  have hA : A ≤ (I : F) := by
    apply (FractionalIdeal.coeIdeal_le_coeIdeal (FractionRing R)).mpr
    rw [hgen]
    exact le_sup_left
  have hint : A * V ≤ (1 : F) := by
    simpa only [hIV] using mul_le_mul_left hA V
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hint
  have hprod : (I : F) * (J : F) = A := by
    rw [hJ]
    calc
      (I : F) * (A * V) = A * ((I : F) * V) := by ac_rfl
      _ = A := by rw [hIV, mul_one]
  have hgenF : (I : F) = A + (I : F) * (I : F) := by
    simpa only [FractionalIdeal.coeIdeal_sup, FractionalIdeal.coeIdeal_mul] using
      congrArg (fun J : Ideal R => (J : F)) hgen
  have hcopF : (I : F) + (J : F) = 1 := by
    have he := congrArg (fun Q : F => V * Q) hgenF
    rw [hVI, mul_add, ← mul_assoc, hVI, one_mul] at he
    have hvA : V * A = (J : F) := by rw [hJ, mul_comm]
    rw [hvA] at he
    simpa only [add_comm] using he.symm
  refine ⟨J, ?_, ?_⟩
  · apply FractionalIdeal.coeIdeal_injective (K := FractionRing R)
    simpa only [FractionalIdeal.coeIdeal_mul] using hprod
  · apply FractionalIdeal.coeIdeal_injective (K := FractionRing R)
    simpa only [FractionalIdeal.coeIdeal_sup, FractionalIdeal.coeIdeal_top] using hcopF

/-- A generator modulo I² cannot be zero for a proper invertible ideal. -/
theorem ne_zero_of_isUnit_of_eq_span_sup_mul
    (I : Ideal R) (hI : IsUnit (I : FractionalIdeal R⁰ (FractionRing R)))
    (a : R) (hgen : I = Ideal.span {a} ⊔ I * I) (hproper : I ≠ ⊤) : a ≠ 0 := by
  intro ha
  have hgenF : (I : FractionalIdeal R⁰ (FractionRing R)) = (I : FractionalIdeal R⁰ (FractionRing R)) * I := by
    simpa only [ha, Ideal.span_singleton_zero, bot_sup_eq, FractionalIdeal.coeIdeal_mul]
      using congrArg (fun J : Ideal R => (J : FractionalIdeal R⁰ (FractionRing R))) hgen
  have he := congrArg (fun J : FractionalIdeal R⁰ (FractionRing R) => ↑hI.unit⁻¹ * J) hgenF
  rw [hI.val_inv_mul, ← mul_assoc, hI.val_inv_mul, one_mul] at he
  apply hproper
  apply FractionalIdeal.coeIdeal_injective (K := FractionRing R)
  simpa only [FractionalIdeal.coeIdeal_top] using he.symm

/-- The final ideal-algebra step in CF: the specified lift a is nonzero and
has an actual integral comaximal complementary factor. -/
theorem exists_comaximal_complement_of_generator
    (I : Ideal R) (hI : IsUnit (I : FractionalIdeal R⁰ (FractionRing R)))
    (a : R) (hgen : I = Ideal.span {a} ⊔ I * I) (hproper : I ≠ ⊤) :
    a ≠ 0 ∧ ∃ J : Ideal R, I * J = Ideal.span {a} ∧ I ⊔ J = ⊤ :=
  ⟨ne_zero_of_isUnit_of_eq_span_sup_mul I hI a hgen hproper,
    isComaximalFactor_of_isUnit_of_eq_span_sup_mul I hI a hgen⟩

end HereditaryAtomicity

import HereditaryAtomicity.FractionFieldImage

/-!
# Maximal supports under the actual fraction-field embedding

These adapters retain the original elements and their exact maximal supports
when an arbitrary domain is replaced by its literal image in its fraction field.
-/

namespace HereditaryAtomicity

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The actual maximal-ideal correspondence of a ring equivalence. -/
def maximalSpectrumEquivOfRingEquiv (e : R ≃+* S) :
    MaximalSpectrum R ≃ MaximalSpectrum S where
  toFun M := ⟨M.asIdeal.comap e.symm.toRingHom, Ideal.comap_isMaximal_of_equiv e.symm⟩
  invFun M := ⟨M.asIdeal.comap e.toRingHom, Ideal.comap_isMaximal_of_equiv e⟩
  left_inv M := by
    apply MaximalSpectrum.ext
    ext x
    change e.symm (e x) ∈ M.asIdeal ↔ x ∈ M.asIdeal
    rw [e.symm_apply_apply]
  right_inv M := by
    apply MaximalSpectrum.ext
    ext x
    change e (e.symm x) ∈ M.asIdeal ↔ x ∈ M.asIdeal
    rw [e.apply_symm_apply]

@[simp] theorem mem_maximalSpectrumEquivOfRingEquiv
    (e : R ≃+* S) (M : MaximalSpectrum R) (a : R) :
    e a ∈ (maximalSpectrumEquivOfRingEquiv e M).asIdeal ↔ a ∈ M.asIdeal := by
  change e.symm (e a) ∈ M.asIdeal ↔ a ∈ M.asIdeal
  rw [e.symm_apply_apply]

/-- A common support transports as the exact image set, not merely an inclusion. -/
theorem common_support_of_ringEquiv (e : R ≃+* S) (U : Set (MaximalSpectrum R))
    (t : ℕ → R) (hsupport : ∀ n M, t n ∈ M.asIdeal ↔ M ∈ U) :
    ∀ n Q, e (t n) ∈ Q.asIdeal ↔ Q ∈ maximalSpectrumEquivOfRingEquiv e '' U := by
  intro n Q
  constructor
  · intro hQ
    refine ⟨(maximalSpectrumEquivOfRingEquiv e).symm Q, ?_,
      (maximalSpectrumEquivOfRingEquiv e).apply_symm_apply Q⟩
    exact (hsupport n _).mp hQ
  · rintro ⟨M, hM, rfl⟩
    exact (mem_maximalSpectrumEquivOfRingEquiv e M (t n)).mpr ((hsupport n M).mpr hM)

/-- The maximal support of the transported element is exactly the transported
maximal support of the original element. -/
theorem maximal_support_ringEquiv (e : R ≃+* S) (a : R) :
    {Q : MaximalSpectrum S | e a ∈ Q.asIdeal} =
      maximalSpectrumEquivOfRingEquiv e '' {M : MaximalSpectrum R | a ∈ M.asIdeal} := by
  ext Q
  exact common_support_of_ringEquiv e {M | a ∈ M.asIdeal} (fun _ => a)
    (fun _ _ => Iff.rfl) 0 Q

/-- Finite character transports along a ring equivalence, with intrinsic
maximal ideals on both sides. -/
theorem finite_maximal_support_of_ringEquiv (e : R ≃+* S)
    (hR : ∀ a : R, a ≠ 0 → Set.Finite {M : MaximalSpectrum R | a ∈ M.asIdeal}) :
    ∀ b : S, b ≠ 0 → Set.Finite {Q : MaximalSpectrum S | b ∈ Q.asIdeal} := by
  intro b hb
  obtain ⟨a, rfl⟩ := e.surjective b
  have ha : a ≠ 0 := fun h => hb (h ▸ map_zero e)
  rw [maximal_support_ringEquiv e a]
  exact (hR a ha).image (maximalSpectrumEquivOfRingEquiv e)

variable (A K : Type*) [CommRing A] [Field K]
  [Algebra A K] [IsFractionRing A K]

/-- Canonical maximal-support transport into the literal fraction-field image. -/
theorem common_support_fractionImage (U : Set (MaximalSpectrum A)) (t : ℕ → A)
    (hsupport : ∀ n M, t n ∈ M.asIdeal ↔ M ∈ U) :
    ∀ n Q, fractionImageEquiv A K (t n) ∈ Q.asIdeal ↔
      Q ∈ maximalSpectrumEquivOfRingEquiv (fractionImageEquiv A K) '' U :=
  common_support_of_ringEquiv (fractionImageEquiv A K) U t hsupport

/-- Finite character is retained by the actual embedding into the fraction field. -/
theorem finite_maximal_support_fractionImage
    (hA : ∀ a : A, a ≠ 0 → Set.Finite {M : MaximalSpectrum A | a ∈ M.asIdeal}) :
    ∀ b : (algebraMap A K).range, b ≠ 0 →
      Set.Finite {Q : MaximalSpectrum (algebraMap A K).range | b ∈ Q.asIdeal} :=
  finite_maximal_support_of_ringEquiv (fractionImageEquiv A K) hA

end HereditaryAtomicity

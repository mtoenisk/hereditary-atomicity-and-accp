import HereditaryAtomicity.DVRBase.IntersectionInitialSegment

/-!
# Source chains from nested supported powers

The local component generators used for the exponent bound and local chain extraction are divided inside
the fraction field. Their quotients return through every actual maximal
stalk, and their maximal supports are computed exactly.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped BigOperators NNReal

/-- Local associates of successive powers retain an actual quotient, associated
to the corresponding ratio power. This supplies the inner-neighborhood case. -/
theorem exists_quotient_associated_power
    {A : Type*} [CommRing A] {a b x y r : A} {h : ℕ}
    (ha : Associated a (x ^ h)) (hb : Associated b (y ^ h)) (hxy : x = y * r) :
    ∃ q : A, a = b * q ∧ Associated q (r ^ h) := by
  obtain ⟨u, hu⟩ := ha.symm
  obtain ⟨v, hv⟩ := hb.symm
  let q := r ^ h * ((u * v⁻¹ : Aˣ) : A)
  refine ⟨q, ?_, associated_mul_unit_left _ _ (u * v⁻¹).isUnit⟩
  rw [← hu, ← hv, hxy, mul_pow]
  dsimp [q]
  change y ^ h * r ^ h * (u : A) =
    y ^ h * (v : A) * (r ^ h * ((u : A) * (↑v⁻¹ : A)))
  calc
    y ^ h * r ^ h * (u : A) = y ^ h * r ^ h * (u : A) * ((v : A) * (↑v⁻¹ : A)) := by simp
    _ = _ := by ring

variable {K : Type*} [Field K]

/-- Quotient membership and exact unit behavior when the denominator is a
unit of an embedded subring. -/
theorem exists_quotient_of_unit_denominator (A : Subring K) (a b : A)
    (hb : IsUnit b) : ∃ q : A, a = b * q ∧ (IsUnit q ↔ IsUnit a) := by
  let q : A := a * (hb.unit⁻¹ : Aˣ)
  refine ⟨q, ?_, (associated_mul_unit_left a _ hb.unit⁻¹.isUnit).isUnit_iff⟩
  dsimp [q]
  calc
    a = a * ((hb.unit : A) * (↑hb.unit⁻¹ : A)) := by simp
    _ = b * (a * (↑hb.unit⁻¹ : A)) := by rw [hb.unit_spec]; ring

/-- Nested supported local powers produce an actual global chain with exact
ratio supports. The quotient is proved to belong to every maximal stalk.
The associate hypotheses are the direct output of component principalization. -/
theorem exists_source_chain_of_supported_local_powers
    (D : Subring K) [IsFractionRing D K] (h : ℕ) (hh : 0 < h)
    (U : ℕ → Set (MaximalSpectrum D)) (hU : ∀ n, U (n + 1) ⊆ U n)
    (c : ℕ → D) (hc0 : ∀ n, c n ≠ 0)
    (hcsupport : ∀ n (Q : MaximalSpectrum D), c n ∈ Q.asIdeal ↔ Q ∈ U n)
    (x r : ℕ → K) (hstep : ∀ n, x n = x (n + 1) * r n)
    (hcompare : ∀ n (Q : MaximalSpectrum D), Q ∈ U n →
      ∃ xQ : sourceMaximalStalk D Q, (xQ : K) = x n ∧
        Associated (sourceMaximalMap D Q (c n)) (xQ ^ h))
    (hratio : ∀ n (Q : MaximalSpectrum D), Q ∈ U (n + 1) →
      ∃ rQ : sourceMaximalStalk D Q, (rQ : K) = r n ∧ ¬ IsUnit rQ) :
    ∃ t : ℕ → D,
      (∀ n, (t n : K) = (c n : K) / (c (n + 1) : K)) ∧
      (∀ n, c n = c (n + 1) * t n) ∧
      (∀ n (Q : MaximalSpectrum D), t n ∈ Q.asIdeal ↔ Q ∈ U n) := by
  have hlocal (n : ℕ) (Q : MaximalSpectrum D) :
      ∃ q : sourceMaximalStalk D Q,
        sourceMaximalMap D Q (c n) = sourceMaximalMap D Q (c (n + 1)) * q ∧
        (¬ IsUnit q ↔ Q ∈ U n) := by
    by_cases hQ : Q ∈ U (n + 1)
    · obtain ⟨xQ, hxQ, hax⟩ := hcompare n Q (hU n hQ)
      obtain ⟨yQ, hyQ, hby⟩ := hcompare (n + 1) Q hQ
      obtain ⟨rQ, hrQ, hru⟩ := hratio n Q hQ
      have hxy : xQ = yQ * rQ := by
        apply Subtype.ext
        change (xQ : K) = (yQ : K) * (rQ : K)
        rw [hxQ, hyQ, hrQ, hstep]
      obtain ⟨q, heq, hqr⟩ := exists_quotient_associated_power hax hby hxy
      have hqu : ¬ IsUnit q := fun hu => hru ((isUnit_pow_iff hh.ne').mp (hqr.isUnit hu))
      exact ⟨q, heq, ⟨fun _ => hU n hQ, fun _ => hqu⟩⟩
    · have hbu : IsUnit (sourceMaximalMap D Q (c (n + 1))) :=
        (isUnit_sourceMaximalMap_iff D Q _).mpr (fun hc => hQ ((hcsupport _ Q).mp hc))
      obtain ⟨q, heq, hqu⟩ := exists_quotient_of_unit_denominator
        (sourceMaximalStalk D Q) (sourceMaximalMap D Q (c n)) _ hbu
      refine ⟨q, heq, ?_⟩
      rw [hqu, isUnit_sourceMaximalMap_iff, not_not, hcsupport]
  have hmem (n : ℕ) : (c n : K) / (c (n + 1) : K) ∈ D := by
    apply (mem_source_iff_mem_stalks D _).mpr
    intro Q
    obtain ⟨q, heq, _⟩ := hlocal n Q
    have heqK : (c n : K) = (c (n + 1) : K) * (q : K) := congrArg (sourceMaximalStalk D Q).subtype heq
    rw [heqK, mul_div_cancel_left₀ _ (Subtype.coe_ne_coe.mpr (hc0 _))]
    exact q.property
  let t : ℕ → D := fun n => ⟨(c n : K) / (c (n + 1) : K), hmem n⟩
  refine ⟨t, fun _ => rfl, ?_, ?_⟩
  · intro n
    apply Subtype.ext
    change (c n : K) = (c (n + 1) : K) * ((c n : K) / (c (n + 1) : K))
    exact (mul_div_cancel₀ (c n : K) (Subtype.coe_ne_coe.mpr (hc0 (n + 1)))).symm
  · intro n Q
    obtain ⟨q, heq, hqu⟩ := hlocal n Q
    have htq : sourceMaximalMap D Q (t n) = q := by
      apply Subtype.ext
      change (c n : K) / (c (n + 1) : K) = (q : K)
      have heqK := congrArg (sourceMaximalStalk D Q).subtype heq
      change (c n : K) = (c (n + 1) : K) * (q : K) at heqK
      rw [heqK, mul_div_cancel_left₀ _ (Subtype.coe_ne_coe.mpr (hc0 _))]
    have hu : ¬ IsUnit (sourceMaximalMap D Q (t n)) ↔ t n ∈ Q.asIdeal := by
      rw [isUnit_sourceMaximalMap_iff, not_not]
    exact hu.symm.trans (htq ▸ hqu)

end HereditaryAtomicity.DVRBase

import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Two finite-type affine models of a common function field have isomorphic principal opens. -/

noncomputable section
namespace HereditaryAtomicity.AffinePerfection

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

private def invertIn (C : Subalgebra k L) (x : L) : Subalgebra k L :=
  C ⊔ Algebra.adjoin k {x⁻¹}

private theorem inv_mem_invertIn (C : Subalgebra k L) (x : L) :
    x⁻¹ ∈ invertIn C x := (show Algebra.adjoin k {x⁻¹} ≤ invertIn C x from le_sup_right)
      (Algebra.subset_adjoin (Set.mem_singleton _))

private theorem invertIn_le {C D : Subalgebra k L} {x : L}
    (hC : C ≤ D) (hx : x⁻¹ ∈ D) : invertIn C x ≤ D :=
  sup_le hC (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx))

private def modelRange (k B L : Type*) [Field k] [CommRing B] [Field L]
    [Algebra k B] [Algebra B L] [Algebra k L] [IsScalarTower k B L] : Subalgebra k L :=
  (IsScalarTower.toAlgHom k B L).range

private def principalSubalgebra (k B L : Type*) [Field k] [CommRing B] [IsDomain B] [Field L]
    [Algebra k B] [Algebra B L] [Algebra k L] [IsScalarTower k B L] [IsFractionRing B L]
    (b : B) (hb : b ≠ 0) : Subalgebra k L :=
  (Localization.subalgebra.ofField L (Submonoid.powers b)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hb))).restrictScalars k

private theorem principalChart_eq_range (k B L : Type*) [Field k] [CommRing B] [IsDomain B] [Field L]
    [Algebra k B] [Algebra B L] [Algebra k L] [IsScalarTower k B L] [IsFractionRing B L]
    (b : B) (hb : b ≠ 0) :
    principalSubalgebra k B L b hb = invertIn (modelRange k B L) (algebraMap B L b) := by
  refine le_antisymm ?_ (invertIn_le ?_ ?_)
  · rintro x ⟨c, _, ⟨n, rfl⟩, rfl⟩
    rw [map_pow, ← inv_pow]
    exact mul_mem (le_sup_left (b := Algebra.adjoin k _) ⟨c, rfl⟩)
      (pow_mem (inv_mem_invertIn _ _) _)
  · rintro _ ⟨c, rfl⟩
    exact ⟨c, 1, one_mem _, by simp⟩
  · exact ⟨1, b, Submonoid.mem_powers _, by simp⟩

private theorem exists_principalChart_containing (B : Type*) [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra B L] [IsScalarTower k B L] [IsFractionRing B L]
    (D : Subalgebra k L) (hD : D.FG) :
    ∃ b : B, b ≠ 0 ∧ D ≤ invertIn (modelRange k B L) (algebraMap B L b) := by
  obtain ⟨s, hs⟩ := hD
  obtain ⟨b, hbs⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors B) s
  have hb : (b : B) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.prop
  refine ⟨b, hb, hs ▸ Algebra.adjoin_le ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := hbs x hx
  have hn' : algebraMap B L n = algebraMap B L b * x := by simpa only [Algebra.smul_def] using hn
  have hb' : algebraMap B L b ≠ 0 := by simp
  have how : algebraMap B L n * (algebraMap B L b)⁻¹ = x := by
    rw [hn', mul_right_comm, mul_inv_cancel₀ hb']
    exact one_mul _
  rw [← how]
  exact mul_mem (le_sup_left (b := Algebra.adjoin k _) ⟨n, rfl⟩) (inv_mem_invertIn _ _)

private theorem exists_principalChart_for_iterated_inversion (B : Type*) [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra B L] [IsScalarTower k B L] [IsFractionRing B L]
    (b : B) (hb : b ≠ 0) (y : L) (hy : y ≠ 0)
    (hmem : y ∈ invertIn (modelRange k B L) (algebraMap B L b)) :
    ∃ t : B, t ≠ 0 ∧ invertIn (modelRange k B L) (algebraMap B L t) =
      invertIn (invertIn (modelRange k B L) (algebraMap B L b)) y := by
  rw [← principalChart_eq_range k B L b hb] at hmem
  obtain ⟨n, _, ⟨m, rfl⟩, h⟩ := hmem
  rw [map_pow] at h
  have hn : n ≠ 0 := by intro hn; apply hy; simp [h, hn]
  let ρ := algebraMap B L
  let C := modelRange k B L
  have hρb : ρ b ≠ 0 := by simpa [ρ] using (IsFractionRing.injective B L).ne hb
  have hρn : ρ n ≠ 0 := by simpa [ρ] using (IsFractionRing.injective B L).ne hn
  change y = ρ n * (ρ b ^ m)⁻¹ at h
  refine ⟨b * n, mul_ne_zero hb hn, ?_⟩
  rw [map_mul]
  change invertIn C (ρ b * ρ n) = invertIn (invertIn C (ρ b)) y
  let D := invertIn C (ρ b * ρ n)
  let E := invertIn (invertIn C (ρ b)) y
  have hCD : C ≤ D := le_sup_left
  have hCE : C ≤ E := le_trans (show C ≤ invertIn C (ρ b) from le_sup_left) le_sup_left
  have hρ (v : B) : ρ v ∈ C := ⟨v, rfl⟩
  have hid := inv_mem_invertIn C (ρ b * ρ n)
  have hbD : (ρ b)⁻¹ ∈ D := by
    convert! D.mul_mem (hCD (hρ n)) hid using 1
    field_simp
  have hnD : (ρ n)⁻¹ ∈ D := by
    convert! D.mul_mem (hCD (hρ b)) hid using 1
    field_simp
  have hbi : (ρ b)⁻¹ ∈ E :=
    (show invertIn C (ρ b) ≤ E from le_sup_left) (inv_mem_invertIn C (ρ b))
  have hyi : y⁻¹ ∈ E := inv_mem_invertIn _ _
  apply le_antisymm
  · apply invertIn_le hCE
    convert! E.mul_mem (E.pow_mem hbi (m + 1)) hyi using 1
    rw [h]
    field_simp
    rw [one_div, inv_pow, pow_succ]
    field_simp
  · apply invertIn_le (invertIn_le hCD hbD)
    rw [h]
    convert! D.mul_mem (D.pow_mem (hCD (hρ b)) m) hnD using 1
    simp

private theorem modelRange_fg (k B L : Type*) [Field k] [CommRing B] [Field L]
    [Algebra k B] [Algebra B L] [Algebra k L] [IsScalarTower k B L] [Algebra.FiniteType k B] :
    (modelRange k B L).FG := by
  have h := Subalgebra.FG.map (IsScalarTower.toAlgHom k B L) (Algebra.FiniteType.out (R := k) (A := B))
  simpa only [Algebra.map_top, modelRange] using h

private def localizationEquivPrincipal (k B L : Type*) [Field k] [CommRing B] [IsDomain B] [Field L]
    [Algebra k B] [Algebra B L] [Algebra k L] [IsScalarTower k B L] [IsFractionRing B L]
    (b : B) (hb : b ≠ 0) : Localization.Away b ≃ₐ[k] principalSubalgebra k B L b hb :=
  (IsLocalization.algEquiv (Submonoid.powers b) (Localization.Away b)
    (Localization.subalgebra.ofField L (Submonoid.powers b)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hb)))).restrictScalars k

/-- Two affine integral models of the same function field have isomorphic nonempty
principal opens over the base. -/
theorem exists_common_principalOpen_of_common_fractionField
    (k B C L : Type*) [Field k] [CommRing B] [IsDomain B] [CommRing C] [IsDomain C] [Field L]
    [Algebra k B] [Algebra k C] [Algebra k L] [Algebra B L] [Algebra C L]
    [IsScalarTower k B L] [IsScalarTower k C L] [IsFractionRing B L] [IsFractionRing C L]
    [Algebra.FiniteType k B] [Algebra.FiniteType k C] :
    ∃ (b : B) (c : C), b ≠ 0 ∧ c ≠ 0 ∧ Nonempty (Localization.Away b ≃ₐ[k] Localization.Away c) := by
  let A₁ := modelRange k B L
  let A₂ := modelRange k C L
  obtain ⟨b, hb, h₂⟩ := exists_principalChart_containing B A₂ (modelRange_fg k C L)
  obtain ⟨c, hc, h₁⟩ := exists_principalChart_containing C A₁ (modelRange_fg k B L)
  let x := algebraMap B L b
  let y := algebraMap C L c
  have hx : x ≠ 0 := by simpa [x] using (IsFractionRing.injective B L).ne hb
  have hy : y ≠ 0 := by simpa [y] using (IsFractionRing.injective C L).ne hc
  obtain ⟨b', hb', hB⟩ := exists_principalChart_for_iterated_inversion (k := k) B b hb y hy (h₂ ⟨c, rfl⟩)
  obtain ⟨c', hc', hC⟩ := exists_principalChart_for_iterated_inversion (k := k) C c hc x hx (h₁ ⟨b, rfl⟩)
  have sub {D₁ D₂ : Subalgebra k L} {z w : L} (h : D₁ ≤ invertIn D₂ w) :
      invertIn (invertIn D₁ z) w ≤ invertIn (invertIn D₂ w) z :=
    invertIn_le (invertIn_le (h.trans le_sup_left) (inv_mem_invertIn _ _))
      ((show invertIn D₂ w ≤ invertIn (invertIn D₂ w) z from le_sup_left) (inv_mem_invertIn _ _))
  have heq : principalSubalgebra k B L b' hb' = principalSubalgebra k C L c' hc' := by
    rw [principalChart_eq_range, principalChart_eq_range, hB, hC]
    exact le_antisymm (sub h₁) (sub h₂)
  exact ⟨b', c', hb', hc', ⟨(localizationEquivPrincipal k B L b' hb').trans
    ((Subalgebra.equivOfEq _ _ heq).trans (localizationEquivPrincipal k C L c' hc').symm)⟩⟩

end HereditaryAtomicity.AffinePerfection

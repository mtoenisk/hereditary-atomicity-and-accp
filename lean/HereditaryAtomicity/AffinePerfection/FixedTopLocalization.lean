import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# One ordinary affine localization for the divisors of a perfected top

Adjoin the reciprocal of an ordinary Frobenius power of the top. Although
individual divisors need not occur at a common Frobenius level, each becomes
an ordinary unit in this single finite-type algebra after some Frobenius power.
-/

namespace HereditaryAtomicity.AffinePerfection

open Subalgebra

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ) [ExpChar Ω p]

private theorem exists_unit_pow_of_mem_of_inv_mem
    (B : Subalgebra k Ω) {x : Ω} (hx : x ≠ 0)
    (hxB : x ∈ perfectClosure B Ω p) (hiB : x⁻¹ ∈ perfectClosure B Ω p) :
    ∃ (n : ℕ) (u : Bˣ), ((u : B) : Ω) = x ^ p ^ n := by
  obtain ⟨n, y, hy⟩ := mem_perfectClosure_iff.mp hxB
  obtain ⟨m, z, hz⟩ := mem_perfectClosure_iff.mp hiB
  have hy' : (y : Ω) = x ^ p ^ n := hy
  have hz' : (z : Ω) = x⁻¹ ^ p ^ m := hz
  have hu : ((y ^ p ^ m : B) : Ω) = x ^ p ^ (n + m) := by
    change (y : Ω) ^ p ^ m = _
    rw [hy', pow_add, pow_mul]
  have hv : ((z ^ p ^ n : B) : Ω) = (x ^ p ^ (n + m))⁻¹ := by
    change (z : Ω) ^ p ^ n = _
    rw [hz', ← pow_mul, ← pow_add, add_comm m n, inv_pow]
  have huv : y ^ p ^ m * z ^ p ^ n = 1 := by
    apply Subtype.ext
    change ((y ^ p ^ m : B) : Ω) * ((z ^ p ^ n : B) : Ω) = 1
    rw [hu, hv, mul_inv_cancel₀ (pow_ne_zero _ hx)]
  exact ⟨n + m, Units.mkOfMulEqOne _ _ huv, hu⟩

/-- Every unit of an embedded perfection has an ordinary power which is already
a unit of the ordinary algebra. -/
theorem exists_ordinary_power_of_perfected_unit (B : Subalgebra k Ω) (u : (perfectClosure B Ω p)ˣ) :
    ∃ (m : ℕ) (v : Bˣ),
      Units.map (algebraMap B (perfectClosure B Ω p)).toMonoidHom v = u ^ p ^ m := by
  let U := Units.map (perfectClosure B Ω p).val.toMonoidHom u
  have hi : ((U : Ω)⁻¹) ∈ perfectClosure B Ω p := by
    rw [← Units.val_inv_eq_inv_val]
    exact ((↑(u⁻¹) : perfectClosure B Ω p)).property
  obtain ⟨m, v, hv⟩ := exists_unit_pow_of_mem_of_inv_mem p B U.ne_zero
    (u : perfectClosure B Ω p).property hi
  exact ⟨m, v, Units.ext (Subtype.ext hv)⟩

private theorem exists_inverse_model
    (A : Type*) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [Algebra A Ω] [IsScalarTower k A Ω]
    (a : perfectClosure A Ω p) :
    ∃ (e : ℕ) (f : A) (B : Subalgebra k Ω),
      algebraMap A Ω f = (a : Ω) ^ p ^ e ∧
      B = (IsScalarTower.toAlgHom k A Ω).range ⊔ Algebra.adjoin k {(algebraMap A Ω f)⁻¹} ∧
      B.FG ∧
      (perfectClosure A Ω p).toSubring ≤ (perfectClosure B Ω p).toSubring ∧
      (a : Ω)⁻¹ ∈ perfectClosure B Ω p := by
  obtain ⟨e, f, hf⟩ := mem_perfectClosure_iff.mp a.property
  let g := IsScalarTower.toAlgHom k A Ω
  let B := g.range ⊔ Algebra.adjoin k {(algebraMap A Ω f)⁻¹}
  have hA : g.range.FG := g.range.fg_iff_finiteType.mpr <|
    Algebra.FiniteType.of_surjective g.rangeRestrict g.rangeRestrict_surjective
  have hfg : (Algebra.adjoin k {(algebraMap A Ω f)⁻¹}).FG :=
    Subalgebra.fg_def.mpr ⟨_, Set.finite_singleton _, rfl⟩
  refine ⟨e, f, B, hf, rfl, hA.sup hfg, ?_, ?_⟩
  · intro x hx
    obtain ⟨m, y, hy⟩ := mem_perfectClosure_iff.mp hx
    exact ⟨m, ⟨algebraMap A Ω y, Algebra.mem_sup_left (g.mem_range_self y)⟩, hy⟩
  · refine ⟨e, ⟨(algebraMap A Ω f)⁻¹, Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_singleton _))⟩, ?_⟩
    change (algebraMap A Ω f)⁻¹ = (a : Ω)⁻¹ ^ p ^ e
    rw [hf, inv_pow]

/-- Inverting one ordinary power of the top produces a single affine algebra
whose units contain an ordinary Frobenius power of every divisor of the top.
The exponent for a divisor can depend on that divisor. -/
theorem exists_ordinary_unit_envelope
    (A : Type*) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [Algebra A Ω] [IsScalarTower k A Ω]
    (a : perfectClosure A Ω p) (ha : a ≠ 0) :
    ∃ (e : ℕ) (f : A) (B : Subalgebra k Ω),
      algebraMap A Ω f = (a : Ω) ^ p ^ e ∧
      B = (IsScalarTower.toAlgHom k A Ω).range ⊔ Algebra.adjoin k {(algebraMap A Ω f)⁻¹} ∧
      B.FG ∧ ∀ b : perfectClosure A Ω p, b ∣ a →
        ∃ (m : ℕ) (u : Bˣ), ((u : B) : Ω) = (b : Ω) ^ p ^ m := by
  obtain ⟨e, f, B, hf, hB, hfg, hAB, hai⟩ := exists_inverse_model (k := k) p A a
  refine ⟨e, f, B, hf, hB, hfg, ?_⟩
  have ha' : (a : Ω) ≠ 0 := fun h => ha (Subtype.ext h)
  intro b hb
  obtain ⟨c, hc⟩ := hb
  have hbc : (a : Ω) = (b : Ω) * (c : Ω) := congrArg Subtype.val hc
  have hb' : (b : Ω) ≠ 0 := left_ne_zero_of_mul (hbc ▸ ha')
  have hc' : (c : Ω) ≠ 0 := right_ne_zero_of_mul (hbc ▸ ha')
  apply exists_unit_pow_of_mem_of_inv_mem p B hb' (hAB b.property)
  have := (perfectClosure B Ω p).mul_mem (hAB c.property) hai
  simpa [hbc, mul_inv_rev, ← mul_assoc, hc'] using this

/-- The localization of any embedded source at a nonzero top embeds in the
perfection of one ordinary finite-type algebra. Its map agrees with the
original embedding on all elements of the source. -/
theorem exists_localization_embedding_in_perfection
    (A : Type*) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [Algebra A Ω] [IsScalarTower k A Ω]
    {D : Type*} [CommRing D] (j : D →+* perfectClosure A Ω p) (hj : Function.Injective j)
    (h : D) (hh : h ≠ 0) :
    ∃ B : Subalgebra k Ω, B.FG ∧
      ∃ φ : Localization.Away h →+* perfectClosure B Ω p, Function.Injective φ ∧
        ∀ d : D, ((φ (algebraMap D _ d) : perfectClosure B Ω p) : Ω) = (j d : Ω) := by
  obtain ⟨_, _, B, _, _, hfg, hAB, hi⟩ := exists_inverse_model (k := k) p A (j h)
  let i := (Subring.inclusion hAB).comp j
  have hinj : Function.Injective i := (Subring.inclusion_injective hAB).comp hj
  have hnonzero : ((j h : perfectClosure A Ω p) : Ω) ≠ 0 :=
    fun hz => hh ((Subtype.val_injective.comp hj) (by simpa using hz))
  have hunit : IsUnit (i h) := by
    apply IsUnit.of_mul_eq_one ⟨(j h : Ω)⁻¹, hi⟩
    exact Subtype.ext (mul_inv_cancel₀ hnonzero)
  let φ : Localization.Away h →+* perfectClosure B Ω p := IsLocalization.Away.lift h hunit
  refine ⟨B, hfg, φ, ?_, fun d => congrArg Subtype.val (IsLocalization.Away.lift_eq h hunit d)⟩
  apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers h) (Localization.Away h) φ
  intro d hd
  rw [show φ (algebraMap D _ d) = i d from IsLocalization.Away.lift_eq h hunit d] at hd
  exact (hinj (hd.trans i.map_zero.symm)) ▸ map_zero _

end HereditaryAtomicity.AffinePerfection

import HereditaryAtomicity.CharP.CofinalDerivation
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Order.Zorn

/-!
# Kähler differentials and Frobenius powers

Over a perfect field of constants, the logarithmic differential on field
units detects exactly their nonzero classes modulo Frobenius. A maximal
intermediate field missing a chosen nonpower gives a simple purely
inseparable extension and a derivation that takes the value one on it.
This proves the differential criterion used for affine slicing.
-/

noncomputable section

open HereditaryAtomicity.CharP
open scoped KaehlerDifferential IntermediateField

namespace HereditaryAtomicity.AffinePerfection

/-- Adjoining an element outside an intermediate field containing all pth powers
increases the degree by exactly p. -/
private theorem finrank_adjoin_of_powers_le (K : Type*) [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (E : IntermediateField (pthPowers K p) K)
    (x : K) (hx : x ∉ E) : Module.finrank E E⟮x⟯ = p := by
  have hp := (Fact.out : p.Prime)
  let a : E := ⟨x ^ p, E.algebraMap_mem ⟨x ^ p, pow_mem_pthPowers K p x⟩⟩
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C a) := by
    apply X_pow_sub_C_irreducible_of_prime hp
    intro b hb
    apply hx
    have h : (b : K) ^ p = x ^ p := congrArg Subtype.val hb
    exact (frobenius K p).injective h ▸ b.property
  have heval : Polynomial.aeval x (Polynomial.X ^ p - Polynomial.C a) = 0 := by
    simp only [Polynomial.aeval_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_self _
  have hi : IsIntegral E x :=
    ⟨_, Polynomial.monic_X_pow_sub_C _ hp.ne_zero, heval⟩
  rw [IntermediateField.adjoin.finrank hi]
  rw [← minpoly.eq_of_irreducible_of_monic hirr heval (Polynomial.monic_X_pow_sub_C _ hp.ne_zero)]
  simp

/-- Any element outside the pth powers is the final generator of a simple
degree-p extension over an intermediate field containing all pth powers. -/
theorem exists_pthPowerComplement (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (x : K) (hx : x ∉ pthPowers K p) :
    ∃ E : IntermediateField (pthPowers K p) K, x ∉ E ∧ IntermediateField.adjoin E {x} = ⊤ := by
  classical
  let F := pthPowers K p
  let avoid : Set (IntermediateField F K) := {E | x ∉ E}
  have hbot : (⊥ : IntermediateField F K) ∈ avoid := by
    change x ∉ (⊥ : IntermediateField F K)
    rintro ⟨a, rfl⟩
    exact hx a.property
  obtain ⟨E, _, hE⟩ := zorn_le_nonempty₀ avoid (fun C hC hc B hB => by
    have : Nonempty C := ⟨⟨B, hB⟩⟩
    refine ⟨⨆ c : C, (c : IntermediateField F K), ?_, fun z hz => le_iSup_of_le ⟨z, hz⟩ le_rfl⟩
    change x ∉ (↑(⨆ c : C, (c : IntermediateField F K)) : Set K)
    rw [IntermediateField.coe_iSup_of_directed (hc.directedOn.directed_val)]
    rintro h
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp h
    exact hC c.property hc) ⊥ hbot
  have hxe : x ∉ E := hE.prop
  refine ⟨E, hxe, top_unique fun y _ => ?_⟩
  by_cases hy : y ∈ E
  · exact E⟮x⟯.algebraMap_mem ⟨y, hy⟩
  have hxy : x ∈ E⟮y⟯ := by
    by_contra h
    have hs : E ≤ E⟮y⟯.restrictScalars F := fun a ha => E⟮y⟯.algebraMap_mem ⟨a, ha⟩
    have hback := hE.2 (show E⟮y⟯.restrictScalars F ∈ avoid from h) hs
    exact hy (hback (IntermediateField.mem_adjoin_simple_self E y))
  have hxle : E⟮x⟯ ≤ E⟮y⟯ := IntermediateField.adjoin_simple_le_iff.mpr hxy
  have hry := finrank_adjoin_of_powers_le K p E y hy
  have : FiniteDimensional E E⟮y⟯ := Module.finite_of_finrank_pos (hry ▸ (Fact.out : p.Prime).pos)
  have hEq : E⟮x⟯ = E⟮y⟯ := IntermediateField.eq_of_le_of_finrank_le hxle
    (le_of_eq (hry.trans (finrank_adjoin_of_powers_le K p E x hxe).symm))
  exact hEq ▸ IntermediateField.mem_adjoin_simple_self E y

/-- Logarithmic Kähler differentiation of units into the actual module of
differentials of the field extension. -/
def kaehlerUnitLog (k K : Type*) [Field k] [Field K] [Algebra k K] :
    Additive Kˣ →+ Ω[K⁄k] where
  toFun u := (↑u.toMul : K)⁻¹ • KaehlerDifferential.D k K (u.toMul : K)
  map_zero' := by change (1 : K)⁻¹ • KaehlerDifferential.D k K 1 = 0; simp
  map_add' u v := by
    change ((u.toMul : K) * (v.toMul : K))⁻¹ • KaehlerDifferential.D k K
      ((u.toMul : K) * (v.toMul : K)) = _
    rw [Derivation.leibniz, smul_add, smul_smul, smul_smul]
    simp [mul_comm, add_comm]

/-- A derivation detecting a non-Frobenius element from a one-generator
complement over the full field of p-th powers. -/
private theorem exists_derivation_apply_one_of_complement
    (k K : Type*) [Field k] [Field K] [Algebra k K] [PerfectField k]
    (p : ℕ) [Fact p.Prime] [CharP K p] (x : K)
    (E : IntermediateField (pthPowers K p) K) (hx : x ∉ E)
    (hE : IntermediateField.adjoin E ({x} : Set K) = ⊤) :
    ∃ δ : Derivation k K K, δ x = 1 := by
  have hx' : x ∉ Set.range (algebraMap E K) := by
    rintro ⟨y, rfl⟩
    exact hx y.2
  have hmin := minpoly_derivative_eq_zero_of_purelyInseparable p x hx'
  let δ := normalizedDerivation x (Algebra.IsAlgebraic.isAlgebraic (R := E) x) hE hmin
  let : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  have hconst (a : k) : δ (algebraMap k K a) = 0 := by
    obtain ⟨b, hb⟩ := (surjective_frobenius k p) a
    change b ^ p = a at hb
    rw [← hb, map_pow]
    exact derivation_pow_char δ p _
  exact ⟨derivationOverConstants δ hconst,
    normalizedDerivation_apply x (Algebra.IsAlgebraic.isAlgebraic (R := E) x) hE hmin⟩

/-- Over perfect constants, precisely the p-th powers have vanishing Kähler
differential, in any transcendence degree. -/
theorem kaehlerDifferential_eq_zero_iff_mem_pthPowers
    (k K : Type*) [Field k] [Field K] [Algebra k K] [PerfectField k]
    (p : ℕ) [Fact p.Prime] [CharP K p] (x : K) :
    KaehlerDifferential.D k K x = 0 ↔ x ∈ pthPowers K p := by
  constructor
  · intro hd
    by_contra hx
    obtain ⟨E, hxE, hE⟩ := exists_pthPowerComplement K p x hx
    obtain ⟨δ, hδ⟩ := exists_derivation_apply_one_of_complement k K p x E hxE hE
    exact one_ne_zero ((hδ.symm.trans (δ.liftKaehlerDifferential_comp_D x).symm).trans
      ((congrArg δ.liftKaehlerDifferential hd).trans (map_zero _)))
  · rintro ⟨y, rfl⟩
    change KaehlerDifferential.D k K (y ^ p) = 0
    rw [Derivation.leibniz_pow]
    simp [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero]

/-- Kernel test for the logarithmic differential, phrased directly in field
units for restriction to the groups of functions with fixed support. -/
theorem kaehlerUnitLog_eq_zero_iff_is_pthPower
    (k K : Type*) [Field k] [Field K] [Algebra k K] [PerfectField k]
    (p : ℕ) [Fact p.Prime] [CharP K p] (u : Kˣ) :
    kaehlerUnitLog k K (.ofMul u) = 0 ↔ ∃ v : Kˣ, v ^ p = u := by
  change (u : K)⁻¹ • KaehlerDifferential.D k K u = 0 ↔ _
  rw [smul_eq_zero_iff_right (inv_ne_zero u.ne_zero),
    kaehlerDifferential_eq_zero_iff_mem_pthPowers k K p]
  constructor
  · rintro ⟨v, hv⟩
    have hv0 : v ≠ 0 := fun h => u.ne_zero (by simpa [h, (Fact.out : p.Prime).ne_zero] using hv.symm)
    exact ⟨Units.mk0 v hv0, Units.ext hv⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, by change (v : K) ^ p = ↑(v ^ p); simp⟩

/-- In a p-saturated multiplicative subgroup, a class that is primitive
modulo p gives a nonzero logarithmic differential. -/
theorem kaehlerUnitLog_ne_zero_of_primitive
    (k K : Type*) [Field k] [Field K] [Algebra k K] [PerfectField k]
    (p : ℕ) [Fact p.Prime] [CharP K p] (G : Subgroup Kˣ)
    (hsat : ∀ v : Kˣ, v ^ p ∈ G → v ∈ G)
    (u : G) (hprim : ¬ ∃ v : G, v ^ p = u) :
    kaehlerUnitLog k K (.ofMul (u : Kˣ)) ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := (kaehlerUnitLog_eq_zero_iff_is_pthPower k K p u).mp h
  have hvG := hsat v (hv.symm ▸ u.property)
  exact hprim ⟨⟨v, hvG⟩, Subtype.ext hv⟩

end HereditaryAtomicity.AffinePerfection

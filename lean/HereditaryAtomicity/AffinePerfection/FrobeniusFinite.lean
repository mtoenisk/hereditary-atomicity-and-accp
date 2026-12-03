import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.Perfect
import HereditaryAtomicity.AffinePerfection.FilterLoss
import HereditaryAtomicity.CharP.FrobeniusBasis

/-!
# Bounds for coefficient projections at geometric divisors

The local ring is finite over its pth powers. This bounds every ordinary
Frobenius-linear coefficient map on the entire fraction field, uniformly
across a finite list of maps.
-/

noncomputable section
namespace HereditaryAtomicity.AffinePerfection

/-- An essentially finite type ring over perfect constants is module-finite
 over the subring of its pth powers. A localized denominator can be moved
 into that subring after multiplying the numerator by its (p−1)st power. -/
theorem finite_over_frobenius_range (k R : Type*) [Field k] [CommRing R] [Algebra k R]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p] [PerfectRing k p]
    [Algebra.EssFiniteType k R] : Module.Finite (frobenius R p).range R := by
  classical
  let P := (frobenius R p).range
  obtain ⟨s, hs⟩ := (Algebra.essFiniteType_iff k R).mp inferInstance
  let A := Algebra.adjoin P (s : Set R)
  have hsub {a : R} (ha : a ∈ Algebra.adjoin k (s : Set R)) : a ∈ A := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact Algebra.subset_adjoin ha
    | algebraMap a =>
      obtain ⟨b, hb⟩ := surjective_frobenius k p a
      exact A.algebraMap_mem ⟨algebraMap k R a, ⟨algebraMap k R b, by
        change (algebraMap k R b) ^ p = algebraMap k R a
        rw [← map_pow]; exact congrArg (algebraMap k R) hb⟩⟩
    | add x y _ _ hx hy => exact A.add_mem hx hy
    | mul x y _ _ hx hy => exact A.mul_mem hx hy
  have hft : Algebra.FiniteType P R := by
    refine ⟨s, top_unique (fun y _ => ?_)⟩
    obtain ⟨t, ht, ⟨u, rfl⟩, hy⟩ := hs y
    have hp := (Fact.out : p.Prime).pos
    have hu : (u : R) ^ (p-1) * (u : R) = (u : R)^p := by
      rw [← pow_succ]; congr 1; omega
    have hmul : (y * (u : R)) * (u : R)^(p-1) * (↑(u⁻¹) : R)^p = y := by
      rw [mul_assoc y, mul_comm (u : R), hu, mul_assoc, ← mul_pow]; simp
    rw [← hmul]
    exact A.mul_mem (A.mul_mem (hsub hy) (A.pow_mem (hsub ht) _))
      (A.algebraMap_mem ⟨_, ⟨(↑(u⁻¹) : R), rfl⟩⟩)
  apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
  refine ⟨⟨fun x => ?_⟩, hft⟩
  exact IsIntegral.of_pow (n := p) (Fact.out : p.Prime).pos (show IsIntegral P (x ^ p) from
    isIntegral_algebraMap (x := (⟨_, ⟨x, rfl⟩⟩ : P)))


section Projections

variable {F : Type*} [Field F] (V : ValuationSubring F) (p : ℕ) [Fact p.Prime] [CharP V p]

private theorem exists_frobeniusLinear_denominator
    (hfin : Module.Finite (frobenius V p).range V) (T : F →+ F)
    (hT : ∀ c x : F, T (c^p*x) = c^p * T x) :
    ∃ d : V, d ≠ 0 ∧ ∀ x : V, (d : F) * T (x : F) ∈ V := by
  classical
  let P := (frobenius V p).range
  obtain ⟨s, hs⟩ := hfin.fg_top
  let t : Finset F := s.image (fun x : V => T (x : F))
  let M := Submodule.span V (t : Set F)
  obtain ⟨d, hd, hc⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors V)
    (Submodule.fg_span t.finite_toSet : M.FG)
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun x => ?_⟩
  have hspan : x ∈ Submodule.span P (s : Set V) := hs.symm ▸ Submodule.mem_top
  have hTx : T (x : F) ∈ M := by
    induction hspan using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Finset.mem_image_of_mem _ hx : _ ∈ t)
    | zero => simp
    | add x y _ _ hx hy => simpa using M.add_mem hx hy
    | smul a x _ hx =>
      obtain ⟨c, hc⟩ := a.property
      change T (((a.val : V) : F) * (x : F)) ∈ M
      rw [← hc]
      change T ((c : F)^p * (x : F)) ∈ M
      rw [hT]
      exact M.smul_mem (c^p) hx
  obtain ⟨r, hr⟩ := hc _ hTx
  exact (show (r : F) = (d : F) * T (x : F) from hr) ▸ r.property

/-- An ordinary pth-power-linear additive operator is bounded at a DVR
 finite over Frobenius. Scaling by a uniformizer to a multiple of p brings
 every field element to one of the first p valuation strata. -/
theorem exists_frobeniusLinear_relative_denominator [IsDiscreteValuationRing V]
    (hfin : Module.Finite (frobenius V p).range V) (T : F →+ F)
    (hT : ∀ c x : F, T (c^p*x) = c^p*T x) :
    ∃ a : V, a ≠ 0 ∧ ∀ x : F, (a : F) * (T x / x) ∈ V := by
  obtain ⟨d, hd, h⟩ := exists_frobeniusLinear_denominator V p hfin T hT
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  refine ⟨d * π^p, mul_ne_zero hd (pow_ne_zero _ hπ.ne_zero), fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
  let z : F := π
  let y : F := (u : V)
  have hz : z ≠ 0 := fun e => hπ.ne_zero (Subtype.ext e)
  have hy : y ≠ 0 := fun e => u.ne_zero (Subtype.ext e)
  have hxy : x = y*z^n := by simpa only [Units.smul_def, Algebra.smul_def,
    ValuationSubring.algebraMap_apply, y, z] using hu
  have hpos : 0 < (p : ℤ) := Int.natCast_pos.mpr (Fact.out : p.Prime).pos
  let m := (n % p).toNat
  have hm : (m : ℤ) = n % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hmp : m ≤ p := by exact_mod_cast (hm.trans_le (Int.emod_lt_of_pos n hpos).le)
  let u' : V := u.val * π ^ m
  have hu' : (u' : F) = y*z^m := rfl
  have hdecomp : x = (z^(n/(p:ℤ)))^p * (u' : F) := by
    rw [hxy, hu', ← zpow_natCast (z^(n/(p:ℤ))) p, ← zpow_mul,
      ← zpow_natCast z m, mul_left_comm, ← zpow_add₀ hz, hm, mul_comm (n/(p:ℤ)) (p:ℤ), Int.mul_ediv_add_emod]
  have hinv : y⁻¹ ∈ V := by
    convert (u⁻¹.val).property using 1
    exact (map_units_inv V.subtype u).symm
  have hformula : ((d*π^p : V) : F) * (T x / x) =
      ((d : F) * T (u' : F)) * (y⁻¹ * z^(p-m)) := by
    rw [hdecomp, hT]
    have hscale : (z^(n/(p:ℤ)))^p ≠ 0 := pow_ne_zero _ (zpow_ne_zero _ hz)
    rw [mul_div_mul_left _ _ hscale]
    change ((d : F) * z^p) * (T (u' : F) / (u' : F)) = _
    rw [show z^p = z^(p-m)*z^m by rw [← pow_add, Nat.sub_add_cancel hmp]]
    generalize T (u' : F) = t
    rw [hu']
    field_simp
  rw [hformula]
  exact V.toSubring.mul_mem (h u') (V.toSubring.mul_mem hinv (V.toSubring.pow_mem π.property _))

end Projections


open HereditaryAtomicity.CharP

/-- The same scalar bounds every ordinary coefficient projection at a
geometric marked divisor. The maps land in the actual subfield of powers. -/
theorem exists_frobeniusCoefficient_budget {k Ω Γ : Type*} [Field k] [PerfectField k]
    [Field Ω] [LinearOrderedCommGroupWithZero Γ] (F : Subfield Ω) (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (v : Valuation Ω Γ) (V : ValuationSubring F)
    (hV : v.valuationSubring.comap F.subtype = V)
    [Algebra k V] [Algebra.EssFiniteType k V] [IsDiscreteValuationRing V]
    {ι : Type*} [Fintype ι] (T : ι → F →ₗ[pthPowers F p] pthPowers F p) :
    ∃ b : Ω, 1 ≤ v b ∧ ∀ (i : ι) (x : F), v (((T i x : pthPowers F p) : F) : Ω) ≤
      v b * v (x : Ω) := by
  classical
  let : CharP V p := V.subtype.charP Subtype.val_injective p
  let : CharP k p := (algebraMap k V).charP (algebraMap k V).injective p
  have hfin := finite_over_frobenius_range k V p
  let S (i : ι) : F →+ F := (pthPowers F p).subtype.toAddMonoidHom.comp (T i).toAddMonoidHom
  have hs (i : ι) (c x : F) : S i (c ^ p * x) = c ^ p * S i x := by
    let a : pthPowers F p := ⟨c^p, pow_mem_pthPowers F p c⟩
    exact congrArg Subtype.val ((T i).map_smul a x)
  choose a ha h using fun i => exists_frobeniusLinear_relative_denominator V p hfin (S i) (hs i)
  let d := ∏ i, a i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha i
  have hden (i : ι) (x : F) : (d : F) * (S i x / x) ∈ V := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    change ((∏ j, a j : V) : F) * (S i x / x) ∈ V
    rw [hc]
    change ((a i : F) * (c : F)) * (S i x / x) ∈ V
    rw [mul_comm (a i : F), mul_assoc]
    exact V.toSubring.mul_mem c.property (h i x)
  let b := (F.subtype (d : F))⁻¹
  have hvd : 0 < v (F.subtype (d : F)) := zero_lt_iff.mpr <|
    (map_ne_zero v).mpr ((map_ne_zero F.subtype).mpr (fun e => hd (Subtype.ext e)))
  refine ⟨b, ?_, fun i x => ?_⟩
  · rw [show v b = (v (F.subtype (d : F)))⁻¹ by simp [b], one_le_inv₀ hvd]
    change (d : F) ∈ v.valuationSubring.comap F.subtype
    rw [hV]
    exact d.property
  · simpa [b, S] using valuation_le_of_logDerivative_denominator F.subtype v V
      hV hd (map_zero (S i)) (hden i) x

end HereditaryAtomicity.AffinePerfection

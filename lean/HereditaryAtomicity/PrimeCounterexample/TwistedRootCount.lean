import HereditaryAtomicity.PrimeCounterexample.PrescribedCoefficients
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.Nat.ModEq

/-!
# Counting excluded roots in a finite field

A previous root excludes only its minimal polynomial. For coincidences between
geometric points over the same closed point, the obstruction is
`t^(p^a-1) = ζ` in the units of the splitting field. Counting power-map
fibres gives a square-root bound.
-/

namespace HereditaryAtomicity.PrimeCounterexample

/-- A nonempty fibre of the power map on the units has exactly the gcd of the power
and the order of the unit group as cardinality. -/
theorem card_unit_pow_fiber_of_mem {F : Type*} [Field F] [Fintype F]
    (d : ℕ) {ζ : Fˣ} (hζ : ∃ x : Fˣ, x ^ d = ζ) :
    Nat.card {x : Fˣ // x ^ d = ζ} = (Fintype.card F - 1).gcd d := by
  classical
  obtain ⟨u, rfl⟩ := hζ
  let f : Fˣ →* Fˣ := powMonoidHom d
  calc
    Nat.card {x : Fˣ // x ^ d = u ^ d} = Nat.card f.ker :=
      Nat.card_congr (f.fiberEquivKer u)
    _ = (Fintype.card F - 1).gcd d := by
      rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, Fintype.card_units]

/-- Over a field of order `p ^ E`, a nontrivial Frobenius equation on units has
at most `p ^ (E / 2) - 1` solutions, uniformly in the twist. -/
theorem card_twisted_unit_fiber_le_half {F : Type*} [Field F] [Fintype F]
    {p E a : ℕ} (hp : p.Prime) (hF : Fintype.card F = p ^ E)
    (ha : 0 < a) (haE : a < E) (ζ : Fˣ) :
    Nat.card {x : Fˣ // x ^ (p ^ a - 1) = ζ} ≤ p ^ (E / 2) - 1 := by
  by_cases hζ : ∃ x : Fˣ, x ^ (p ^ a - 1) = ζ
  · rw [card_unit_pow_fiber_of_mem _ hζ, hF, Nat.pow_sub_one_gcd_pow_sub_one]
    have hg : E.gcd a < E := (Nat.le_of_dvd ha (Nat.gcd_dvd_right E a)).trans_lt haE
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_left E a
    have hc₂ : 2 ≤ c := by
      by_contra! h
      interval_cases c
      · rw [Nat.mul_zero] at hc
        omega
      · rw [Nat.mul_one] at hc
        omega
    have hhalf : E.gcd a ≤ E / 2 := by
      have := Nat.mul_le_mul_left (E.gcd a) hc₂
      omega
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right hp.pos hhalf) _
  · have : IsEmpty {x : Fˣ // x ^ (p ^ a - 1) = ζ} :=
      ⟨fun x => hζ ⟨x, x.property⟩⟩
    simp


/-- Possible roots of a scaled Frobenius coincidence among the conjugates in
a splitting field of order `p^E`. Excluding every difference `a` in this
range also excludes those not divisible by the residue degree. -/
noncomputable def twistedRootUnits {F : Type*} [Field F] [Fintype F]
    (p E : ℕ) (twists : Finset Fˣ) : Finset Fˣ := by
  classical
  exact (Finset.Ico 1 E).biUnion fun a =>
    twists.biUnion fun ζ => Finset.univ.filter fun t : Fˣ => t ^ (p ^ a - 1) = ζ

theorem mem_twistedRootUnits {F : Type*} [Field F] [Fintype F]
    {p E : ℕ} {twists : Finset Fˣ} {t : Fˣ} :
    t ∈ twistedRootUnits p E twists ↔
      ∃ a : ℕ, 0 < a ∧ a < E ∧ t ^ (p ^ a - 1) ∈ twists := by
  classical
  simp [twistedRootUnits, and_assoc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

/-- All scaled Frobenius coincidences at one closed point exclude at most
`E * twists.card * p^(E/2)` possible roots in its splitting field. -/
theorem card_twistedRootUnits_le {F : Type*} [Field F] [Fintype F]
    {p E : ℕ} (hp : p.Prime) (hF : Fintype.card F = p ^ E) (twists : Finset Fˣ) :
    (twistedRootUnits p E twists).card ≤ E * twists.card * p ^ (E / 2) := by
  classical
  unfold twistedRootUnits
  calc
    _ ≤ (Finset.Ico 1 E).card * (twists.card * p ^ (E / 2)) := by
      apply Finset.card_biUnion_le_card_mul
      intro a ha
      apply Finset.card_biUnion_le_card_mul
      intro ζ _
      have h := card_twisted_unit_fiber_le_half hp hF
        (Finset.mem_Ico.mp ha).1 (Finset.mem_Ico.mp ha).2 ζ
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      exact h.trans (Nat.sub_le _ _)
    _ ≤ E * (twists.card * p ^ (E / 2)) := by
      gcongr
      simp
    _ = _ := by ac_rfl

/-- On a finite set of twists stable under Frobenius, every iterate of
Frobenius both preserves and reflects membership. -/
theorem frobenius_pow_mem_twists_iff {F : Type*} [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (twists : Finset Fˣ) (hstable : ∀ x ∈ twists, x ^ p ∈ twists)
    (x : Fˣ) (u : ℕ) : x ^ (p ^ u) ∈ twists ↔ x ∈ twists := by
  have hinj : Function.Injective (fun t : Fˣ => t ^ p) := by
    intro a b hab
    apply Units.ext
    exact frobenius_inj F p (by simpa only [frobenius_def, Units.val_pow_eq_pow_val] using congrArg Units.val hab)
  have hsurj := ((twists.finite_toSet.injOn_iff_bijOn_of_mapsTo hstable).mp hinj.injOn).surjOn
  have hone (z : Fˣ) : z ^ p ∈ twists ↔ z ∈ twists := by
    refine ⟨fun hz => ?_, hstable z⟩
    obtain ⟨w, hw, h⟩ := hsurj hz
    exact hinj h ▸ hw
  induction u with
  | zero => simp
  | succ u ih => rwa [pow_succ, pow_mul, hone]

private theorem ratio_of_frobenius_powers (p : ℕ) (hp : 0 < p) {G : Type*} [CommGroup G]
    (x : G) {u v : ℕ} (huv : u ≤ v) :
    x ^ (p ^ v) / x ^ (p ^ u) = (x ^ (p ^ (v - u) - 1)) ^ (p ^ u) := by
  have hpow : 1 ≤ p ^ (v - u) := Nat.one_le_pow _ _ hp
  rw [pow_sub x hpow, mul_pow, inv_pow, pow_one, ← pow_mul, ← pow_add, Nat.sub_add_cancel huv]
  exact div_eq_mul_inv _ _

/-- If the excluded powers avoid all positive shifts through the Frobenius
orbit that change the residue-field embedding, two conjugates in different
residue classes cannot differ by a twist. -/
theorem frobenius_ratio_notMem_twists {F : Type*} [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (twists : Finset Fˣ) (hstable : ∀ z ∈ twists, z ^ p ∈ twists)
    (hinv : ∀ z ∈ twists, z⁻¹ ∈ twists) (t : Fˣ) {d E u v : ℕ}
    (havoid : ∀ a, 0 < a → a < E → ¬ d ∣ a → t ^ (p ^ a - 1) ∉ twists)
    (hu : u < E) (hv : v < E) (hdiff : ¬ u ≡ v [MOD d]) :
    t ^ (p ^ v) / t ^ (p ^ u) ∉ twists := by
  have hforward {i j : ℕ} (hij : i < j) (hj : j < E) (hd : ¬ i ≡ j [MOD d]) :
      t ^ (p ^ j) / t ^ (p ^ i) ∉ twists := by
    rw [ratio_of_frobenius_powers p (Fact.out : p.Prime).pos t hij.le,
      frobenius_pow_mem_twists_iff p twists hstable]
    exact havoid (j - i) (Nat.sub_pos_of_lt hij) (lt_of_le_of_lt (Nat.sub_le j i) hj)
      (fun h => hd ((Nat.modEq_iff_dvd' hij.le).mpr h))
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact hforward huv hv hdiff
  · exact (hdiff (Nat.ModEq.refl _)).elim
  · intro hmem
    apply hforward hvu hu (fun h => hdiff h.symm)
    simpa only [inv_div] using hinv _ hmem

/-- The numerical comparison in the fixed-field fibre choice. The first cost
counts exclusions from earlier fibres; the second bounds all the power-map
fibres for conjugate embeddings of the current residue field. -/
theorem twist_exclusion_budget_lt_supply
    {p q d E N M m l h prior twists totalDegree : ℕ}
    (hp : 2 ≤ p) (hd : 0 < d) (hq : q = p ^ d) (hE : E = N * d)
    (hnear : M - m ≤ N) (hNM : N ≤ M) (hM : 32 * (m + 1) ≤ M)
    (hcoeff : 16 * (l + h) ≤ M)
    (hprior : prior ≤ twists * M * totalDegree) (hdegree : E ≤ M * totalDegree)
    (hgrowth : (4 : ℝ) * (M : ℝ) ^ 2 * twists * totalDegree <
      (2 : ℝ) ^ (13 * (M : ℝ) / 32)) :
    ((prior + E * twists * p ^ (E / 2) : ℕ) : ℝ) <
      (q : ℝ) ^ (N - l - h) / (2 * N) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (2 : ℝ) ≤ q := by
    exact_mod_cast (show 2 ≤ q from hq ▸ hp.trans (Nat.le_self_pow hd.ne' p))
  have hN : 0 < N := by omega
  have hpHalf : (p : ℝ) ^ (E / 2) ≤ (q : ℝ) ^ ((N : ℝ) / 2) := by
    have hfloor : (↑(E / 2) : ℝ) * 2 ≤ E := by exact_mod_cast Nat.div_mul_le_self E 2
    have hcast : (E : ℝ) = (N : ℝ) * d := by exact_mod_cast hE
    calc
      _ = (p : ℝ) ^ (↑(E / 2) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (p : ℝ) ^ ((d : ℝ) * ((N : ℝ) / 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      _ = _ := by rw [Real.rpow_natCast_mul (by positivity), hq, Nat.cast_pow]
  have hlinear : 13 * M + 16 * N ≤ 32 * (N - l - h) := by omega
  have he : 13 * (M : ℝ) / 32 + N / 2 ≤ (↑(N - l - h) : ℝ) := by
    have : 13 * (M : ℝ) + 16 * N ≤ 32 * (↑(N - l - h) : ℝ) := by exact_mod_cast hlinear
    linarith
  have hs : prior + E * twists * p ^ (E / 2) ≤
      2 * (M * totalDegree * twists) * p ^ (E / 2) := by
    have hpow := Nat.one_le_pow (E / 2) p (by omega : 0 < p)
    calc
      _ ≤ (twists * M * totalDegree) * p ^ (E / 2) +
          (M * totalDegree) * twists * p ^ (E / 2) := by
        apply Nat.add_le_add
        · exact hprior.trans (Nat.le_mul_of_pos_right _ hpow)
        · gcongr
      _ = _ := by ring
  have hscaled : (prior + E * twists * p ^ (E / 2)) * (2 * N) ≤
      4 * M ^ 2 * twists * totalDegree * p ^ (E / 2) := calc
    _ ≤ (2 * (M * totalDegree * twists) * p ^ (E / 2)) * (2 * M) := by gcongr
    _ = _ := by ring
  apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * N)).mpr
  calc
    _ ≤ (4 : ℝ) * (M : ℝ) ^ 2 * twists * totalDegree * (p : ℝ) ^ (E / 2) := by
      exact_mod_cast hscaled
    _ ≤ (4 : ℝ) * (M : ℝ) ^ 2 * twists * totalDegree * (q : ℝ) ^ ((N : ℝ) / 2) := by gcongr
    _ < (q : ℝ) ^ (13 * (M : ℝ) / 32) * (q : ℝ) ^ ((N : ℝ) / 2) := by
      apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos (by linarith) _)
      exact hgrowth.trans_le (Real.rpow_le_rpow (by norm_num) hq' (by positivity))
    _ ≤ _ := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < q), ← Real.rpow_natCast q (N - l - h)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) he

open Polynomial

/-- Given Hsu's lower estimate, select an irreducible in the coefficient class
avoiding every earlier forbidden root and every scaled Frobenius coincidence.

The field `Ω` may contain roots from previously selected polynomials over
other residue fields. In the field `F` of order `p^E` one only needs to pass
twists belonging to that field. A unit outside it cannot be the ratio of
two of its nonzero roots. -/
theorem exists_irreducible_avoiding_twisted_roots
    {k F Ω : Type*} [Field k] [Fintype k] [Field F] [Fintype F] [Algebra k F]
    [Field Ω] [Algebra k Ω] (hsu : HsuCoefficientEstimate k)
    {p E N l h : ℕ} (hp : p.Prime) (hF : Fintype.card F = p ^ E)
    (hN : 20 ≤ N) (hh : 0 < h) (hwindow : 4 * (l + h) ≤ N)
    (top : Fin l → k) (bottom : Fin h → k) (hunit : bottom ⟨0, hh⟩ ≠ 0)
    (prior : Finset Ω) (twists : Finset Fˣ)
    (hbudget : ((prior.card + E * twists.card * p ^ (E / 2) : ℕ) : ℝ) <
      (Fintype.card k : ℝ) ^ (N - l - h) / (2 * N)) :
    ∃ f : k[X], f ∈ prescribedIrreducibles N top bottom ∧
      (∀ u ∈ prior, aeval u f ≠ 0) ∧
      ∀ t : Fˣ, aeval (t : F) f = 0 →
        ∀ a : ℕ, 0 < a → a < E → t ^ (p ^ a - 1) ∉ twists := by
  classical
  let oldPolys := prior.image (minpoly k)
  let selfPolys := (twistedRootUnits p E twists).image (fun t : Fˣ => minpoly k (t : F))
  have hself : selfPolys.card ≤ E * twists.card * p ^ (E / 2) :=
    Finset.card_image_le.trans (card_twistedRootUnits_le hp hF twists)
  have hcard : (oldPolys ∪ selfPolys).card ≤ prior.card + E * twists.card * p ^ (E / 2) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le hself)
  have hle : ((oldPolys ∪ selfPolys).card : ℝ) ≤ _ := Nat.cast_le.mpr hcard
  obtain ⟨f, hmonic, hdegree, hirr, hcoeff, hfree⟩ :=
    exists_prescribedIrreducible_outside hsu hN hh hwindow top bottom hunit
      (oldPolys ∪ selfPolys) (hle.trans_lt hbudget)
  refine ⟨f, mem_prescribedIrreducibles.mpr ⟨hmonic, hdegree, hirr, hcoeff⟩, ?_, ?_⟩
  · intro u hu hroot
    apply hfree
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨u, hu, (minpoly.eq_of_irreducible_of_monic hirr hroot hmonic).symm⟩
  · intro t hroot a ha haE htwist
    apply hfree
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨t, mem_twistedRootUnits.mpr ⟨a, ha, haE, htwist⟩,
      (minpoly.eq_of_irreducible_of_monic hirr hroot hmonic).symm⟩

end HereditaryAtomicity.PrimeCounterexample

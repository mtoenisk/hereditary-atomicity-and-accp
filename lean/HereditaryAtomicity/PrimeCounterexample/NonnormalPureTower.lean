import HereditaryAtomicity.CharP.FrobeniusBasis
import HereditaryAtomicity.CharTwoCounterexample.StageUnion
import HereditaryAtomicity.PrimeCounterexample.StrictChainPair
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-! # Pure root steps and the fraction field of a nonnormal tower -/

namespace HereditaryAtomicity.PrimeCounterexample

open HereditaryAtomicity.CharP
open scoped IntermediateField

section PureStep

variable {F L : Type*} [Field F] [Field L] {p : ℕ} [ExpChar F p] [ExpChar L p]

/-- One root of a Frobenius coordinate supplies roots of the same order for every
old field element, even when the target also contains separable extensions. -/
theorem roots_of_frobenius_coordinate (φ : F →+* L) {w : F}
    (hgen : IntermediateField.adjoin (pthPowers F p) {w} = ⊤)
    (d : ℕ) {u : L} (hu : u ^ (p ^ d) = φ w) (x : F) :
    ∃ v : L, v ^ (p ^ d) = φ x := by
  induction d generalizing u x with
  | zero => exact ⟨φ x, by simp⟩
  | succ d ih =>
    let T := (iterateFrobenius L p (d + 1)).fieldRange.comap φ
    have hw : (u ^ p) ^ (p ^ d) = φ w := by simpa [← pow_mul, pow_succ'] using hu
    have hbase : Set.range (algebraMap (pthPowers F p) F) ⊆ T := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨z, hz⟩ := (mem_pthPowers F p (a : F)).mp a.property
      obtain ⟨v, hv⟩ := ih hw z
      refine ⟨v, ?_⟩
      change v ^ (p ^ (d+1)) = φ (a : F)
      rw [pow_succ, pow_mul, hv, ← map_pow, hz]
    have hle := IntermediateField.adjoin_le_subfield (F := pthPowers F p) (S := {w}) hbase
      (Set.singleton_subset_iff.mpr (show w ∈ T from ⟨u, hu⟩))
    rw [hgen] at hle
    exact hle (show x ∈ (⊤ : IntermediateField (pthPowers F p) F) from Set.mem_univ _)

/-- In one variable the simple extension by a root of one primitive coordinate
is the entire relative root field inside the ambient field. -/
theorem curve_root_field_eq_adjoin (k : Type*) [Field k] [PerfectField k]
    [Algebra k F] [ExpChar k p] [Algebra.EssFiniteType k F]
    (hp : p.Prime) (hdim : Algebra.trdeg k F = 1) [Algebra F L]
    {w : F} (hw : w ∉ pthPowers F p) (d : ℕ) {u : L}
    (hu : u ^ (p ^ d) = algebraMap F L w) :
    F⟮u⟯.toSubfield = (algebraMap F L).fieldRange.comap (iterateFrobenius L p d) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨a, rfl⟩
      exact ⟨a ^ (p ^ d), map_pow _ _ _⟩
    · exact Set.singleton_subset_iff.mpr ⟨w, hu.symm⟩
  · rintro x ⟨a, ha⟩
    let u' : F⟮u⟯ := IntermediateField.AdjoinSimple.gen F u
    have hpow : u' ^ (p ^ d) = algebraMap F F⟮u⟯ w := Subtype.ext hu
    have hgen := (finiteFunctionField_frobeniusBasis k hp hdim hw).1
    obtain ⟨v, hv⟩ := roots_of_frobenius_coordinate (algebraMap F F⟮u⟯) hgen d hpow a
    have heq : (v : L) = x := (iterateFrobenius L p d).injective
      ((congrArg (fun z : F⟮u⟯ => (z : L)) hv).trans ha)
    exact heq ▸ v.property

end PureStep

/-- The root of a non-pth-power has the full degree at every Frobenius depth,
including characteristic two. -/
theorem finrank_adjoin_coordinate_root {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p : ℕ} [ExpChar F p] (hp : p.Prime) {w : F} (hw : w ∉ pthPowers F p)
    (d : ℕ) {u : L} (hu : u ^ (p ^ d) = algebraMap F L w) :
    Module.finrank F F⟮u⟯ = p ^ d := by
  let G := F⟮u⟯
  let g : G := IntermediateField.AdjoinSimple.gen F u
  have hpow : g ^ (p ^ d) = algebraMap F G w := Subtype.ext hu
  let : IsPurelyInseparable F G :=
    (IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem F L p).mpr
      ⟨d, w, hu.symm⟩
  let e := IsPurelyInseparable.elemExponent F g
  have hle : e ≤ d := IsPurelyInseparable.elemExponent_le_of_pow_mem' p ⟨w, hpow.symm⟩
  have hed : e = d := by
    apply Nat.le_antisymm hle
    by_contra! hlt
    obtain ⟨a, ha⟩ := IsPurelyInseparable.elemExponent_def' F p g
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show e + 1 ≤ d from hlt)
    apply hw
    refine ⟨a ^ (p ^ n), (algebraMap F G).injective ?_⟩
    calc
      algebraMap F G ((a ^ (p ^ n)) ^ p) = ((g ^ (p ^ e)) ^ (p ^ n)) ^ p := by
        rw [map_pow, map_pow, ha]
      _ = g ^ (p ^ (e + (n+1))) := by rw [pow_add, pow_succ, pow_mul, pow_mul]
      _ = g ^ (p ^ d) := by rw [show e + (n+1) = d by omega]
      _ = algebraMap F G w := hpow
  have hint : IsIntegral F u := IsIntegral.of_pow (pow_pos hp.pos d)
    (hu ▸ isIntegral_algebraMap)
  rw [IntermediateField.adjoin.finrank hint, ← IntermediateField.minpoly_gen F u,
    IsPurelyInseparable.minpoly_natDegree_eq' F p g]
  exact congrArg (p ^ ·) hed

/-- The fraction field of the actual order obtained by adjoining the weighted root
`b * u` contains the unweighted root and is exactly the simple extension. -/
theorem fractionField_weighted_adjoin {Ω : Type*} [Field Ω] (A : Subring Ω)
    (F : Subfield Ω) (hF : Subfield.closure (A : Set Ω) = F)
    (b : A) (hb : (b : Ω) ≠ 0) (u : Ω) :
    Subfield.closure (Algebra.adjoin A {(b : Ω) * u} : Set Ω) = F⟮u⟯.toSubfield := by
  let B := Algebra.adjoin A {(b : Ω) * u}
  let T := Subfield.closure (B : Set Ω)
  have hFT : F ≤ T := by
    rw [← hF]
    apply Subfield.closure_le.mpr
    exact fun x hx => Subfield.subset_closure (B.algebraMap_mem (⟨x, hx⟩ : A))
  have hAF (a : A) : (a : Ω) ∈ F := hF ▸ Subfield.subset_closure a.property
  have hbase (a : A) : (a : Ω) ∈ F⟮u⟯ := F⟮u⟯.algebraMap_mem (⟨a, hAF a⟩ : F)
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact mul_mem (hbase b) (IntermediateField.mem_adjoin_simple_self F u)
    | algebraMap a => exact hbase a
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | mul _ _ _ _ hx hy => exact mul_mem hx hy
  · apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨a, rfl⟩
      exact hFT a.property
    · apply Set.singleton_subset_iff.mpr
      have hbu : (b : Ω) * u ∈ T := Subfield.subset_closure
        (Algebra.subset_adjoin (Set.mem_singleton ((b : Ω) * u)))
      simpa [hb] using T.div_mem hbu (hFT (hAF b))

/-- Construction of the weighted pure step in a common perfect ambient field.
Its field has degree `p ^ d` and contains exactly the `p ^ d`-roots of the
preceding field. -/
theorem exists_weighted_curve_root_step {Ω : Type*} [Field Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing Ω p]
    (A : Subring Ω) (F : Subfield Ω) (hF : Subfield.closure (A : Set Ω) = F)
    (k : Type*) [Field k] [PerfectField k] [ExpChar k p] [Algebra k F]
    [Algebra.EssFiniteType k F] (hdim : Algebra.trdeg k F = 1)
    (b : A) (hb : (b : Ω) ≠ 0) (w : F) (hw : w ∉ pthPowers F p) (d : ℕ) :
    ∃ u : Ω, u ^ (p ^ d) = (w : Ω) ∧ Module.finrank F F⟮u⟯ = p ^ d ∧
      Subfield.closure (Algebra.adjoin A {(b : Ω) * u} : Set Ω) =
        F.comap (iterateFrobenius Ω p d) := by
  obtain ⟨u, hu⟩ := (iterateFrobeniusEquiv Ω p d).surjective (w : Ω)
  refine ⟨u, hu, finrank_adjoin_coordinate_root Fact.out hw d hu, ?_⟩
  rw [fractionField_weighted_adjoin A F hF b hb u,
    curve_root_field_eq_adjoin k Fact.out hdim hw d hu]
  congr 1
  ext x
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

section Tower

open CharTwoCounterexample

variable {p : ℕ} [Fact p.Prime]

/-- A union of abstract stages has perfect fraction field if every old ring
element acquires a root in the fraction field of a compatible stage. The
transition and the stage may depend on the element. -/
theorem perfectRing_fraction_of_stage_maps {D K : Type*} [CommRing D] [IsDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K] [CharP K p]
    {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
    (f : ∀ i, A i →+* D) (hinj : ∀ i, Function.Injective (f i))
    (hcover : ∀ x : D, ∃ i a, f i a = x)
    (hroot : ∀ i (a : A i), ∃ j, ∃ g : A i →+* A j, (f j).comp g = f i ∧
      ∃ v : FractionRing (A j), v ^ p = algebraMap (A j) _ (g a)) : PerfectRing K p := by
  by_contra himp
  obtain ⟨t, ht⟩ := exists_primitive_of_imperfect (D := D) himp
  obtain ⟨i, a, rfl⟩ := hcover t
  obtain ⟨j, g, hcomp, v, hv⟩ := hroot i a
  let ψ := (algebraMap D K).comp (f j)
  have hψ : Function.Injective ψ := (IsFractionRing.injective D K).comp (hinj j)
  let σ : FractionRing (A j) →+* K := IsFractionRing.lift hψ
  apply ht (σ v)
  rw [← map_pow, hv]
  exact (IsFractionRing.lift_algebraMap hψ (g a)).trans
    (congrArg (algebraMap D K) (RingHom.congr_fun hcomp a))

/-- A fraction field is perfect precisely when all numerator elements have roots
in its image inside any faithful field realization. -/
theorem perfectRing_fraction_iff_roots_in_closure {D K Ω : Type*} [CommRing D] [IsDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K] [CharP K p] [Field Ω]
    (φ : D →+* Ω) (hφ : Function.Injective φ) :
    PerfectRing K p ↔ ∀ x : D, ∃ y ∈ Subfield.closure (φ.range : Set Ω), y ^ p = φ x := by
  let σ : K →+* Ω := IsFractionRing.lift hφ
  have hr : σ.fieldRange = Subfield.closure (φ.range : Set Ω) := IsFractionRing.lift_fieldRange hφ
  have hσ (x : D) : σ (algebraMap D K x) = φ x := IsFractionRing.lift_algebraMap hφ x
  constructor
  · intro h x
    obtain ⟨v, hv⟩ := surjective_frobenius K p (algebraMap D K x)
    exact ⟨σ v, hr ▸ (show σ v ∈ σ.fieldRange from ⟨v, rfl⟩),
      (map_pow σ v p).symm.trans ((congrArg σ hv).trans (hσ x))⟩
  · intro h
    by_contra hi
    obtain ⟨x, hx⟩ := exists_primitive_of_imperfect (D := D) hi
    obtain ⟨y, hy, heq⟩ := h x
    obtain ⟨v, rfl⟩ := hr.symm ▸ hy
    exact hx v (σ.injective ((map_pow σ v p).trans (heq.trans (hσ x).symm)))

local instance fractionCharP (D : Type*) [CommRing D] [IsDomain D] [CharP D p] :
    CharP (FractionRing D) p := IsFractionRing.charP_of_isFractionRing D p

variable {R Ω : Type*} [CommRing R] [Field Ω] [CharP Ω p] [Algebra R Ω]

local instance stageCharP (A : ℕ →o Subalgebra R Ω) : CharP (StageUnion.ring A) p :=
  (StageUnion.ring A).val.toRingHom.charP Subtype.val_injective p

/-- An increasing union can have roots only in the later fraction fields.
Numerators and denominators may acquire their roots at different stages. -/
theorem perfectRing_fraction_of_stage_roots (A : ℕ →o Subalgebra R Ω)
    (hroot : ∀ i (x : A i), ∃ j, ∃ y ∈ Subfield.closure (A j : Set Ω), y ^ p = x) :
    PerfectRing (FractionRing (StageUnion.ring A)) p := by
  let D := StageUnion.ring A
  let φ : D →+* Ω := D.val.toRingHom
  apply (perfectRing_fraction_iff_roots_in_closure φ Subtype.val_injective).mpr
  intro x
  obtain ⟨i, hi⟩ := (StageUnion.mem_ring A).mp x.property
  obtain ⟨j, y, hy, heq⟩ := hroot i ⟨x, hi⟩
  refine ⟨y, Subfield.closure_mono ?_ hy, heq⟩
  exact fun z hz => ⟨⟨z, (StageUnion.mem_ring A).mpr ⟨j, hz⟩⟩, rfl⟩

/-- Equivalently, roots of every iterated Frobenius order appear in fraction
fields at or beyond the stage containing the numerator. -/
theorem perfectRing_fraction_iff_cofinal_stage_roots (A : ℕ →o Subalgebra R Ω) :
    PerfectRing (FractionRing (StageUnion.ring A)) p ↔
      ∀ r i (x : A i), ∃ j ≥ i, ∃ y ∈ Subfield.closure (A j : Set Ω),
        y ^ (p ^ r) = x := by
  constructor
  · intro h r i x
    classical
    let D := StageUnion.ring A
    let φ : D →+* Ω := D.val.toRingHom
    let σ : FractionRing D →+* Ω := IsFractionRing.lift (g := φ) Subtype.val_injective
    have hσ (a : D) : σ (algebraMap D _ a) = (a : Ω) :=
      IsFractionRing.lift_algebraMap (g := φ) Subtype.val_injective a
    let x' : D := ⟨x, (StageUnion.mem_ring A).mpr ⟨i, x.property⟩⟩
    obtain ⟨v, hv⟩ := (iterateFrobeniusEquiv (FractionRing D) p r).surjective
      (algebraMap D _ x')
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective D v
    obtain ⟨n, hn⟩ := StageUnion.exists_stage A {a, b}
    let j := max i n
    have hmem (z : D) (hz : z ∈ ({a, b} : Finset D)) :
        (z : Ω) ∈ Subfield.closure (A j : Set Ω) :=
      Subfield.subset_closure (A.monotone (Nat.le_max_right i n) (hn z hz))
    refine ⟨j, Nat.le_max_left .., (a : Ω) / b, div_mem (hmem a (by simp)) (hmem b (by simp)), ?_⟩
    calc
      ((a : Ω) / b) ^ (p ^ r) = σ ((algebraMap D _ a / algebraMap D _ b) ^ (p ^ r)) := by
        rw [map_pow, map_div₀, hσ, hσ]
      _ = x := by rw [hab]; exact (congrArg σ hv).trans (hσ x')
  · intro h
    apply perfectRing_fraction_of_stage_roots A
    intro i x
    obtain ⟨j, _, y, hy, heq⟩ := h 1 i x
    exact ⟨j, y, hy, by simpa using heq⟩

/-- For an atomic nonfield the same cofinal root condition forces nonnormality. -/
theorem not_isIntegrallyClosed_of_atomic_stage_roots (A : ℕ →o Subalgebra R Ω)
    (hroot : ∀ i (x : A i), ∃ j, ∃ y ∈ Subfield.closure (A j : Set Ω), y ^ p = x)
    (hatom : Factorization.IsAtomicDomain (StageUnion.ring A))
    (hnf : ¬ IsField (StageUnion.ring A)) : ¬ IsIntegrallyClosed (StageUnion.ring A) := by
  intro hnormal
  let := perfectRing_fraction_of_stage_roots A hroot
  exact hnf (isField_of_atomic_perfect_fraction (K := FractionRing (StageUnion.ring A))
    (p := p) hatom)

end Tower

end HereditaryAtomicity.PrimeCounterexample

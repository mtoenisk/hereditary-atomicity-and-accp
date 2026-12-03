import HereditaryAtomicity.AffinePerfection.HeightSupport
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Signed orders and leading residues on a transverse slice

A nonzero rational function at a prime Cartier divisor is uniquely a signed
power of its local equation times a unit. The residue of this unit is
multiplicative. The specialization formulas use the punctured common chart,
so the specialization can have a nonzero kernel on the original chart.
-/

namespace HereditaryAtomicity.AffinePerfection

open IsLocalRing
open scoped nonZeroDivisors
noncomputable section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

private def uniformizerUnit {t : R} (ht : Irreducible t) : Kˣ :=
  Units.mk0 (algebraMap R K t) (by simpa using ht.ne_zero)

/-- The ordinary signed order on nonzero rational functions of a DVR. -/
def dvrFractionOrder (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] : Kˣ →* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.toMonoidHom.comp (Units.map (Ring.ordFrac R).toMonoidHom)

private theorem dvrFractionOrder_uniformizer {t : R} (ht : Irreducible t) :
    dvrFractionOrder R K (uniformizerUnit ht) = Multiplicative.ofAdd 1 := by
  apply WithZero.coe_inj.mp
  rw [dvrFractionOrder, MonoidHom.comp_apply]
  simp only [MulEquiv.coe_toMonoidHom]
  rw [WithZero.coe_unitsWithZeroEquiv_eq_units_val]
  change Ring.ordFrac R (algebraMap R K t) = _
  rw [Ring.ordFrac_eq_ord R ht.ne_zero]
  exact Ring.ordMonoidWithZeroHom_eq_coe R (mem_nonZeroDivisors_of_ne_zero ht.ne_zero)
    (Ring.ord_of_irreducible ht : Ring.ord R t = (1 : ℕ))

private theorem dvrFractionOrder_unit (u : Rˣ) :
    dvrFractionOrder R K (Units.map (algebraMap R K).toMonoidHom u) = 1 := by
  apply WithZero.coe_inj.mp
  rw [dvrFractionOrder, MonoidHom.comp_apply]
  simp only [MulEquiv.coe_toMonoidHom]
  rw [WithZero.coe_unitsWithZeroEquiv_eq_units_val]
  exact Ring.ordFrac_of_isUnit u.isUnit

private def uniformizerLaurent {t : R} (ht : Irreducible t) :
    (Multiplicative ℤ × Rˣ) →* Kˣ where
  toFun p := uniformizerUnit ht ^ p.1.toAdd * Units.map (algebraMap R K).toMonoidHom p.2
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, mul_mul_mul_comm]

private theorem order_uniformizerLaurent {t : R} (ht : Irreducible t) (p : Multiplicative ℤ × Rˣ) :
    dvrFractionOrder R K (uniformizerLaurent ht p) = p.1 := by
  change dvrFractionOrder R K (uniformizerUnit (K := K) ht ^ p.1.toAdd *
    Units.map (algebraMap R K).toMonoidHom p.2) = p.1
  rw [map_mul, map_zpow, dvrFractionOrder_uniformizer, dvrFractionOrder_unit, mul_one]
  apply Multiplicative.toAdd.injective
  simp

/-- Laurent powers of the uniformizer and regular units give every nonzero
rational function, uniquely and multiplicatively. -/
def uniformizerDecomposition {t : R} (ht : Irreducible t) :
    (Multiplicative ℤ × Rˣ) ≃* Kˣ := by
  refine MulEquiv.ofBijective (uniformizerLaurent ht) ⟨?_, ?_⟩
  · rintro ⟨m, u⟩ ⟨n, v⟩ h
    have hmn := (order_uniformizerLaurent (K := K) ht _).symm.trans
      ((congrArg (dvrFractionOrder R K) h).trans (order_uniformizerLaurent ht _))
    change m = n at hmn
    subst n
    change (uniformizerUnit (K := K) ht ^ m.toAdd) * Units.map (algebraMap R K).toMonoidHom u =
      (uniformizerUnit (K := K) ht ^ m.toAdd) * Units.map (algebraMap R K).toMonoidHom v at h
    have huv := mul_left_cancel h
    exact Prod.ext rfl (Units.ext ((IsFractionRing.injective R K) (congrArg Units.val huv)))
  · intro f
    obtain ⟨m, u, h⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible ht f.ne_zero
    refine ⟨⟨Multiplicative.ofAdd m, u⟩, Units.ext ?_⟩
    simpa [uniformizerLaurent, uniformizerUnit, Units.smul_def, Algebra.smul_def, mul_comm]
      using h.symm

/-- The leading residue with respect to a chosen local parameter. -/
def dvrLeadingResidue {t : R} (ht : Irreducible t) : Kˣ →* (ResidueField R)ˣ :=
  (Units.map (residue R).toMonoidHom).comp ((MonoidHom.snd _ _).comp
    (uniformizerDecomposition (K := K) ht).symm.toMonoidHom)

theorem dvrFractionOrder_laurent {t : R} (ht : Irreducible t) (m : ℤ) (u : Rˣ) :
    dvrFractionOrder R K (uniformizerDecomposition ht (Multiplicative.ofAdd m, u)) =
      Multiplicative.ofAdd m := by
  exact order_uniformizerLaurent ht _

theorem dvrLeadingResidue_laurent {t : R} (ht : Irreducible t) (m : ℤ) (u : Rˣ) :
    dvrLeadingResidue ht (uniformizerDecomposition (K := K) ht (Multiplicative.ofAdd m, u)) =
      Units.map (residue R).toMonoidHom u := by
  simp [dvrLeadingResidue]

variable {C : Type*} [CommRing C]

/-- The local equation is a unit on the punctured chart. -/
def puncturedParameter (t : C) : (Localization.Away t)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).unit

/-- All units on the complement of a prime principal divisor are a signed
power of the defining equation times a unit on the original chart. -/
theorem exists_punctured_unit_laurent [IsDomain C] {t : C} (ht : Prime t)
    (f : (Localization.Away t)ˣ) :
    ∃ (m : ℤ) (u : Cˣ), f = puncturedParameter t ^ m *
      Units.map (algebraMap C (Localization.Away t)).toMonoidHom u := by
  let g := algebraMap C (Localization.Away t)
  let T := puncturedParameter t
  have hT : (T : Localization.Away t) = g t := IsUnit.unit_spec _
  obtain ⟨k, a, h⟩ := IsLocalization.Away.surj t (f : Localization.Away t)
  have ha : IsUnit (g a) := h ▸ f.isUnit.mul ((IsLocalization.Away.algebraMap_isUnit t).pow k)
  obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff t).mp ha
  obtain ⟨l, _, hl⟩ := (dvd_prime_pow ht n).mp hn
  obtain ⟨u, hu⟩ := hl.symm
  have heq : f * T ^ k = T ^ l * Units.map g.toMonoidHom u := by
    apply Units.ext
    change (f : Localization.Away t) * (T : Localization.Away t) ^ k =
      (T : Localization.Away t) ^ l * g u
    rw [hT, h, ← map_pow, ← map_mul, hu]
  refine ⟨(l : ℤ) - k, u, ?_⟩
  change f = T ^ ((l : ℤ) - k) * _
  rw [zpow_sub, zpow_natCast, zpow_natCast]
  calc
    f = (f * T ^ k) / T ^ k := by simp
    _ = _ := by rw [heq, div_eq_mul_inv]; exact mul_right_comm _ _ _

/-- Restriction to a transverse divisor in the slice's own function field. -/
def specializePuncturedChart (φ : C →+* R) (t : C) (ht : Irreducible (φ t)) :
    Localization.Away t →+* K :=
  IsLocalization.Away.lift (g := (algebraMap R K).comp φ) t
    (isUnit_iff_ne_zero.mpr (by simpa using ht.ne_zero))

/-- Restriction of regular functions on the boundary to the residue field at
the generic point of the sliced divisor. -/
def specializeBoundaryResidue (φ : C →+* R) (t : C) (ht : Irreducible (φ t)) :
    C ⧸ Ideal.span {t} →+* ResidueField R :=
  Ideal.Quotient.lift _ ((residue R).comp φ) <| by
    change Ideal.span {t} ≤ RingHom.ker ((residue R).comp φ)
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change residue R (φ t) = 0
    exact (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr ht.not_isUnit)

/-- Signed orders and leading residues specialize through the punctured
chart and the boundary chart, respectively, for positive and negative orders. -/
theorem specialize_punctured_order_residue (φ : C →+* R) (t : C) (ht : Irreducible (φ t))
    (m : ℤ) (u : Cˣ) :
    let f := puncturedParameter t ^ m *
      Units.map (algebraMap C (Localization.Away t)).toMonoidHom u
    let v := Units.map (specializePuncturedChart (K := K) φ t ht).toMonoidHom f
    dvrFractionOrder R K v = Multiplicative.ofAdd m ∧
      dvrLeadingResidue ht v = Units.map (specializeBoundaryResidue φ t ht).toMonoidHom
        (Units.map (Ideal.Quotient.mk (Ideal.span {t})).toMonoidHom u) := by
  dsimp only
  let H := specializePuncturedChart (K := K) φ t ht
  have hT : Units.map H.toMonoidHom (puncturedParameter t) = uniformizerUnit ht := by
    apply Units.ext
    change H (puncturedParameter t : Localization.Away t) = algebraMap R K (φ t)
    simp [H, specializePuncturedChart, puncturedParameter]
  have hu : Units.map H.toMonoidHom (Units.map (algebraMap C (Localization.Away t)).toMonoidHom u) =
      Units.map (algebraMap R K).toMonoidHom (Units.map φ.toMonoidHom u) := by
    apply Units.ext
    exact IsLocalization.Away.lift_eq t _ _
  have h : Units.map H.toMonoidHom (puncturedParameter t ^ m *
      Units.map (algebraMap C (Localization.Away t)).toMonoidHom u) =
      uniformizerDecomposition ht (Multiplicative.ofAdd m, Units.map φ.toMonoidHom u) := by
    rw [map_mul, map_zpow, hT, hu]
    rfl
  rw [show specializePuncturedChart (K := K) φ t ht = H from rfl, h]
  exact ⟨dvrFractionOrder_laurent ht _ _, dvrLeadingResidue_laurent ht _ _⟩

/-- A single signed order and a single boundary-chart unit work in all slices
where the prime parameter remains a uniformizer. -/
theorem exists_common_order_leading_residue [IsDomain C] {t : C} (ht : Prime t)
    (f : (Localization.Away t)ˣ) :
    ∃ (m : ℤ) (b : (C ⧸ Ideal.span {t})ˣ),
      ∀ {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F]
        [Algebra R F] [IsFractionRing R F] (φ : C →+* R) (hφ : Irreducible (φ t)),
        let v := Units.map (specializePuncturedChart (K := F) φ t hφ).toMonoidHom f
        dvrFractionOrder R F v = Multiplicative.ofAdd m ∧
          dvrLeadingResidue hφ v = Units.map (specializeBoundaryResidue φ t hφ).toMonoidHom b := by
  obtain ⟨m, u, rfl⟩ := exists_punctured_unit_laurent ht f
  refine ⟨m, Units.map (Ideal.Quotient.mk (Ideal.span {t})).toMonoidHom u, ?_⟩
  intro R F _ _ _ _ _ _ φ hφ
  exact specialize_punctured_order_residue φ t hφ m u

/-- A nonzero prime Cartier equation on an integral affine slice yields a
height-one point, and its image in the local ring is a uniformizer. -/
theorem dvr_at_prime_cartier_equation {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B]
    (q : Ideal B) [q.IsPrime] {s : B} (hs : s ≠ 0) (hq : q = Ideal.span {s}) :
    IsDiscreteValuationRing (Localization.AtPrime q) ∧
      Irreducible (algebraMap B (Localization.AtPrime q) s) ∧ q.height = 1 := by
  let L := Localization.AtPrime q
  have hs' : algebraMap B L s ≠ 0 := by
    simpa using (IsLocalization.injective L q.primeCompl_le_nonZeroDivisors).ne hs
  have hm : maximalIdeal L = Ideal.span {algebraMap B L s} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q L]
    exact (congrArg (Ideal.map (algebraMap B L)) hq).trans (by rw [Ideal.map_span, Set.image_singleton])
  have hnf : ¬ IsField L := by
    rw [isField_iff_maximalIdeal_eq, hm, Ideal.span_singleton_eq_bot]
    exact hs'
  have hd : IsDiscreteValuationRing L := ((IsDiscreteValuationRing.TFAE L hnf).out 5 1).mp
    (show (maximalIdeal L).IsPrincipal from ⟨_, hm⟩)
  refine ⟨hd, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hm, ?_⟩
  apply WithBot.coe_inj.mp
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height q L, IsDiscreteValuationRing.ringKrullDim_eq_one]
  rfl

/-- On an ordinary height-one chart the DVR signed order is the project's
height-one fraction-field order. -/
theorem dvrFractionOrder_eq_heightOneFractionOrd {B : Type*} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] (q : HeightOnePoint B)
    [IsDiscreteValuationRing (Localization.AtPrime q.1.asIdeal)] :
    dvrFractionOrder (Localization.AtPrime q.1.asIdeal) (FractionRing B) =
      heightOneFractionOrd q := rfl

/-- On the sliced divisor, the boundary-residue map is restriction to its
coordinate ring followed by the canonical injection into its function field. -/
theorem specializeBoundaryResidue_eq_quotientMap {A : Type*} [CommRing A]
    (φ : C →+* A) (t : C) (q : Ideal A) [q.IsPrime]
    [IsDomain (Localization.AtPrime q)] [IsDiscreteValuationRing (Localization.AtPrime q)]
    (hφ : Irreducible (algebraMap A (Localization.AtPrime q) (φ t)))
    (hq : Ideal.span {t} ≤ q.comap φ) :
    specializeBoundaryResidue ((algebraMap A (Localization.AtPrime q)).comp φ) t hφ =
      (algebraMap (A ⧸ q) q.ResidueField).comp (Ideal.quotientMap q φ hq) := by
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext fun _ => rfl

/-- The same punctured-chart function has the same signed height-one order
on every actual integral slice on which the specialized equation generates a
nonzero prime ideal. Its normalized residue comes from one common boundary
unit, independently of the slice. -/
theorem exists_common_cartier_slice_orders [IsDomain C] {t : C} (ht : Prime t)
    (f : (Localization.Away t)ˣ) :
    ∃ (m : ℤ) (b : (C ⧸ Ideal.span {t})ˣ),
      ∀ {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] (φ : C →+* A)
        (q : Ideal A) [q.IsPrime] (hφ : φ t ≠ 0) (hq : q = Ideal.span {φ t}),
        let h := dvr_at_prime_cartier_equation q hφ hq
        letI := h.1
        let ψ := (algebraMap A (Localization.AtPrime q)).comp φ
        let v := Units.map (specializePuncturedChart (K := FractionRing A) ψ t h.2.1).toMonoidHom f
        heightOneFractionOrd ⟨⟨q, inferInstance⟩, h.2.2⟩ v = Multiplicative.ofAdd m ∧
          dvrLeadingResidue h.2.1 v = Units.map (specializeBoundaryResidue ψ t h.2.1).toMonoidHom b := by
  obtain ⟨m, b, hcommon⟩ := exists_common_order_leading_residue ht f
  refine ⟨m, b, ?_⟩
  intro A _ _ _ φ q _ hφ hq
  have h := dvr_at_prime_cartier_equation q hφ hq
  let : IsDiscreteValuationRing (Localization.AtPrime q) := h.1
  exact hcommon (F := FractionRing A) ((algebraMap A (Localization.AtPrime q)).comp φ) h.2.1

end
end HereditaryAtomicity.AffinePerfection

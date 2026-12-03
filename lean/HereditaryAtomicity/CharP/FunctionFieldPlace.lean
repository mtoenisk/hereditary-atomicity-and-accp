import HereditaryAtomicity.ThirdParty.RiemannRoch.PlaceEquiv
import HereditaryAtomicity.CharP.FunctionFieldCoordinate
import Mathlib.FieldTheory.Finite.Valuation

/-!
# Actual valuation subrings of a finite function field

Every nontrivial valuation subring containing the constants is a genuine
function-field place. Discreteness is proved here rather than assumed: such a
ring contains either the finite or the infinite Dedekind model, and its nonzero
centre identifies it with a height-one localization of that model.
-/

open scoped WithZero Polynomial RatFunc nonZeroDivisors IntermediateField
namespace HereditaryAtomicity.CharP.FunctionField

/-- A nontrivial valuation containing a domain with the same fraction field has nonzero centre. -/
theorem centerIdeal_ne_bot
    {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    [Algebra R L] [IsFractionRing R L]
    (V : ValuationSubring L) (hV : V ≠ ⊤)
    (hR : ∀ r : R, algebraMap R L r ∈ V) :
    _root_.FunctionField.Place.centerIdeal V hR ≠ ⊥ := by
  let : V.valuation.IsNontrivial := by
    by_contra h
    exact hV (V.eq_top_iff.mpr h)
  obtain ⟨z, hz0, hz⟩ := Valuation.IsNontrivial.exists_lt_one (v := V.valuation)
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective R z
  have hb0 : algebraMap R L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have ha0 : algebraMap R L a ≠ 0 := by
    intro ha
    apply hz0
    rw [← hab, ha, zero_div]
  have haeq : algebraMap R L a = z * algebraMap R L b := (div_eq_iff hb0).mp hab
  have hapos : V.valuation (algebraMap R L a) < 1 := by
    rw [haeq, map_mul]
    exact lt_of_le_of_lt (by
      simpa using mul_le_mul_of_nonneg_left ((V.valuation_le_one_iff _).mpr (hR b))
        (show 0 ≤ V.valuation z from zero_le)) hz
  intro hbot
  have hac : a ∈ _root_.FunctionField.Place.centerIdeal V hR := by
    change (⟨algebraMap R L a, hR a⟩ : V) ∈ IsLocalRing.maximalIdeal V
    exact (V.valuation_lt_one_iff _).mpr hapos
  rw [hbot] at hac
  exact ha0 (by rw [Ideal.mem_bot.mp hac, map_zero])

/-- A nontrivial valuation subring containing a Dedekind model of its fraction field
has a discrete rank-one value group. -/
theorem valuationSubring_discrete_of_dedekind_model
    {R L : Type*} [CommRing R] [IsDedekindDomain R] [Field L]
    [Algebra R L] [IsFractionRing R L]
    (V : ValuationSubring L) (hV : V ≠ ⊤)
    (hR : ∀ r : R, algebraMap R L r ∈ V) :
    Nonempty (MonoidWithZeroHom.ValueGroup₀ (.ofClass V.valuation) ≃*o ℤᵐ⁰) := by
  let w := _root_.FunctionField.Place.center V hR (centerIdeal_ne_bot V hV hR)
  let q := w.valuation L
  have hqV : q.valuationSubring = V := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    exact _root_.FunctionField.Place.valuationSubringAtPrime_center V hV hR _
  have h : q.IsEquiv V.valuation := by
    rw [Valuation.isEquiv_iff_valuationSubring, V.valuationSubring_valuation]
    exact hqV
  exact ⟨h.orderMonoidIso.symm.trans
    (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt q)⟩

/-- Construct an actual place from a nontrivial valuation subring of a finite
separable function field; no discreteness hypothesis is required. -/
noncomputable def placeOfValuationSubring
    (k L : Type*) [Field k] [Field L]
    [Algebra k L] [Algebra k[X] L] [Algebra k⟮X⟯ L]
    [IsScalarTower k k[X] L] [IsScalarTower k[X] k⟮X⟯ L]
    [FunctionField k L] [Algebra.IsSeparable k⟮X⟯ L]
    (V : ValuationSubring L) (hV : V ≠ ⊤)
    (hk : ∀ c : k, algebraMap k L c ∈ V) : _root_.FunctionField.Place k L := by
  classical
  refine ⟨V, hV, hk, ?_⟩
  let : IsScalarTower k k⟮X⟯ L := IsScalarTower.of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k k[X] L c).trans
      (IsScalarTower.algebraMap_apply k[X] k⟮X⟯ L (algebraMap k k[X] c))
  let q := V.valuation.comap (algebraMap k⟮X⟯ L)
  have hVtriv : V.valuation.IsTrivialOn k := Valuation.IsTrivialOn.of_le_one V.valuation
    (fun c => (V.valuation_le_one_iff _).mpr (hk c))
  let : q.IsTrivialOn k := ⟨fun c hc => by
    change V.valuation (algebraMap k⟮X⟯ L (algebraMap k k⟮X⟯ c)) = 1
    rw [← IsScalarTower.algebraMap_apply k k⟮X⟯ L]
    exact hVtriv.eq_one c hc⟩
  let : IsIntegrallyClosedIn V.toSubring L :=
    Subring.isIntegrallyClosedIn_iff.mpr fun {_x} hx =>
      LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring hx
  by_cases hX : q RatFunc.X ≤ 1
  · have hpoly : ∀ f : k[X], algebraMap k[X] L f ∈ V := by
      intro f
      rw [← V.valuation_le_one_iff, IsScalarTower.algebraMap_apply k[X] k⟮X⟯ L]
      exact Polynomial.valuation_le_one_of_valuation_X_le_one k hX f
    have hle : (_root_.FunctionField.ringOfIntegers k L).toSubring ≤ V.toSubring :=
      (Subring.integralClosure_le_iff).mpr hpoly
    exact valuationSubring_discrete_of_dedekind_model (R := _root_.FunctionField.ringOfIntegers k L) V hV (fun r => hle r.property)
  · have heq : q.IsEquiv (RatFunc.inftyValuation k) :=
      RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X (lt_of_not_ge hX)
    have hbase : ∀ a : _root_.FunctionField.Chart.inftyValuationSubring k,
        algebraMap (_root_.FunctionField.Chart.inftyValuationSubring k) L a ∈ V := by
      intro a
      rw [← V.valuation_le_one_iff,
        IsScalarTower.algebraMap_apply (_root_.FunctionField.Chart.inftyValuationSubring k) k⟮X⟯ L]
      exact heq.le_one_iff_le_one.mpr a.property
    have hle : (_root_.FunctionField.Chart.infiniteIntegers k L).toSubring ≤ V.toSubring :=
      (Subring.integralClosure_le_iff).mpr hbase
    exact valuationSubring_discrete_of_dedekind_model (R := _root_.FunctionField.Chart.infiniteIntegers k L) V hV (fun r => hle r.property)

@[simp] theorem placeOfValuationSubring_toValuationSubring
    (k L : Type*) [Field k] [Field L]
    [Algebra k L] [Algebra k[X] L] [Algebra k⟮X⟯ L]
    [IsScalarTower k k[X] L] [IsScalarTower k[X] k⟮X⟯ L]
    [FunctionField k L] [Algebra.IsSeparable k⟮X⟯ L]
    (V : ValuationSubring L) (hV : V ≠ ⊤)
    (hk : ∀ c : k, algebraMap k L c ∈ V) :
    (placeOfValuationSubring k L V hV hk).toValuationSubring = V := rfl
/-- The chart-independent constructor chooses an auxiliary separating coordinate
for a finitely generated field of transcendence degree one over perfect constants. -/
noncomputable def placeOfValuationSubringOfTrdegOne
    (k L : Type*) [Field k] [Field L] [Algebra k L]
    [PerfectField k] [Algebra.EssFiniteType k L] (htr : Algebra.trdeg k L = 1)
    (V : ValuationSubring L) (hV : V ≠ ⊤)
    (hk : ∀ c : k, algebraMap k L c ∈ V) : _root_.FunctionField.Place k L := by
  let hex := exists_separating_coordinate k L htr
  let t := Classical.choose hex
  have ht : Transcendental k t := (Classical.choose_spec hex).1
  let : FiniteDimensional k⟮t⟯ L := (Classical.choose_spec hex).2.1
  let : Algebra.IsSeparable k⟮t⟯ L := (Classical.choose_spec hex).2.2
  let := polynomialAlgebra (k := k) t
  let := rationalAlgebra t ht
  let := polynomialAlgebra_scalarTower (k := k) t
  let := rationalAlgebra_scalarTower t ht
  let := coordinate_scalarTower t ht
  let := rationalAlgebra_finite t ht
  let := rationalAlgebra_isSeparable t ht
  exact placeOfValuationSubring k L V hV hk

@[simp] theorem placeOfValuationSubringOfTrdegOne_toValuationSubring
    (k L : Type*) [Field k] [Field L] [Algebra k L]
    [PerfectField k] [Algebra.EssFiniteType k L] (htr : Algebra.trdeg k L = 1)
    (V : ValuationSubring L) (hV : V ≠ ⊤)
    (hk : ∀ c : k, algebraMap k L c ∈ V) :
    (placeOfValuationSubringOfTrdegOne k L htr V hV hk).toValuationSubring = V := rfl

/-- Every valuation subring contains all elements of an embedded finite constant field. -/
theorem finiteConstants_mem_valuationSubring
    (k L : Type*) [Field k] [Finite k] [Field L] [Algebra k L]
    (V : ValuationSubring L) (c : k) : algebraMap k L c ∈ V := by
  rw [← V.valuation_le_one_iff]
  exact FiniteField.valuation_algebraMap_le_one V.valuation c

end HereditaryAtomicity.CharP.FunctionField

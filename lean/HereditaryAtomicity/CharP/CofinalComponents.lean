import HereditaryAtomicity.CharP.CofinalNeighborhoods
import HereditaryAtomicity.CharP.CofinalComponentRatios

/-! Actual principal generators for an arbitrary cofinal family of killed
component classes, bounded below a chosen initial neighbourhood. -/
noncomputable section
namespace HereditaryAtomicity.CharP.Cofinal
open HereditaryAtomicity.DVRBase
open scoped nonZeroDivisors Topology
universe u

/-- The source family used in COFINAL. Every generator is tied to its actual
component ideal; the index type is arbitrary, with no sequential assumption. -/
structure ComponentSystem (R : Type u) [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R]
    (a : R) (ha : a ≠ 0) (Q : MaximalSpectrum R) (H : ℕ) where
  Index : Type u
  top : Index
  neighborhood : Index → Neighborhood a Q
  y : Index → R
  y_ne_zero : ∀ i, y i ≠ 0
  principal : ∀ i, componentIdeal (neighborhood i).clopen a ha ^ H = Ideal.span {y i}
  below_top : ∀ i, (neighborhood i).region ⊆ (neighborhood top).region
  cofinal : ∀ W : Neighborhood a Q, ∃ i, (neighborhood i).region ⊆ W.region

variable {R : Type u} [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R]
  {a : R} (ha : a ≠ 0) {Q : MaximalSpectrum R} {H : ℕ}

/-- Actual killed component classes on a cofinal neighbourhood family give
principal generators on an equally cofinal family below one chosen member. -/
theorem exists_componentSystem (haQ : a ∈ Q.asIdeal)
    (F : Set (Neighborhood a Q)) (hF : IsCofinal F)
    (hkill : ∀ U ∈ F,
      componentClassHom U.clopen ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ ^ H = 1) :
    Nonempty (ComponentSystem R a ha Q H) := by
  classical
  let W : Neighborhood a Q := ⟨{P | a ∈ P.asIdeal}, IsClopenInFiber.fiber a, haQ⟩
  obtain ⟨U₀, hU₀, _⟩ := hF W
  let ι := {U : Neighborhood a Q // U ∈ F ∧ U.region ⊆ U₀.region}
  have hgen (i : ι) : ∃ y : R, y ≠ 0 ∧ componentIdeal i.val.clopen a ha ^ H = Ideal.span {y} := by
    apply exists_generator_pow_of_class_eq_one _ (componentIdeal_isUnit i.val.clopen a ha) H
    exact hkill i.val i.property.1
  choose y hy hprincipal using hgen
  refine ⟨{
    Index := ι
    top := ⟨U₀, hU₀, Set.Subset.rfl⟩
    neighborhood := Subtype.val
    y := y
    y_ne_zero := hy
    principal := hprincipal
    below_top := fun i => i.property.2
    cofinal := ?_ }⟩
  intro W
  obtain ⟨U, hUF, hU⟩ := hF (U₀.inter W)
  exact ⟨⟨U, hUF, fun P hP => (hU hP).1⟩, fun P hP => (hU hP).2⟩


/-- The failure of cofinality of the killed components is exactly the
neighbourhood escape statement WC1, with its full universal shrinking clause. -/
theorem exists_unkilled_neighborhood_of_not_cofinal
    (hnot : ¬ IsCofinal {U : Neighborhood a Q |
      componentClassHom U.clopen ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ ^ H = 1}) :
    ∃ W : Neighborhood a Q, ∀ U : Neighborhood a Q, U.region ⊆ W.region →
      componentClassHom U.clopen ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ ^ H ≠ 1 := by
  classical
  simp only [IsCofinal, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hnot
  obtain ⟨W, hW⟩ := hnot
  exact ⟨W, fun U hUW hkill => hW U hkill hUW⟩

namespace ComponentSystem
variable (C : ComponentSystem R a ha Q H)

/-- Every generator has precisely its neighbourhood as its maximal support. -/
theorem support (hH : 0 < H) (i : C.Index) (P : MaximalSpectrum R) :
    C.y i ∈ P.asIdeal ↔ P ∈ (C.neighborhood i).region := by
  rw [support_of_span_eq_component_pow (C.neighborhood i).clopen a ha H hH
    (C.y i) (C.principal i).symm P]
  exact ⟨And.left, fun hP => ⟨hP, (C.neighborhood i).clopen.1 hP⟩⟩

/-- In particular every chosen source generator vanishes at Q. -/
theorem mem_center (hH : 0 < H) (i : C.Index) : C.y i ∈ Q.asIdeal :=
  (C.support ha hH i Q).mpr (C.neighborhood i).mem


/-- The literal source quotient between nested actual component generators. -/
def ratio (hH : 0 < H) (U V : C.Index)
    (hVU : (C.neighborhood V).region ⊆ (C.neighborhood U).region) : R :=
  (exists_component_power_ratio ha (C.neighborhood U).clopen (C.neighborhood V).clopen hVU
    H hH (C.y U) (C.y V) (C.y_ne_zero U) (C.y_ne_zero V) (C.principal U) (C.principal V)).choose

/-- The chosen source quotient is nonzero, has the exact annular support,
and is a local unit throughout the smaller neighbourhood. -/
theorem ratio_spec (hH : 0 < H) (U V : C.Index)
    (hVU : (C.neighborhood V).region ⊆ (C.neighborhood U).region) :
    C.ratio ha hH U V hVU ≠ 0 ∧
    C.y U = C.y V * C.ratio ha hH U V hVU ∧
    (∀ P : MaximalSpectrum R, C.ratio ha hH U V hVU ∈ P.asIdeal ↔
      P ∈ (C.neighborhood U).region \ (C.neighborhood V).region) ∧
    (∀ P : MaximalSpectrum R, P ∈ (C.neighborhood V).region →
      IsUnit (algebraMap R (Localization.AtPrime P.asIdeal) (C.ratio ha hH U V hVU))) := by
  obtain ⟨h0, heq, _, hsupp, hu⟩ :=
    (exists_component_power_ratio ha (C.neighborhood U).clopen (C.neighborhood V).clopen hVU
      H hH (C.y U) (C.y V) (C.y_ne_zero U) (C.y_ne_zero V) (C.principal U) (C.principal V)).choose_spec
  exact ⟨h0, heq, hsupp, hu⟩

/-- Nested source generators divide in the direction of shrinking. -/
theorem dvd_of_region_subset (hH : 0 < H) (U V : C.Index)
    (hVU : (C.neighborhood V).region ⊆ (C.neighborhood U).region) : C.y V ∣ C.y U :=
  ⟨C.ratio ha hH U V hVU, (C.ratio_spec ha hH U V hVU).2.1⟩

/-- Every source generator divides the fixed initial generator. -/
theorem dvd_top (hH : 0 < H) (i : C.Index) : C.y i ∣ C.y C.top :=
  C.dvd_of_region_subset ha hH C.top i (C.below_top i)

/-- Cofinality gives a common refinement of every pair of source indices. -/
theorem directed_refinement (U V : C.Index) :
    ∃ Z : C.Index, (C.neighborhood Z).region ⊆ (C.neighborhood U).region ∧
      (C.neighborhood Z).region ⊆ (C.neighborhood V).region := by
  obtain ⟨Z, hZ⟩ := C.cofinal ((C.neighborhood U).inter (C.neighborhood V))
  exact ⟨Z, fun _ h => (hZ h).1, fun _ h => (hZ h).2⟩

/-- The family used by the stage algebra is directed by actual source divisibility. -/
theorem directed_divisibility (hH : 0 < H) (U V : C.Index) :
    ∃ Z : C.Index, C.y Z ∣ C.y U ∧ C.y Z ∣ C.y V := by
  obtain ⟨Z, hZU, hZV⟩ := C.directed_refinement ha U V
  exact ⟨Z, C.dvd_of_region_subset ha hH U Z hZU, C.dvd_of_region_subset ha hH V Z hZV⟩

/-- Every nested quotient is a unit in the actual localization at Q. -/
theorem ratio_isUnit_at_center (hH : 0 < H) (U V : C.Index)
    (hVU : (C.neighborhood V).region ⊆ (C.neighborhood U).region) :
    IsUnit (algebraMap R (Localization.AtPrime Q.asIdeal) (C.ratio ha hH U V hVU)) :=
  (C.ratio_spec ha hH U V hVU).2.2.2 Q (C.neighborhood V).mem

/-- In every fraction field the constructed source ratio is the literal quotient. -/
theorem ratio_map_eq_div {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (hH : 0 < H) (U V : C.Index)
    (hVU : (C.neighborhood V).region ⊆ (C.neighborhood U).region) :
    algebraMap R K (C.ratio ha hH U V hVU) = algebraMap R K (C.y U) / algebraMap R K (C.y V) := by
  apply (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (C.y_ne_zero V))).mpr
  rw [(C.ratio_spec ha hH U V hVU).2.1, map_mul, mul_comm]

/-- Ratios multiply literally along nested neighbourhoods. -/
theorem ratio_mul (hH : 0 < H) (U V Z : C.Index)
    (hVU : (C.neighborhood V).region ⊆ (C.neighborhood U).region)
    (hZV : (C.neighborhood Z).region ⊆ (C.neighborhood V).region) :
    C.ratio ha hH U Z (hZV.trans hVU) =
      C.ratio ha hH U V hVU * C.ratio ha hH V Z hZV := by
  apply mul_left_cancel₀ (C.y_ne_zero Z)
  calc
    C.y Z * C.ratio ha hH U Z (hZV.trans hVU) = C.y U :=
      (C.ratio_spec ha hH U Z (hZV.trans hVU)).2.1.symm
    _ = C.y V * C.ratio ha hH U V hVU := (C.ratio_spec ha hH U V hVU).2.1
    _ = C.y Z * (C.ratio ha hH U V hVU * C.ratio ha hH V Z hZV) := by
      rw [(C.ratio_spec ha hH V Z hZV).2.1]
      ring

/-- An annulus inside any prescribed source-unit neighbourhood gives a
nonunit source factor, with its exact support and all stage-transition
factorizations retained. -/
theorem exists_annulus_factor (hH : 0 < H) (haQ : a ∈ Q.asIdeal)
    (hNI : (𝓝[≠] (⟨Q, haQ⟩ : MaximalFiber a)).NeBot)
    (L : C.Index) (s : R) (hs : s ∉ Q.asIdeal) :
    ∃ (V Z : C.Index) (e F r : R),
      (C.neighborhood Z).region ⊆ (C.neighborhood V).region ∧
      (C.neighborhood V).region ⊆ (C.neighborhood L).region ∩ {P | s ∉ P.asIdeal} ∧
      ((C.neighborhood V).region \ (C.neighborhood Z).region).Nonempty ∧
      e ≠ 0 ∧ F ≠ 0 ∧ ¬ IsUnit F ∧
      C.y L = e * C.y V ∧ C.y V = F * C.y Z ∧ C.y L = C.y Z * r ∧ F ∣ r ∧
      (∀ P : MaximalSpectrum R, F ∈ P.asIdeal ↔
        P ∈ (C.neighborhood V).region \ (C.neighborhood Z).region) ∧
      (∀ P : MaximalSpectrum R, F ∈ P.asIdeal → s ∉ P.asIdeal ∧ C.y C.top ∈ P.asIdeal) ∧
      IsUnit (algebraMap R (Localization.AtPrime Q.asIdeal) F) := by
  obtain ⟨V, Z, hZV, hVL, hne⟩ := exists_annulus_indexed ha haQ hNI
    C.neighborhood C.cofinal (C.neighborhood L) s hs
  have hVL' : (C.neighborhood V).region ⊆ (C.neighborhood L).region := fun _ h => (hVL h).1
  let e := C.ratio ha hH L V hVL'
  let F := C.ratio ha hH V Z hZV
  let r := C.ratio ha hH L Z (hZV.trans hVL')
  have he := C.ratio_spec ha hH L V hVL'
  have hF := C.ratio_spec ha hH V Z hZV
  have hr := C.ratio_spec ha hH L Z (hZV.trans hVL')
  have hFnu : ¬ IsUnit F := by
    obtain ⟨P, hP⟩ := hne
    intro hu
    exact P.isMaximal.ne_top (P.asIdeal.eq_top_of_isUnit_mem ((hF.2.2.1 P).mpr hP) hu)
  refine ⟨V, Z, e, F, r, hZV, hVL, hne, he.1, hF.1, hFnu,
    he.2.1.trans (mul_comm _ _), hF.2.1.trans (mul_comm _ _), hr.2.1, ?_, hF.2.2.1, ?_,
    C.ratio_isUnit_at_center ha hH V Z hZV⟩
  · exact ⟨e, (C.ratio_mul ha hH L V Z hVL' hZV).trans (mul_comm _ _)⟩
  · intro P hPF
    have hPV := ((hF.2.2.1 P).mp hPF).1
    exact ⟨(hVL hPV).2, (C.support ha hH C.top P).mpr (C.below_top V hPV)⟩

end ComponentSystem
end HereditaryAtomicity.CharP.Cofinal

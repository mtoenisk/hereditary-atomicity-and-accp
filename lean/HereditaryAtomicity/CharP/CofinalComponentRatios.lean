import HereditaryAtomicity.DVRBase.ComponentPicardFibers

/-!
# Actual ratios of principalized component powers

The second cofinal component condition uses integral ratios of generators for nested clopen
components. The exact annulus component ideal proves divisibility and support;
no fraction-field return, local ratio or support conclusion is assumed.
-/

noncomputable section
namespace HereditaryAtomicity.CharP.Cofinal
open HereditaryAtomicity.DVRBase
variable {R : Type*} [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R]

omit [IsDomain R] [Ring.KrullDimLE 1 R] in
/-- Relative clopens remain relative clopen after taking an annulus. -/
theorem isClopenInFiber_diff {a : R} {U V : Set (MaximalSpectrum R)}
    (hU : IsClopenInFiber a U) (hV : IsClopenInFiber a V) :
    IsClopenInFiber a (U \ V) := by
  refine ⟨fun _ h => hU.1 h.1, ?_⟩
  simpa only [Set.preimage_sdiff] using hU.2.diff hV.2

/-- Nested component ideals factor by the actual annulus component. -/
theorem componentIdeal_eq_mul_diff {a : R} (ha : a ≠ 0)
    {U V : Set (MaximalSpectrum R)}
    (hU : IsClopenInFiber a U) (hV : IsClopenInFiber a V) (hVU : V ⊆ U) :
    componentIdeal hU a ha = componentIdeal hV a ha *
      componentIdeal (isClopenInFiber_diff hU hV) a ha := by
  apply Ideal.eq_of_localization_maximal
  intro P hP
  let Q : MaximalSpectrum R := ⟨P, hP⟩
  rw [Ideal.map_mul]
  by_cases hQV : Q ∈ V
  · have hQU := hVU hQV
    have hQD : Q ∉ U \ V := fun h => h.2 hQV
    rw [(componentIdeal_spec hU a ha).map_mem Q hQU,
      (componentIdeal_spec hV a ha).map_mem Q hQV,
      (componentIdeal_spec (isClopenInFiber_diff hU hV) a ha).map_not_mem Q hQD,
      Ideal.mul_top]
  · rw [(componentIdeal_spec hV a ha).map_not_mem Q hQV, Ideal.top_mul]
    by_cases hQU : Q ∈ U
    · rw [(componentIdeal_spec hU a ha).map_mem Q hQU,
        (componentIdeal_spec (isClopenInFiber_diff hU hV) a ha).map_mem Q ⟨hQU, hQV⟩]
    · rw [(componentIdeal_spec hU a ha).map_not_mem Q hQU,
        (componentIdeal_spec (isClopenInFiber_diff hU hV) a ha).map_not_mem Q
          (fun h => hQU h.1)]

/-- WC2: actual generators of the same positive power on nested relative
clopens have a nonzero integral ratio with precisely the annular support. -/
theorem exists_component_power_ratio {a : R} (ha : a ≠ 0)
    {U V : Set (MaximalSpectrum R)}
    (hU : IsClopenInFiber a U) (hV : IsClopenInFiber a V) (hVU : V ⊆ U)
    (H : ℕ) (hH : 0 < H) (yU yV : R) (hyU : yU ≠ 0) (hyV : yV ≠ 0)
    (hgenU : componentIdeal hU a ha ^ H = Ideal.span {yU})
    (hgenV : componentIdeal hV a ha ^ H = Ideal.span {yV}) :
    ∃ r : R, r ≠ 0 ∧ yU = yV * r ∧
      Ideal.span {r} = componentIdeal (isClopenInFiber_diff hU hV) a ha ^ H ∧
      (∀ P : MaximalSpectrum R, r ∈ P.asIdeal ↔ P ∈ U \ V) ∧
      (∀ P : MaximalSpectrum R, P ∈ V →
        IsUnit (algebraMap R (Localization.AtPrime P.asIdeal) r)) := by
  have hprod : Ideal.span {yU} = Ideal.span {yV} *
      componentIdeal (isClopenInFiber_diff hU hV) a ha ^ H := by
    rw [← hgenU, ← hgenV, componentIdeal_eq_mul_diff ha hU hV hVU, mul_pow]
  have hdiv : yV ∣ yU := Ideal.span_singleton_le_span_singleton.mp
    (hprod ▸ Ideal.mul_le_left)
  obtain ⟨r, hr⟩ := hdiv
  have hr0 : r ≠ 0 := by
    intro h
    exact hyU (by rw [hr, h, mul_zero])
  have hspan : Ideal.span {r} = componentIdeal (isClopenInFiber_diff hU hV) a ha ^ H := by
    apply (Ideal.span_singleton_mul_left_inj hyV).mp
    rw [Ideal.span_singleton_mul_span_singleton, mul_comm r yV, ← hr,
      mul_comm _ (Ideal.span {yV})]
    exact hprod
  have hsupp (P : MaximalSpectrum R) : r ∈ P.asIdeal ↔ P ∈ U \ V := by
    rw [support_of_span_eq_component_pow (isClopenInFiber_diff hU hV) a ha H hH r hspan]
    exact ⟨And.left, fun h => ⟨h, hU.1 h.1⟩⟩
  refine ⟨r, hr0, hr, hspan, hsupp, fun P hPV => ?_⟩
  apply (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P.asIdeal) P.asIdeal r).mpr
  intro hrP
  exact ((hsupp P).mp hrP).2 hPV

end HereditaryAtomicity.CharP.Cofinal

import HereditaryAtomicity.Seminormalization
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Ideal

/-!
# Localization of ideal extensions

The literal intermediate ring `R+I` localizes to `R_M+I B_M`. In particular,
module finiteness of the ideal extension passes to the localized ideal extension.
-/

namespace HereditaryAtomicity

section

variable (R B T U : Type*) [CommRing R] [CommRing B] [CommRing T] [CommRing U]
  [Algebra R B] [Algebra R T] [Algebra B U] [Algebra R U] [Algebra T U]
  [IsScalarTower R B U] [IsScalarTower R T U]

/-- The canonical map between the two actual ideal extensions. -/
def idealExtensionLocalizationMap (I : Ideal B) :
    idealExtension R I →ₐ[R] idealExtension T (I.map (algebraMap B U)) where
  toFun x := ⟨algebraMap B U x, by
    obtain ⟨r, hr⟩ := x.property
    refine ⟨algebraMap R T r, ?_⟩
    have h := Ideal.mem_map_of_mem (algebraMap B U) hr
    simpa only [map_sub, ← IsScalarTower.algebraMap_apply] using h⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  commutes' r := Subtype.ext (by
    change algebraMap B U (algebraMap R B r) = algebraMap R U r
    rw [← IsScalarTower.algebraMap_apply])

variable (M : Submonoid R) [IsLocalization M T]
  [IsLocalization (Algebra.algebraMapSubmonoid B M) U]

/-- Clearing a denominator in the base ring and one in the ideal shows that
every localized ideal-extension element has a numerator in the original ring. -/
theorem idealExtensionLocalization_integer_multiple (I : Ideal B)
    (x : idealExtension T (I.map (algebraMap B U))) :
    ∃ s : M, ∃ e : idealExtension R I,
      idealExtensionLocalizationMap R B T U I e =
        algebraMap R (idealExtension T (I.map (algebraMap B U))) s * x := by
  obtain ⟨r, hr⟩ := x.property
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M r
  obtain ⟨⟨i, t⟩, ht⟩ := (IsLocalization.mem_map_algebraMap_iff
    (Algebra.algebraMapSubmonoid B M) U).mp hr
  obtain ⟨t, htM, htB⟩ := t.property
  let e : idealExtension R I := ⟨algebraMap R B (a * t) + algebraMap R B s * i, by
    refine ⟨a * t, ?_⟩
    simpa only [add_sub_cancel_left] using I.mul_mem_left (algebraMap R B s) i.property⟩
  refine ⟨s * ⟨t, htM⟩, e, Subtype.ext ?_⟩
  have hsU := congrArg (algebraMap T U) hs
  simp only [map_mul, ← IsScalarTower.algebraMap_apply] at hsU
  rw [← htB] at ht
  simp only [← IsScalarTower.algebraMap_apply] at ht
  change algebraMap B U (algebraMap R B (a * t) + algebraMap R B s * (i : B)) =
    algebraMap R U ((s : R) * t) * (x : U)
  simp only [map_add, map_mul, ← IsScalarTower.algebraMap_apply]
  rw [← hsU, ← ht]
  ring

/-- Localization commutes with the actual ideal-extension construction. -/
theorem idealExtensionLocalization_isLocalization (I : Ideal B) :
    let : Algebra (idealExtension R I)
        (idealExtension T (I.map (algebraMap B U))) :=
      (idealExtensionLocalizationMap R B T U I).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (idealExtension R I) M)
      (idealExtension T (I.map (algebraMap B U))) := by
  let E := idealExtension R I
  let F := idealExtension T (I.map (algebraMap B U))
  let f : E →ₐ[R] F := idealExtensionLocalizationMap R B T U I
  let : Algebra E F := f.toAlgebra
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, s, hs, rfl⟩
    change IsUnit (f (algebraMap R E s))
    rw [f.commutes, IsScalarTower.algebraMap_apply R T F]
    exact (IsLocalization.map_units T (⟨s, hs⟩ : M)).map (algebraMap T F)
  · intro x
    obtain ⟨s, e, he⟩ := idealExtensionLocalization_integer_multiple R B T U M I x
    refine ⟨⟨e, ⟨algebraMap R E s, s, s.property, rfl⟩⟩, ?_⟩
    change x * f (algebraMap R E s) = f e
    rw [f.commutes, mul_comm]
    exact he.symm
  · intro x y h
    have hU : algebraMap B U (x : B) = algebraMap B U (y : B) := congrArg Subtype.val h
    obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists
      (Algebra.algebraMapSubmonoid B M) U).mp hU
    obtain ⟨r, hr, hrB⟩ := s.property
    refine ⟨⟨algebraMap R E r, r, hr, rfl⟩, Subtype.ext ?_⟩
    change algebraMap R B r * (x : B) = algebraMap R B r * (y : B)
    rwa [← hrB] at hs

include M in
/-- A finite ideal extension stays finite after localization of the base and
ambient ring. No Noetherianity or finiteness of the ambient ring is required. -/
theorem finite_idealExtension_localization (I : Ideal B)
    [Module.Finite R (idealExtension R I)] :
    Module.Finite T (idealExtension T (I.map (algebraMap B U))) := by
  let E := idealExtension R I
  let F := idealExtension T (I.map (algebraMap B U))
  let f : E →ₐ[R] F := idealExtensionLocalizationMap R B T U I
  let : Algebra E F := f.toAlgebra
  let : IsScalarTower R E F := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let : IsLocalization (Algebra.algebraMapSubmonoid E M) F :=
    idealExtensionLocalization_isLocalization R B T U M I
  exact Module.Finite.of_isLocalization R E (Rₚ := T) (Sₚ := F) M

end

end HereditaryAtomicity

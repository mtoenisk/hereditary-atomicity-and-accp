import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Residue pullbacks inside integral extensions

The local dimension-one seminormalization is the actual ring `R + Jac(B)` inside
its normalization `B`. This file first constructs that residue pullback as an
honest subalgebra, retaining the ideal and its residue representatives.
-/

noncomputable section
namespace HereditaryAtomicity

universe u v

variable (R : Type u) [CommRing R] {B : Type v} [CommRing B] [Algebra R B]

/-- The actual intermediate ring `R + I` inside an `R`-algebra. -/
def idealExtension (I : Ideal B) : Subalgebra R B where
  carrier := {x | ∃ r : R, x - algebraMap R B r ∈ I}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨r + s, ?_⟩
    simpa only [map_add, add_sub_add_comm] using I.add_mem hr hs
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro x y ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨r * s, ?_⟩
    have h := I.add_mem (I.mul_mem_right y hr) (I.mul_mem_left (algebraMap R B r) hs)
    convert h using 1
    simp only [map_mul]
    ring
  algebraMap_mem' r := ⟨r, by simp⟩

@[simp]
theorem mem_idealExtension (I : Ideal B) (x : B) :
    x ∈ idealExtension R I ↔ ∃ r : R, x - algebraMap R B r ∈ I := Iff.rfl

theorem ideal_le_idealExtension (I : Ideal B) {x : B} (hx : x ∈ I) :
    x ∈ idealExtension R I := ⟨0, by simpa using hx⟩

/-- The ideal `I` as an ideal of the intermediate ring `R+I`. -/
def idealExtensionIdeal (I : Ideal B) : Ideal (idealExtension R I) :=
  I.comap (idealExtension R I).val.toRingHom

@[simp]
theorem mem_idealExtensionIdeal (I : Ideal B) (x : idealExtension R I) :
    x ∈ idealExtensionIdeal R I ↔ (x : B) ∈ I := Iff.rfl

theorem idealExtension_exists_residue_representative (I : Ideal B)
    (x : idealExtension R I) :
    ∃ r : R, x - algebraMap R (idealExtension R I) r ∈ idealExtensionIdeal R I :=
  x.property

/-- The local candidate for seminormalization: actual residues from the base ring. -/
abbrev jacobsonExtension : Subalgebra R B :=
  idealExtension R (Ideal.jacobson (⊥ : Ideal B))

/-- Every intermediate ring of an integral algebra is integral. -/
theorem idealExtension_isIntegral (I : Ideal B) [Algebra.IsIntegral R B] :
    Algebra.IsIntegral R (idealExtension R I) :=
  Algebra.IsIntegral.of_injective (idealExtension R I).val Subtype.val_injective

/-- Membership in the Jacobson pullback is the literal residue condition. -/
theorem mem_jacobsonExtension (x : B) :
    x ∈ jacobsonExtension R (B := B) ↔
      ∃ r : R, x - algebraMap R B r ∈ Ideal.jacobson (⊥ : Ideal B) := Iff.rfl

section Local

variable [IsLocalRing R] [Nontrivial B] [Algebra.IsIntegral R B]

theorem jacobson_comap_eq_maximalIdeal :
    (Ideal.jacobson (⊥ : Ideal B)).comap (algebraMap R B) =
      IsLocalRing.maximalIdeal R := by
  apply le_antisymm
  · apply IsLocalRing.le_maximalIdeal
    intro htop
    have h1 : (1 : B) ∈ Ideal.jacobson (⊥ : Ideal B) := by
      have : (1 : R) ∈ (Ideal.jacobson (⊥ : Ideal B)).comap (algebraMap R B) := by
        rw [htop]; trivial
      simpa using this
    exact bot_ne_top ((Ideal.jacobson_eq_top_iff).mp (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one))
  · intro r hr
    apply Ideal.mem_sInf.mpr
    rintro P ⟨_, hP⟩
    let : P.IsMaximal := hP
    have hpr := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap R B) (algebraMap_isIntegral_iff.mpr inferInstance) P
    have heq := IsLocalRing.eq_maximalIdeal hpr
    change r ∈ P.comap (algebraMap R B)
    rwa [heq]

theorem jacobsonExtension_isUnit_iff (x : jacobsonExtension R (B := B)) :
    IsUnit x ↔ (x : B) ∉ Ideal.jacobson (⊥ : Ideal B) := by
  let J := Ideal.jacobson (⊥ : Ideal B)
  constructor
  · intro hx hxJ
    have : J = ⊤ := J.eq_top_of_isUnit_mem hxJ (hx.map (jacobsonExtension R).val.toRingHom)
    exact bot_ne_top (Ideal.jacobson_eq_top_iff.mp this)
  · intro hx
    obtain ⟨r, hr⟩ := x.property
    have hrm : r ∉ IsLocalRing.maximalIdeal R := by
      intro hrm
      have hrJ : algebraMap R B r ∈ J := by
        change r ∈ J.comap (algebraMap R B)
        rw [jacobson_comap_eq_maximalIdeal R]
        exact hrm
      exact hx (by simpa only [sub_add_cancel] using J.add_mem hr hrJ)
    have hu : IsUnit (algebraMap R B r) :=
      (show IsUnit r by simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] using hrm).map (algebraMap R B)
    obtain ⟨u, hu⟩ := hu
    have hun : IsUnit (((x : B) - (u : B)) * (↑(u⁻¹) : B) + 1) := by
      apply Ideal.mem_jacobson_bot.mp
      simpa only [hu] using hr
    have hux : IsUnit (x : B) := by
      convert hun.mul u.isUnit using 1
      simp [sub_mul]
    let : Algebra.IsIntegral (jacobsonExtension R (B := B)) B :=
      Algebra.IsIntegral.tower_top (R := R)
    exact isUnit_of_map_unit (algebraMap (jacobsonExtension R (B := B)) B) x hux

theorem jacobsonExtension_isLocalRing : IsLocalRing (jacobsonExtension R (B := B)) := by
  apply IsLocalRing.of_nonunits_add
  intro x y hx hy
  simp only [mem_nonunits_iff, jacobsonExtension_isUnit_iff, not_not] at hx hy ⊢
  exact (Ideal.jacobson (⊥ : Ideal B)).add_mem hx hy

theorem jacobsonExtension_maximalIdeal
    [IsLocalRing (jacobsonExtension R (B := B))] :
    IsLocalRing.maximalIdeal (jacobsonExtension R (B := B)) =
      idealExtensionIdeal R (Ideal.jacobson (⊥ : Ideal B)) := by
  ext x
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    jacobsonExtension_isUnit_iff, not_not, mem_idealExtensionIdeal]

theorem jacobsonExtension_exists_residue_representative
    [IsLocalRing (jacobsonExtension R (B := B))] (x : jacobsonExtension R (B := B)) :
    ∃ r : R, x - algebraMap R (jacobsonExtension R (B := B)) r ∈
      IsLocalRing.maximalIdeal (jacobsonExtension R (B := B)) := by
  rw [jacobsonExtension_maximalIdeal R]
  exact idealExtension_exists_residue_representative R _ x

end Local

end HereditaryAtomicity

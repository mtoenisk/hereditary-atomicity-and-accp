import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Finite images in prime characteristic from rational coordinates

The logarithmic derivative in the finite-rank image bound kills powers of the characteristic.
Every finite sample of a subgroup of a finite-dimensional rational vector
space lies in a free abelian group of uniformly bounded rank. Reducing the
coordinates of the sample modulo the characteristic bounds its image.
-/

open scoped nonZeroDivisors

namespace HereditaryAtomicity.AffinePerfection

variable (p : ℕ) [hp : NeZero p] {U V : Type*}
    [AddCommGroup U] [rationalSpace : Module ℚ U] [dimension : FiniteDimensional ℚ U]
    [AddCommGroup V] [modularSpace : Module (ZMod p) V]

include hp rationalSpace dimension modularSpace

private theorem sample_card_le (S : AddSubgroup U) (f : S →+ V)
    {n : ℕ} (x : Fin n → S) (hx : Function.Injective (f ∘ x)) :
    n ≤ p ^ Module.finrank ℚ U := by
  classical
  let H := Submodule.span ℤ (Set.range x)
  let : Module.Finite ℤ H := Module.Finite.span_of_finite ℤ (Set.finite_range x)
  let incl : H →ₗ[ℤ] U := S.subtype.toIntLinearMap.comp H.subtype
  have hincl : Function.Injective incl := Subtype.val_injective.comp Subtype.val_injective
  let : Module.IsTorsionFree ℤ U := Module.IsTorsionFree.trans ℚ
  let : Module.IsTorsionFree ℤ H := hincl.moduleIsTorsionFree incl incl.map_smul
  let b := Module.finBasis ℤ H
  have hind := b.linearIndependent.map' incl (LinearMap.ker_eq_bot.mpr hincl)
  have hr : Module.finrank ℤ H ≤ Module.finrank ℚ U := by
    simpa using (hind.localization ℚ (nonZeroDivisors ℤ)).fintype_card_le_finrank
  let y (i : Fin n) : H := ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  let coords (i : Fin n) (t : Fin (Module.finrank ℤ H)) : ZMod p := b.repr (y i) t
  let g : H →+ V := f.comp H.subtype.toAddMonoidHom
  have recover (i : Fin n) : ∑ t, coords i t • g (b t) = f (x i) := by
    change ∑ t, coords i t • g (b t) = g (y i)
    simpa only [coords, Int.cast_smul_eq_zsmul, map_sum, map_zsmul] using
      congrArg g (b.sum_repr (y i))
  have hi : Function.Injective coords := by
    intro i j hij
    apply hx
    change f (x i) = f (x j)
    rw [← recover i, ← recover j, hij]
  have hcard := Fintype.card_le_of_injective coords hi
  simpa using hcard.trans (by
    simpa using (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne p)) hr))

/-- An additive homomorphism to a module modulo a positive integer has finite
image on an arbitrary subgroup of a finite-dimensional rational vector space. -/
theorem finite_range_on_rational_subgroup (S : AddSubgroup U) (f : S →+ V) :
    (Set.range f).Finite := by
  classical
  by_contra hinf
  have : Infinite (Set.range f) := Set.infinite_coe_iff.mpr hinf
  let n := p ^ Module.finrank ℚ U + 1
  let z : Fin n → Set.range f := fun i => Infinite.natEmbedding (Set.range f) i.val
  choose x hx using fun i => (z i).property
  have hi : Function.Injective (f ∘ x) := by
    intro i j h
    apply Fin.ext
    apply (Infinite.natEmbedding (Set.range f)).injective
    apply Subtype.ext
    exact (hx i).symm.trans (h.trans (hx j))
  exact Nat.not_succ_le_self _ (sample_card_le p S f x hi)

/-- A map to a module modulo a positive integer has finite image if it kills
the kernel of a homomorphism to finitely many rational coordinates. This
allows the coordinates to be defined modulo a group of scalar units. -/
theorem finite_range_of_rational_coordinates {G : Type*} [AddCommGroup G]
    (j : G →+ U) (f : G →+ V) (hker : j.ker ≤ f.ker) : (Set.range f).Finite := by
  let g := (QuotientAddGroup.lift j.ker f hker).comp
    (QuotientAddGroup.quotientKerEquivRange j).symm.toAddMonoidHom
  refine (finite_range_on_rational_subgroup p j.range g).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨(QuotientAddGroup.quotientKerEquivRange j) (QuotientAddGroup.mk' j.ker x), ?_⟩
  simp [g]

omit modularSpace in
/-- The quotient of any rational-coordinate subgroup by its multiples of a
positive integer is finite, without a finite-generation hypothesis. -/
theorem finite_quotient_nsmul (S : AddSubgroup U) :
    Finite (S ⧸ (nsmulAddMonoidHom (α := S) p).range) := by
  let H := (nsmulAddMonoidHom (α := S) p).range
  let : Module (ZMod p) (S ⧸ H) :=
    QuotientAddGroup.zmodModule (n := p) fun x => ⟨x, rfl⟩
  have h := finite_range_on_rational_subgroup p S (QuotientAddGroup.mk' H)
  rw [(QuotientAddGroup.mk'_surjective H).range_eq, Set.finite_univ_iff] at h
  exact h

end HereditaryAtomicity.AffinePerfection

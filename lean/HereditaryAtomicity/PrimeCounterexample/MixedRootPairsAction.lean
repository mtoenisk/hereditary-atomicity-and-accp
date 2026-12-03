import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-! # The Galois action on ordered pairs of distinct roots

Adjoining a first root supplies the stabilizer field. If the polynomial
remaining after removing its linear factor is irreducible there, any two
other roots in a normal overfield are conjugate under an automorphism fixing
the first root. This gives double transitivity on the splitting-field roots.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedRootPairsAction

open Polynomial
open scoped Polynomial

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The quotient after removing the universal first root. -/
def residual (f : F[X]) : (AdjoinRoot f)[X] :=
  f.map (AdjoinRoot.of f) /ₘ (X - C (AdjoinRoot.root f))

theorem linear_mul_residual (f : F[X]) :
    (X - C (AdjoinRoot.root f)) * residual f = f.map (AdjoinRoot.of f) :=
  mul_divByMonic_eq_iff_isRoot.mpr (AdjoinRoot.isRoot_root f)

private theorem conjugate_roots [Normal F E] {f : F[X]} (hf : Irreducible f)
    {x y : E} (hx : aeval x f = 0) (hy : aeval y f = 0) :
    ∃ g : E ≃ₐ[F] E, g x = y := by
  exact (Normal.minpoly_eq_iff_mem_orbit E).mp
    ((minpoly.eq_of_irreducible hf hy).symm.trans (minpoly.eq_of_irreducible hf hx))

/-- In any normal overfield, the stabilizer of a first root acts transitively
on the other roots when the residual polynomial is irreducible. -/
theorem exists_automorphism_fixing_root [Normal F E] {f : F[X]} (hf : Irreducible f)
    (hr : Irreducible (residual f)) {a x y : E}
    (ha : aeval a f = 0) (hx : aeval x f = 0) (hy : aeval y f = 0)
    (hxa : x ≠ a) (hya : y ≠ a) :
    ∃ g : E ≃ₐ[F] E, g a = a ∧ g x = y := by
  let : Fact (Irreducible f) := ⟨hf⟩
  let A := AdjoinRoot f
  let j : A →ₐ[F] E := AdjoinRoot.liftAlgHom f (Algebra.ofId F E) a ha
  let : Algebra A E := j.toRingHom.toAlgebra
  have : IsScalarTower F A E := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have : Normal A E := Normal.tower_top_of_normal F A E
  have hroot : algebraMap A E (AdjoinRoot.root f) = a := AdjoinRoot.liftAlgHom_root ..
  have other (z : E) (hz : aeval z f = 0) (hza : z ≠ a) : aeval z (residual f) = 0 := by
    have h := congrArg (aeval z : A[X] →ₐ[A] E) (linear_mul_residual f)
    rw [map_mul, map_sub, aeval_X, aeval_C, hroot, ← AdjoinRoot.algebraMap_eq,
      aeval_map_algebraMap A, hz] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hza)
  obtain ⟨g, hg⟩ := conjugate_roots hr (other x hx hxa) (other y hy hya)
  refine ⟨g.restrictScalars F, ?_, hg⟩
  change g a = a
  rw [← hroot, g.commutes]

/-- A normal overfield contains an automorphism realizing either prescribed
ordered pair of distinct roots as the image of the other. -/
theorem exists_automorphism_on_root_pair [Normal F E] {f : F[X]} (hf : Irreducible f)
    (hr : Irreducible (residual f)) {a b c d : E}
    (ha : aeval a f = 0) (hb : aeval b f = 0) (hc : aeval c f = 0) (hd : aeval d f = 0)
    (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ g : E ≃ₐ[F] E, g a = c ∧ g b = d := by
  obtain ⟨g, hga⟩ := conjugate_roots hf ha hc
  have hgb : aeval (g b) f = 0 := by
    rw [aeval_algHom_apply g, hb, map_zero]
  have hne : g b ≠ c := fun h => hab ((g.injective (h.trans hga.symm)).symm)
  obtain ⟨h, hc', hd'⟩ := exists_automorphism_fixing_root hf hr hc hgb hd hne hcd.symm
  exact ⟨g.trans h, (congrArg h hga).trans hc', hd'⟩

/-- The actual Galois group of the polynomial is doubly transitive on its
splitting-field roots. -/
theorem isMultiplyPretransitive_of_residual {f : F[X]} (hf : Irreducible f)
    (hr : Irreducible (residual f)) :
    MulAction.IsMultiplyPretransitive f.Gal (f.rootSet f.SplittingField) 2 := by
  apply MulAction.is_two_pretransitive_iff.mpr
  intro a b c d hab hcd
  obtain ⟨g, hga, hgb⟩ := exists_automorphism_on_root_pair hf hr
    (mem_rootSet.mp a.property).2 (mem_rootSet.mp b.property).2
    (mem_rootSet.mp c.property).2 (mem_rootSet.mp d.property).2
    (fun h => hab (Subtype.ext h)) (fun h => hcd (Subtype.ext h))
  exact ⟨g, Subtype.ext hga, Subtype.ext hgb⟩

end HereditaryAtomicity.PrimeCounterexample.MixedRootPairsAction

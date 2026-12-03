import HereditaryAtomicity.CharTwoCounterexample.EndpointFibres
import HereditaryAtomicity.PrimeCounterexample.RadicialConductor

/-!
# Elementwise Frobenius descent for integral algebras

In an integral extension every geometric point of the monogenic intermediate
algebra extends to the whole algebra. Agreement on its generator therefore
reduces the integral case to finite radicial descent.
-/

namespace HereditaryAtomicity.PrimeCounterexample

universe u

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Algebra.IsIntegral R B]

/-- If field-valued points of an integral algebra agreeing on the base agree
on `b`, the entire monogenic algebra `R[b]` satisfies point separation. -/
theorem field_points_unique_adjoin_singleton_of_integral (b : B)
    (h : ∀ (L : Type u) [Field L] (f g : B →+* L),
      f.comp (algebraMap R B) = g.comp (algebraMap R B) → f b = g b)
    (K : Type u) [Field K] (f g : Algebra.adjoin R {b} →+* K)
    (hbase : f.comp (algebraMap R _) = g.comp (algebraMap R _)) : f = g := by
  let C := Algebra.adjoin R ({b} : Set B)
  let x : C := ⟨b, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let i := algebraMap C B
  have hi : Function.Injective i := Subtype.val_injective
  have : Algebra.IsIntegral C B := Algebra.IsIntegral.tower_top (R := R)
  have hint : i.IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  let j := algebraMap K (AlgebraicClosure K)
  obtain ⟨F, hF⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral
    i hi hint (j.comp f)
  obtain ⟨G, hG⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral
    i hi hint (j.comp g)
  have hB : F.comp (algebraMap R B) = G.comp (algebraMap R B) := by
    ext r
    exact calc
      F (i (algebraMap R C r)) = j (f (algebraMap R C r)) := DFunLike.congr_fun hF _
      _ = j (g (algebraMap R C r)) := congrArg j (DFunLike.congr_fun hbase r)
      _ = G (i (algebraMap R C r)) := (DFunLike.congr_fun hG _).symm
  have hx : f x = g x := by
    apply j.injective
    calc
      j (f x) = F (i x) := (DFunLike.congr_fun hF x).symm
      _ = G (i x) := h _ F G hB
      _ = j (g x) := DFunLike.congr_fun hG x
  let : Algebra R K := (f.comp (algebraMap R C)).toAlgebra
  let f' : C →ₐ[R] K := ⟨f, fun _ => rfl⟩
  let g' : C →ₐ[R] K := ⟨g, fun r => (DFunLike.congr_fun hbase r).symm⟩
  have heq : f' = g' := AlgHom.adjoin_ext fun y hy => by
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact hx
  exact congrArg AlgHom.toRingHom heq

/-- Ring-level Frobenius descent for an individual integral element distinguished
by point separation. The exponent may depend on the element. -/
theorem exists_pow_mem_range_of_integral_of_field_points
    (p : ℕ) [Fact p.Prime] [CharP B p] (b : B)
    (h : ∀ (L : Type u) [Field L] (f g : B →+* L),
      f.comp (algebraMap R B) = g.comp (algebraMap R B) → f b = g b) :
    ∃ n : ℕ, b ^ p ^ n ∈ Set.range (algebraMap R B) := by
  let C := Algebra.adjoin R ({b} : Set B)
  let x : C := ⟨b, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have : Module.Finite R C := Algebra.finite_adjoin_simple_of_isIntegral
    (Algebra.IsIntegral.isIntegral (R := R) b)
  have : CharP C p := (algebraMap C B).charP
    Subtype.val_injective p
  obtain ⟨n, r, hr⟩ := exists_pow_mem_range_of_finite_of_field_points p
    (field_points_unique_adjoin_singleton_of_integral b h) x
  exact ⟨n, r, congrArg Subtype.val hr⟩

/-- An integral universally injective affine morphism in prime characteristic
sends some Frobenius power of each element of the extension into the base. -/
theorem exists_pow_mem_range_of_integral_of_universallyInjective
    (p : ℕ) [Fact p.Prime] [CharP B p]
    (h : AlgebraicGeometry.UniversallyInjective
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R B)))) (x : B) :
    ∃ n : ℕ, x ^ p ^ n ∈ Set.range (algebraMap R B) := by
  apply exists_pow_mem_range_of_integral_of_field_points p x
  intro K _ f g hbase
  exact RingHom.congr_fun ((universallyInjective_spec_iff_field_points _).mp h K f g hbase) x

end HereditaryAtomicity.PrimeCounterexample

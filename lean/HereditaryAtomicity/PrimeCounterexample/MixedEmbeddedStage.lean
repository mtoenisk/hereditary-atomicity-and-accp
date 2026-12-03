import HereditaryAtomicity.PrimeCounterexample.MixedGeometricSeed
import HereditaryAtomicity.CharTwoCounterexample.EndpointFibres
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Embedding successive covers while changing constants

The coefficient embedding in a common overfield is specified separately from the old stage
embedding. Geometric integrality makes their multiplication map injective. A finite integral
domain cover of that tensor product then embeds extending both prescribed maps simultaneously.
-/

noncomputable section
open scoped TensorProduct

namespace HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedStage

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
  {U : Type*} [Field U]

/-- A map from an integral domain extension is faithful as soon as its restriction is faithful. -/
theorem injective_of_comp [Nontrivial A] (i : A →+* B) (hi : i.IsIntegral) (g : B →+* U)
    (hgi : Function.Injective (g.comp i)) : Function.Injective g := by
  let := i.toAlgebra
  let : Algebra.IsIntegral A B := ⟨hi⟩
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply Ideal.eq_bot_of_under_eq_bot (R := A)
  change (RingHom.ker g).comap i = ⊥
  rw [RingHom.comap_ker]
  exact (RingHom.injective_iff_ker_eq_bot _).mp hgi

/-- Embed a finite or integral domain cover in the original common algebraically closed field. -/
theorem extend_embedding [Nontrivial A] [IsAlgClosed U] (i : A →+* B) (hi : Function.Injective i)
    (hint : i.IsIntegral) (f : A →+* U) (hf : Function.Injective f) :
    ∃ g : B →+* U, Function.Injective g ∧ g.comp i = f ∧ f.range ≤ g.range := by
  obtain ⟨g, hg⟩ :=
    CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral i hi hint f
  refine ⟨g, injective_of_comp i hint g (hg ▸ hf), hg, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨i a, RingHom.congr_fun hg a⟩

section Constants

variable {k l : Type*} [Field k] [Field l] [Algebra k A] [Algebra k l]
    [Algebra k U] [Algebra l U] [IsScalarTower k l U]

/-- Simultaneously realize the existing stage and the chosen extension of constants. -/
def constantMap (f : A →ₐ[k] U) : A ⊗[k] l →ₐ[k] U :=
  Algebra.TensorProduct.lift f (IsScalarTower.toAlgHom k l U) (fun _ _ => Commute.all _ _)

@[simp] theorem constantMap_tmul (f : A →ₐ[k] U) (a : A) (c : l) :
    constantMap (l := l) f (a ⊗ₜ[k] c) = f a * algebraMap l U c := rfl

/-- Geometric integrality suffices for any algebraic extension of constants, including the
infinite union of finite coefficient fields. -/
theorem constantMap_injective [Nontrivial A] [Algebra.IsIntegral k l] [IsDomain (A ⊗[k] l)]
    (f : A →ₐ[k] U) (hf : Function.Injective f) : Function.Injective (constantMap (l := l) f) := by
  apply injective_of_comp (algebraMap A (A ⊗[k] l)) (algebraMap_isIntegral_iff.mpr inferInstance)
  have h : (constantMap (l := l) f).toRingHom.comp (algebraMap A (A ⊗[k] l)) = f.toRingHom := by
    ext a
    change f a * algebraMap l U 1 = f a
    simp
  exact h ▸ hf

/-- The next integral domain cover of the scalar-extended old stage embeds over both prescribed
maps. The increasing subrings can therefore be formed using their literal images in one field. -/
theorem extend_after_constantChange [Nontrivial A] [IsAlgClosed U] [Algebra.IsIntegral k l]
    [IsDomain (A ⊗[k] l)] (f : A →ₐ[k] U) (hf : Function.Injective f)
    (i : A ⊗[k] l →+* B) (hi : Function.Injective i) (hint : i.IsIntegral) :
    ∃ g : B →+* U, Function.Injective g ∧
      (∀ a c, g (i (a ⊗ₜ[k] c)) = f a * algebraMap l U c) ∧ f.toRingHom.range ≤ g.range ∧
      (algebraMap l U).range ≤ g.range := by
  obtain ⟨g, hg, he, -⟩ :=
    extend_embedding i hi hint (constantMap (l := l) f).toRingHom (constantMap_injective (l := l) f hf)
  have h (a : A) (c : l) : g (i (a ⊗ₜ[k] c)) = f a * algebraMap l U c :=
    RingHom.congr_fun he (a ⊗ₜ[k] c)
  refine ⟨g, hg, h, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, by simpa using h a 1⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, by simpa using h 1 c⟩

end Constants

section FullConstants

variable {k L : Type*} [Field k] [Field L] [IsAlgClosed L] [Algebra k L] [Algebra k A]

/-- At a geometrically integral stage, every element algebraic over the old constants already
belongs to those constants. A linear retraction on the constant extension descends scalar
membership from a single algebraically closed test field. -/
theorem full_constants_of_geometricDomain [IsDomain (L ⊗[k] A)] (x : A) (hx : IsIntegral k x) :
    x ∈ (algebraMap k A).range := by
  let T := L ⊗[k] A
  let j := Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A)
  have hi : IsIntegral L (j x) := (hx.map j).tower_top
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := L) (K := integralClosure L T)).surjective (⟨j x, hi⟩ : integralClosure L T)
  have h : c ⊗ₜ[k] (1 : A) = 1 ⊗ₜ[k] x := congrArg Subtype.val hc
  let m := Algebra.linearMap k L
  let q := m.leftInverse
  have hq : q 1 = 1 := by
    simpa [m, q] using m.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr
      (algebraMap k L).injective) 1
  let d := (TensorProduct.lid k A).toLinearMap.comp (q.rTensor A)
  refine ⟨q c, ?_⟩
  have hd := congrArg d h
  simpa [d, hq, Algebra.smul_def] using hd

/-- The same constant field is algebraically closed in the function field of a normal,
geometrically integral stage. -/
theorem fraction_full_constants_of_geometricDomain [IsDomain A] [IsIntegrallyClosed A]
    [IsDomain (L ⊗[k] A)] {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra k F] [IsScalarTower k A F] (x : F) :
    IsAlgebraic k x ↔ x ∈ (algebraMap k F).range := by
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.isIntegral.tower_top (A := A))
    have ha : IsIntegral k a := (isIntegral_algHom_iff (IsScalarTower.toAlgHom k A F)
      (IsFractionRing.injective A F)).mp hx.isIntegral
    obtain ⟨c, rfl⟩ := full_constants_of_geometricDomain (L := L) a ha
    exact ⟨c, (IsScalarTower.algebraMap_apply k A F c)⟩
  · rintro ⟨a, rfl⟩
    exact (isIntegral_algebraMap : IsIntegral k (algebraMap k F a)).isAlgebraic

end FullConstants

end HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedStage

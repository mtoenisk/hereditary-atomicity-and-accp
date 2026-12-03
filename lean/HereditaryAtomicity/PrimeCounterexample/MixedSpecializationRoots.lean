import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.Perm.Support

/-! # The roots in a separable specialization of a split polynomial

A split monic polynomial has all its roots in the chosen integral model.
A specialization to a separable polynomial identifies these roots bijectively
with the residue roots, even when the specialization map has nonzero kernel.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots

open Polynomial
open scoped Polynomial

/-- Base scalars commute with the automorphism action in an algebra tower. -/
theorem scalarComm (R k L : Type*) [CommRing R] [Field k] [Field L]
    [Algebra R k] [Algebra k L] [Algebra R L] [IsScalarTower R k L] :
    SMulCommClass (L ≃ₐ[k] L) R L :=
  ⟨fun σ r x => (σ.restrictScalars R).toLinearEquiv.map_smul r x⟩

variable {A B C : Type*} [CommRing A] [CommRing B] [IsDomain B] [CommRing C] [IsDomain C]
  [Algebra A B] [Algebra A C]

/-- The bijection on roots of a split polynomial induced by an algebra map
which is injective on those roots. -/
def rootsEquiv (f : A[X]) (hm : f.Monic) (hs : (f.map (algebraMap A B)).Splits)
    (φ : B →ₐ[A] C) (hφ : Set.InjOn φ (f.rootSet B)) : f.rootSet B ≃ f.rootSet C := by
  have he := hs.image_rootSet_of_map_ne_zero φ (hm.map _).ne_zero
  let g (x : f.rootSet B) : f.rootSet C := ⟨φ x, he ▸ ⟨x,x.property,rfl⟩⟩
  refine Equiv.ofBijective g ⟨fun a b hab => Subtype.ext (hφ a.property b.property (congrArg Subtype.val hab)), ?_⟩
  intro y
  have hy : (y : C) ∈ φ '' f.rootSet B := by rw [he]; exact y.property
  obtain ⟨x,hx,hxy⟩ := hy
  exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩

theorem rootsEquiv_apply (f : A[X]) (hm : f.Monic) (hs : (f.map (algebraMap A B)).Splits)
    (φ : B →ₐ[A] C) (hφ : Set.InjOn φ (f.rootSet B)) (x : f.rootSet B) :
    (rootsEquiv f hm hs φ hφ x : C) = φ x := rfl

/-- Separability of the specialized polynomial forbids two coincident
reductions of distinct integral roots. -/
theorem injOn_of_separable_map (f : A[X]) (hm : f.Monic) (hs : (f.map (algebraMap A B)).Splits)
    (φ : B →ₐ[A] C) (hsep : (f.map (algebraMap A C)).Separable) :
    Set.InjOn φ (f.rootSet B) := by
  classical
  have he : (f.map (algebraMap A B)).map (φ : B →+* C) = f.map (algebraMap A C) := by
    rw [map_map, φ.comp_algebraMap]
  have hn := nodup_roots hsep
  have hnz : (f.map (algebraMap A B)).map (φ : B →+* C) ≠ 0 := he ▸ (hm.map _).ne_zero
  rw [← he, hs.roots_map_of_ne_zero hnz] at hn
  intro x hx y hy hxy
  apply Multiset.inj_on_of_nodup_map hn x _ y _ hxy
  · simpa only [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots_def] using hx
  · simpa only [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots_def] using hy

/-- Transport a transposition across an intertwining bijection. -/
theorem isSwap_of_intertwines {X Y : Type*} [DecidableEq X] [DecidableEq Y] (e : X ≃ Y)
    (s : Equiv.Perm X) (t : Equiv.Perm Y) (he : ∀ x, e (s x) = t (e x))
    (hs : s.IsSwap) : t.IsSwap := by
  obtain ⟨a,b,hab,hs⟩ := hs
  refine ⟨e a,e b,e.injective.ne hab,?_⟩
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← he, ← e.injective.map_swap a b x, hs]

/-- The identity permutation transports across the same bijection. -/
theorem eq_one_of_intertwines {X Y : Type*} (e : X ≃ Y)
    (s : Equiv.Perm X) (t : Equiv.Perm Y) (he : ∀ x, e (s x) = t (e x))
    (hs : s = 1) : t = 1 := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← he, hs]
  rfl

end HereditaryAtomicity.PrimeCounterexample.MixedSpecializationRoots

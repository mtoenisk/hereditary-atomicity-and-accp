import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedBalanced
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-! # Balanced coordinates in the literal geometric stage -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedBalanced
open CharTwoCounterexample

section Image

variable {A Ω U : Type*} [CommRing A] [Field Ω] [Field U] [Algebra Ω U]

/-- The image of a balanced presentation lies in any subring containing
its base and the two selected coordinates. -/
private theorem range_le_of_coordinates (f : A) (m n : ℕ) (g : FactorCover.Ring f m n →+* U)
    (T : Subring U) (hold : ∀ a : A, g (algebraMap A _ a) ∈ T)
    (hb : g (FactorCover.B f m n) ∈ T) (hc : g (FactorCover.C f m n) ∈ T) :
    g.range ≤ T := by
  let : Algebra A U := (g.comp (algebraMap A _)).toAlgebra
  let φ : FactorCover.Ring f m n →ₐ[A] U := ⟨g, fun _ => rfl⟩
  let S : Subalgebra A U := { T.toSubsemiring with algebraMap_mem' := hold }
  have H : ⊤ ≤ S.comap φ := by
    rw [← FactorCover.adjoin_coordinates f m n]
    apply Algebra.adjoin_le
    rintro _ (rfl | hy)
    · exact hb
    · obtain rfl := Set.mem_singleton_iff.mp hy
      exact hc
  rintro _ ⟨x,rfl⟩
  exact H (show x ∈ (⊤ : Subalgebra A _) from trivial)

/-- The geometric balanced model on the old literal geometric stage
equals the geometric image of the chosen arithmetic cover, fixing its
entire old geometric stage and identifying both selected coordinates.
Any arithmetic embedding of the cover works at the common auxiliary prime. -/
theorem geometric_image_equiv
    (f : A) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (g : FactorCover.Ring f m n →+* U) (G H : Subalgebra Ω U) (hGH : G ≤ H)
    (hnew : H = Algebra.adjoin Ω (g.range : Set U)) (z : G)
    (hz : (z : U) = g (algebraMap A _ f))
    (hold : ∀ a : A, g (algebraMap A _ a) ∈ G)
    [IsDomain (FactorCover.Ring z m n)] :
    let : Algebra G H := (Subalgebra.inclusion hGH).toRingHom.toAlgebra
    ∃ e : FactorCover.Ring z m n ≃ₐ[G] H,
      (e (FactorCover.B z m n) : U) = g (FactorCover.B f m n) ∧
      (e (FactorCover.C z m n) : U) = g (FactorCover.C f m n) := by
  let : Algebra G H := (Subalgebra.inclusion hGH).toRingHom.toAlgebra
  let b := g (FactorCover.B f m n)
  let c := g (FactorCover.C f m n)
  have inc : (g.range : Set U) ⊆ H := hnew ▸ Algebra.subset_adjoin
  let x : H := ⟨b,inc ⟨_,rfl⟩⟩
  let y : H := ⟨c,inc ⟨_,rfl⟩⟩
  have hxy : x*y = algebraMap G H z := Subtype.ext (by
    change g _ * g _ = (z : U)
    rw [← map_mul, FactorCover.mul_coordinates, hz])
  have hsum : x^m+y^n=1 := Subtype.ext (by
    change g _ ^m + g _ ^n = 1
    rw [← map_pow, ← map_pow, ← map_add, FactorCover.add_powers, map_one])
  let φ := FactorCover.lift z m n x y hxy hsum
  let ψ := H.val.toRingHom.comp φ.toRingHom
  have hb : ψ (FactorCover.B z m n) = b := congrArg Subtype.val (FactorCover.lift_B ..)
  have hc : ψ (FactorCover.C z m n) = c := congrArg Subtype.val (FactorCover.lift_C ..)
  have hacts (a : G) : ψ (algebraMap G _ a) = a.val :=
    congrArg Subtype.val (φ.commutes a)
  have := FactorCover.finite z m n hm hn
  have hinj := MixedEmbeddedStage.injective_of_comp (algebraMap G _) (algebraMap_isIntegral_iff.mpr inferInstance)
    ψ (show Function.Injective (ψ.comp (algebraMap G _)) from fun a a' h =>
      Subtype.ext ((hacts a).symm.trans (h.trans (hacts a'))))
  have hg : g.range ≤ ψ.range := range_le_of_coordinates f m n g ψ.range
    (fun a => ⟨_,hacts ⟨_,hold a⟩⟩) ⟨_,hb⟩ ⟨_,hc⟩
  let T : Subalgebra Ω U := { ψ.range.toSubsemiring with
    algebraMap_mem' := fun d => ⟨_,hacts (algebraMap Ω G d)⟩ }
  have hT : H ≤ T := hnew ▸ Algebra.adjoin_le hg
  have hsur (a : H) : ∃ t, φ t = a := by
    obtain ⟨t,ht⟩ := hT a.property
    exact ⟨t,Subtype.ext ht⟩
  let e := AlgEquiv.ofBijective φ ⟨fun a a' h => hinj (congrArg Subtype.val h),hsur⟩
  exact ⟨e,hb,hc⟩

end Image

section Constants

variable {k Ω K U : Type*} [Field k] [Field Ω] [Field K] [Field U]
    [Algebra k Ω] [Algebra k K] [Algebra k U] [Algebra Ω U] [Algebra K U]
    [IsScalarTower k Ω U] [IsScalarTower k K U] [Algebra.IsSeparable k Ω]

include k in
/-- A nonpower of the old function field remains a nonpower after
adjoining separable algebraic constants inside the common field. -/
theorem nonpower_geometric_adjoin (p : ℕ) [ExpChar K p] (s : Set U)
    (hs : s ⊆ Set.range (algebraMap K U)) (f : K) (hf : ∀ b : K, b^p ≠ f)
    (x : Algebra.adjoin Ω s) : (x : U)^p ≠ algebraMap K U f := by
  intro he
  let j := IsScalarTower.toAlgHom k Ω U
  have hconst (c : Ω) : algebraMap Ω U c ∈ separableClosure K U :=
    mem_separableClosure_iff.mpr (IsSeparable.tower_top K (IsSeparable.map j j.injective
      (Algebra.IsSeparable.isSeparable k c)))
  let T : Subalgebra Ω U := { (separableClosure K U).toSubfield.toSubring.toSubsemiring with
    algebraMap_mem' := hconst }
  have hT : Algebra.adjoin Ω s ≤ T := Algebra.adjoin_le (fun a ha => by
    obtain ⟨b,rfl⟩ := hs ha
    exact (separableClosure K U).algebraMap_mem b)
  have hsep := mem_separableClosure_iff.mp (hT x.property : (x : U) ∈ separableClosure K U)
  have hp := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable K U hsep p
  have hbot : IntermediateField.adjoin K ({(x : U)} : Set U) ≤ ⊥ := by
    rw [hp, he, IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_bot.mpr ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp (hbot (IntermediateField.mem_adjoin_simple_self K _))
  exact hf b ((algebraMap K U).injective ((map_pow _ _ _).trans ((congrArg (fun t : U => t^p) hb).trans he)))

end Constants

end HereditaryAtomicity.PrimeCounterexample.MixedBalanced

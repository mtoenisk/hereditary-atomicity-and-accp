import HereditaryAtomicity.PrimeCounterexample.MixedCommonImage
import HereditaryAtomicity.PrimeCounterexample.MixedRealizedBoundary

/-!
# The actual ordinary common image over the old geometric ring

The old-ring linearity of the comparison transports the signed basis and
the degree of the intrinsic extension to the literal new affine subring.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonImage

open scoped Polynomial WithZero TensorProduct
open MixedOrdinarySuccessor OrdinaryPresentation IsDedekindDomain

/-- Identify the actual new subring over its entire old ring after any chosen
constant extension, including the final algebraic constant union. -/
theorem ordinary_equiv_of_arithmeticStep (Ω : Type) [Field Ω] {U : Type} [Field U] [Algebra Ω U]
    {ι : Type} [Fintype ι] (A R : Subring U) (C : Set U)
    (hc : C ⊆ Set.range (algebraMap Ω U)) (D : Data (Stage Ω A) ι) (c : Fin 4 → Ω) (x y : U)
    (hR : R = Subring.closure (((A : Set U) ∪ C) ∪ {x,y}))
    [Algebra (Stage Ω A) (Stage Ω R)]
    (hmap : ∀ a : Stage Ω A, (algebraMap (Stage Ω A) (Stage Ω R) a : U) = a)
    (S : D.ArithmeticStep c) (hxy : x*y = (D.e : U))
    (hrel : x^D.m+y^D.n+(D.tail c).aeval y = ((D.b^D.N : Stage Ω A) : U)) :
    ∃ E : D.Next c ≃ₐ[Stage Ω A] Stage Ω R,
      (E (endpoint D.e (D.b^D.N) (D.tail c) D.m D.n) : U) = x ∧
      (E (ratio D.e (D.b^D.N) (D.tail c) D.m D.n) : U) = y := by
  obtain ⟨f,hx,hy⟩ := S.realization x y hxy hrel
  have he : (Algebra.adjoin (Stage Ω A) ({x,y} : Set U)).restrictScalars Ω = Stage Ω R := by
    rw [hR]
    exact after_coordinates Ω A C _ hc
  let E := f.toRingEquiv.trans (Subalgebra.equivOfEq _ _ he).toRingEquiv
  let η : D.Next c ≃ₐ[Stage Ω A] Stage Ω R := AlgEquiv.ofRingEquiv (f := E) fun a =>
    Subtype.ext ((congrArg Subtype.val (f.commutes a)).trans (hmap a).symm)
  exact ⟨η,hx,hy⟩

/-- Reinterpret the same two-generator geometric comparison over the
whole old geometric ring, with the inherited ambient inclusion. -/
theorem ordinary_equiv_over_old (Ω : Type) [Field Ω] {U : Type} [Field U] [Algebra Ω U]
    {ι K V : Type} [Fintype ι] (A R : Subring U) (C : Set U)
    (hc : C ⊆ Set.range (algebraMap Ω U)) (D : Data (Stage Ω A) ι) (c : Fin 4 → Ω) (x y : U)
    (hR : R = Subring.closure (((A : Set U) ∪ C) ∪ {x,y}))
    [Algebra (Stage Ω A) (Stage Ω R)]
    (hmap : ∀ a : Stage Ω A, (algebraMap (Stage Ω A) (Stage Ω R) a : U) = a)
    [Field K] [Algebra (Stage Ω A) K] [CommRing V] [IsDedekindDomain V]
    [Algebra V K] [IsFractionRing V K] (v : HeightOneSpectrum V)
    (hS : D.NormalStep (K := K) v c) (hxy : x*y = (D.e : U))
    (hrel : x^D.m+y^D.n+(D.tail c).aeval y = ((D.b^D.N : Stage Ω A) : U)) :
    ∃ E : D.Next c ≃ₐ[Stage Ω A] Stage Ω R,
      (E (endpoint D.e (D.b^D.N) (D.tail c) D.m D.n) : U) = x ∧
      (E (ratio D.e (D.b^D.N) (D.tail c) D.m D.n) : U) = y := by
  let S : D.ArithmeticStep c := ⟨hS.domain,hS.normal,hS.finite,hS.free,hS.rank⟩
  exact ordinary_equiv_of_arithmeticStep Ω A R C hc D c x y hR hmap S hxy hrel

attribute [local instance] FractionRing.liftAlgebra in
/-- In any old-ring-linear realization of the normalized ordinary ring
the signed basis has the selected rank. The actual fraction fields form
the corresponding separable extension of that same degree. -/
theorem ordinary_fraction_data {p : ℕ} (hp : p.Prime)
    {A B k ι K V : Type*} [CommRing A] [IsDomain A] [Field k] [Algebra k A] [Fintype ι]
    [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B] [CharP (FractionRing A) p]
    [Field K] [Algebra A K] [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]
    (D : Data A ι) (v : HeightOneSpectrum V) (c : Fin 4 → k) (hS : D.NormalStep (K := K) v c)
    (ha : D.Admissible p) (η : D.Next c ≃ₐ[A] B) :
    Module.Finite A B ∧ Module.Free A B ∧ Module.finrank A B = D.m+D.n ∧
      Module.finrank (FractionRing A) (FractionRing B) = D.m+D.n ∧
      Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
  let := hS.finite
  let := hS.free
  have hf : Module.Finite A B := Module.Finite.equiv η.toLinearEquiv
  have hr : Module.finrank A B = D.m+D.n := η.toLinearEquiv.finrank_eq.symm.trans hS.rank
  exact ⟨hf,Module.Free.of_equiv η.toLinearEquiv,hr,
    Data.fraction_separable_and_degree (A := A) (B := B) hp hr ha.prime ha.ne_char⟩

end HereditaryAtomicity.PrimeCounterexample.MixedCommonImage

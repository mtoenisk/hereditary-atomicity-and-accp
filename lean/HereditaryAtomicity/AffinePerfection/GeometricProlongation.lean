import HereditaryAtomicity.AffinePerfection.ExtensionOrder
import HereditaryAtomicity.AffinePerfection.FrobeniusFinite
import Mathlib.RingTheory.RingHom.EssFiniteType

/-!
# Finite prolongations of essentially finite-type discrete valuation rings

A finite field extension can be inseparable. Its integral closure embeds,
by a bounded Frobenius power, into the finite integral closure in the
separable subextension. Finiteness of Frobenius on the base controls the
change in scalar action. Localizing at the center gives the upstairs mark.
-/

namespace HereditaryAtomicity.AffinePerfection

private theorem finite_of_injective_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [IsNoetherianRing A] (f : A →+* B) (g : B →+* C) (hg : Function.Injective g)
    (hc : (g.comp f).Finite) : f.Finite := by
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  have : Module.Finite A C := hc
  let G : B →ₗ[A] C :=
    { g.toAddMonoidHom with
      map_smul' := fun a x => by change g (f a * x) = g (f a) * g x; exact map_mul g _ _ }
  exact Module.Finite.of_injective G hg

private theorem finite_iterateFrobenius_of_range {R : Type*} [CommRing R]
    (p : ℕ) [ExpChar R p] (h : Module.Finite (frobenius R p).range R) (n : ℕ) :
    (iterateFrobenius R p n).Finite := by
  have incl : (frobenius R p).range.subtype.Finite := RingHom.finite_algebraMap.mpr h
  have hF : (frobenius R p).Finite :=
    incl.comp (RingHom.Finite.of_surjective _ (frobenius R p).rangeRestrict_surjective)
  induction n with
  | zero => simpa using RingHom.Finite.id R
  | succ n ih =>
    rw [iterateFrobenius_add, iterateFrobenius_one]
    exact ih.comp hF

/-- Normal Noetherian F-finite domains have finite integral closure in every
finite extension of their fraction field in positive characteristic. -/
theorem finite_integralClosure_of_finite_frobenius
    {A K L : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra A L] [IsScalarTower A K L] (p : ℕ) [Fact p.Prime] [CharP A p] [CharP K p]
    (hf : Module.Finite (frobenius A p).range A) :
    Module.Finite A (integralClosure A L) := by
  let S := separableClosure K L
  let : Algebra A S := ((algebraMap K S).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K S := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply K S L]
    rfl
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  let n := IsPurelyInseparable.exponent S L
  let h : L →+* S := IsPurelyInseparable.iterateFrobenius S L p (n := n) le_rfl
  let g : integralClosure A L →+* integralClosure A S :=
    (h.comp (integralClosure A L).val.toRingHom).codRestrict _ fun x => by
      apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom A S L) (algebraMap S L).injective).mp
      change IsIntegral A (algebraMap S L (h (x : L)))
      rw [IsPurelyInseparable.algebraMap_iterateFrobenius]
      exact x.property.pow _
  have hg : Function.Injective g := fun x y e =>
    Subtype.ext (h.injective (congrArg Subtype.val e))
  let c := algebraMap A (integralClosure A S)
  have hc : c.Finite := RingHom.finite_algebraMap.mpr (IsIntegralClosure.finite A K S _)
  have eq : g.comp (algebraMap A (integralClosure A L)) = c.comp (iterateFrobenius A p n) := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    change h (algebraMap A L a) = algebraMap A S (a ^ p ^ n)
    rw [IsScalarTower.algebraMap_apply A S L, IsPurelyInseparable.iterateFrobenius_algebraMap,
      map_pow]
  apply RingHom.finite_algebraMap.mp
  apply finite_of_injective_comp _ g hg
  rw [eq]
  exact hc.comp (finite_iterateFrobenius_of_range p hf n)

open HereditaryAtomicity.ValuationAlgebra

/-- In positive characteristic a finite prolongation of a geometric DVR is
essentially of finite type over the same perfect constant field. -/
theorem essFiniteType_of_finite_prolongation
    (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra k K] [Algebra k L] [IsScalarTower k K L]
    (V : ValuationSubring K) [IsDiscreteValuationRing V] [Algebra k V]
    [IsScalarTower k V K] [Algebra.EssFiniteType k V]
    (W : ValuationSubring L) [Algebra k W] [IsScalarTower k W L]
    (hW : W.comap (algebraMap K L) = V) : Algebra.EssFiniteType k W := by
  let : Algebra V L := ((algebraMap K L).comp V.subtype).toAlgebra
  let : IsScalarTower V K L := IsScalarTower.of_algebraMap_eq' rfl
  have : CharP V p := charP_of_injective_algebraMap (algebraMap k V).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let C := integralClosure V L
  have : Module.Finite V C := finite_integralClosure_of_finite_frobenius (K := K) p
    (finite_over_frobenius_range k V p)
  let g := integralClosureToProlongation V W hW
  let := g.toAlgebra
  have : IsLocalization (prolongationCenter V W hW).primeCompl W :=
    isLocalization_integralClosure_prolongation V W hW
  have hloc : g.EssFiniteType := RingHom.essFiniteType_algebraMap.mpr
    (Algebra.EssFiniteType.of_isLocalization W (prolongationCenter V W hW).primeCompl)
  have hfin : (algebraMap V C).EssFiniteType := RingHom.essFiniteType_algebraMap.mpr inferInstance
  have hb : (algebraMap k V).EssFiniteType := RingHom.essFiniteType_algebraMap.mpr inferInstance
  apply RingHom.essFiniteType_algebraMap.mp
  convert (hb.comp hfin).comp hloc using 1
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change algebraMap W L (algebraMap k W x) = algebraMap K L (algebraMap V K (algebraMap k V x))
  rw [← IsScalarTower.algebraMap_apply k W L, ← IsScalarTower.algebraMap_apply k V K,
    ← IsScalarTower.algebraMap_apply k K L]

end HereditaryAtomicity.AffinePerfection

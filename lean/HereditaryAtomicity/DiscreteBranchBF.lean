import HereditaryAtomicity.DiscreteDetectors
import Factorization.Transport
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Bounded factorization from a discrete dominating branch -/

namespace HereditaryAtomicity

universe u v

/-- A unit-reflecting embedding into a DVR bounds all intrinsic nonunit
factorizations by the actual discrete order of the image. -/
theorem factorization_card_le_discreteOrder_map
    {R : Type u} [CommRing R] [IsDomain R]
    {V : Type v} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (f : R →+* V) (hf : Function.Injective f)
    (hu : ∀ x : R, IsUnit (f x) → IsUnit x)
    {x : R} (hx : x ≠ 0) (s : Multiset R)
    (hs : ∀ a ∈ s, ¬ IsUnit a) (hp : Associated s.prod x) :
    s.card ≤ discreteOrder (f x) := by
  have hx' : f x ≠ 0 := fun h => hx (hf (h.trans f.map_zero.symm))
  have hs' : ∀ a ∈ s.map f, ¬ IsUnit a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    exact fun h => hs b hb (hu b h)
  have hp' : Associated (s.map f).prod (f x) := by
    rw [← map_multiset_prod]
    exact hp.map f
  simpa only [Multiset.card_map] using
    factorization_card_le_discreteOrder hx' (s.map f) hs' hp'

/-- A local injective map into a DVR gives bounded factorization in the source.
Locality means reflection of units; no finiteness of the ambient extension is
required. -/
theorem isBFDomain_of_injective_local_dvr
    {R : Type u} [CommRing R] [IsDomain R]
    {V : Type v} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (f : R →+* V) (hf : Function.Injective f) [IsLocalHom f] :
    Factorization.IsBFDomain R := by
  intro x hx
  exact ⟨discreteOrder (f x), fun s hs hp =>
    factorization_card_le_discreteOrder_map f hf
      (fun a => isUnit_of_map_unit f a) hx s hs hp⟩

/-- Every discrete maximal branch of an integral extension of a local domain
supplies a quantitative BF bound on the original domain. -/
theorem isBFDomain_of_discrete_integral_branch
    (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    {B : Type v} [CommRing B] [IsDomain B] [Algebra R B] [Algebra.IsIntegral R B]
    (hinj : Function.Injective (algebraMap R B))
    (P : Ideal B) [P.IsMaximal] [IsDiscreteValuationRing (Localization.AtPrime P)] :
    Factorization.IsBFDomain R := by
  let f : R →+* Localization.AtPrime P :=
    (algebraMap B (Localization.AtPrime P)).comp (algebraMap R B)
  have hf : Function.Injective f :=
    (IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors).comp hinj
  let : IsLocalHom f := ⟨by
    intro x hx
    by_contra hxu
    have hm : (P.under R) = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal inferInstance
    have hxp : algebraMap R B x ∈ P := by
      change x ∈ P.under R
      rw [hm]
      exact hxu
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P _).mp hx hxp⟩
  exact isBFDomain_of_injective_local_dvr f hf

end HereditaryAtomicity

import HereditaryAtomicity.PrimeCounterexample.NonnormalBlockStalk
import HereditaryAtomicity.PrimeCounterexample.CurveStagePoints
import HereditaryAtomicity.PrimeCounterexample.NonnormalPureNormalization
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Etale.Field

/-! # Noncritical block coordinates recover the marked stalk -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial OrdinaryPresentation
open scoped Polynomial TensorProduct

local instance pointKernelPrime {A Ω : Type*} [CommRing A] [Field Ω] (β : A →+* Ω) :
    (RingHom.ker β).IsPrime := RingHom.ker_isPrime β

/-- Testing a derivative at a marked point detects a nonzero cotangent
class even after localizing the affine order. -/
theorem not_mem_local_square_of_derivation {k A Ω : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [Field Ω] (β : A →+* Ω) (D : Derivation k A A) (u : A) (hu : β u=0) (hd : β (D u)≠0) :
    let q := RingHom.ker β
    algebraMap A (Localization.AtPrime q) u ∉ IsLocalRing.maximalIdeal (Localization.AtPrime q)^2 := by
  let q := RingHom.ker β
  let V := Localization.AtPrime q
  have square (b : A) (hb : b ∈ q^2) : β (D b)=0 := by
    rw [pow_two] at hb
    induction hb using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,show β x=0 from hx,
        show β y=0 from hy,zero_mul,add_zero]
    | add x _ y _ hx hy => simp only [map_add,hx,hy,add_zero]
  change algebraMap A V u ∉ IsLocalRing.maximalIdeal V^2
  intro h
  rw [← Localization.AtPrime.map_eq_maximalIdeal,← Ideal.map_pow] at h
  obtain ⟨s,hs,hsu⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl V _ _).mp h
  have hzero := square _ hsu
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hu,zero_mul,add_zero] at hzero
  exact (mul_ne_zero (show β s≠0 from hs) hd) hzero

/-- The residue of every geometric point is a separable algebraic field
extension of perfect constants, including points with a nontrivial residue
extension. -/
theorem formallySmooth_geometric_residue {k A : Type*} [Field k] [PerfectField k]
    [CommRing A] [Algebra k A] (α : A →ₐ[k] AlgebraicClosure k) :
    Algebra.FormallySmooth k (A ⧸ RingHom.ker α.toRingHom) := by
  let q := RingHom.ker α.toRingHom
  let : q.IsMaximal := by
    let := α.toRingHom.toAlgebra
    let : IsScalarTower k A (AlgebraicClosure k) := IsScalarTower.of_algebraMap_eq' α.comp_algebraMap.symm
    let := Algebra.IsIntegral.tower_top (S := A) (T := AlgebraicClosure k) k
    exact Algebra.ker_algebraMap_isMaximal_of_isIntegral A (AlgebraicClosure k)
  let : Field (A ⧸ q) := Ideal.Quotient.field q
  let : Algebra.IsAlgebraic k (A ⧸ q) :=
    Algebra.IsAlgebraic.of_injective (Ideal.kerLiftAlg α) (Ideal.kerLiftAlg_injective α)
  let := Algebra.FormallyEtale.of_isSeparable k (A ⧸ q)
  infer_instance

/-- A genuine simple zero on the normalized curve has nonzero differential.
The conormal map for the closed residue point is injective by formal
smoothness of its residue field over the constants. -/
theorem not_criticalAt_of_simple_residue_zero {k A : Type*} [Field k] [PerfectField k] [CommRing A]
    [Algebra k A] [Algebra.FormallySmooth k A] (β : A →ₐ[k] AlgebraicClosure k) (u : A)
    (hu : β u=0)
    (hs : u ∉ (RingHom.ker β.toRingHom)^2) : ¬ CriticalAt β u := by
  let q := RingHom.ker β.toRingHom
  let B := A ⧸ q
  let : Algebra.FormallySmooth k B := formallySmooth_geometric_residue β
  let I := RingHom.ker (algebraMap A B)
  have hI : I=q := Ideal.mk_ker
  have hmem : u ∈ I := hI ▸ (show u ∈ q from hu)
  let f := KaehlerDifferential.kerCotangentToTensor k A B
  have hinj : Function.Injective f :=
    (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff (R := k) (Ideal.Quotient.mk_surjective (I := q))).mpr
      inferInstance
  intro h
  have hc := (criticalAt_iff_criticalAtIdeal_ker β u).mp h
  have hz : f (I.toCotangent ⟨u,hmem⟩) = 0 := hc
  have hc₀ : I.toCotangent ⟨u,hmem⟩=0 := hinj (hz.trans f.map_zero.symm)
  apply hs
  change u ∈ q^2
  rw [← hI]
  exact (I.toCotangent_eq_zero _).mp hc₀

/-- In the discrete local normalization a uniformizer cannot belong to the
square of the global marked ideal. -/
theorem not_mem_square_of_prime_local_image {A : Type*} [CommRing A] [IsDomain A] (q : Ideal A) [q.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime q)] (u : A)
    (hu : Prime (algebraMap A (Localization.AtPrime q) u)) : u ∉ q^2 := by
  intro h
  let V := Localization.AtPrime q
  let v := algebraMap A V u
  have hv : v ∈ IsLocalRing.maximalIdeal V^2 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ h
  rw [hu.irreducible.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hv
  obtain ⟨c,hc⟩ := hv
  have he : v*1=v*(v*c) := by simpa [v,pow_two,mul_assoc] using hc
  exact hu.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c,(mul_left_cancel₀ hu.ne_zero he).symm⟩)

/-- The weighted pure generator has a noncritical jet on the actual
normalized root field. Its Frobenius image is a unit times the prescribed
old simple zero, whose cotangent class is nonzero. -/
theorem weighted_pure_slot_not_critical {k Ω : Type*} [Field k] [PerfectField k] [Field Ω]
    [Algebra k Ω] [Algebra k[X] Ω] [IsScalarTower k k[X] Ω]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p] [PerfectRing Ω p]
    (F : IntermediateField k Ω) (d : ℕ) (hc : ∀ c : k, c^(p^d)=c)
    [Algebra.FormallySmooth k (normalizedInField F)]
    (U : normalizedInField (F.comap (constantFixingFrobenius p d hc)))
    (w b : normalizedInField F) (hU : (U : Ω)^(p^d)=(b : Ω)*(w : Ω))
    (α : normalizedInField F →ₐ[k] AlgebraicClosure k)
    (hz : α w=0) (hb : α b≠0) (hs : w ∉ (RingHom.ker α.toRingHom)^2) :
    ¬ CriticalAt (α.comp (pureNormalizationFrobeniusEquiv p F d hc).toAlgHom) U := by
  let e := pureNormalizationFrobeniusEquiv p F d hc
  have he : e U=b*w := Subtype.ext hU
  have hw := not_criticalAt_of_simple_residue_zero α w hz hs
  let := α.toRingHom.toAlgebra
  obtain ⟨D,hD⟩ := (noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) w).mp hw
  have hprod : ¬ CriticalAt α (b*w) := by
    apply (noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) (b*w)).mpr
    refine ⟨D,?_⟩
    change α (D (b*w))≠0
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hz,zero_mul,add_zero]
    exact mul_ne_zero hb hD
  have H := CurveSchedule.noncritical_transfer e.symm α (b*w) hprod
  rwa [← he,e.symm_apply_apply] at H

/-- The minimal polynomial of the closed residue value, evaluated at a
noncritical block, is a uniformizer in the normalized curve. -/
theorem residue_minpoly_uniformizer {k B : Type*} [Field k] [PerfectField k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FormallySmooth k B] (β : B →ₐ[k] AlgebraicClosure k) (h : B)
    [IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker β.toRingHom))] (hc : ¬ CriticalAt β h) :
    Prime (algebraMap B (Localization.AtPrime (RingHom.ker β.toRingHom))
      (aeval h (minpoly k (β h)))) := by
  let q := RingHom.ker β.toRingHom
  let V := Localization.AtPrime q
  let μ := minpoly k (β h)
  let u := aeval h μ
  let := β.toRingHom.toAlgebra
  obtain ⟨D,hD⟩ := (noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) h).mp hc
  have hμ : (aeval (β h)) μ=0 := minpoly.aeval _ _
  have hu : β u=0 := by simpa only [u,aeval_algHom_apply] using hμ
  have hsep : μ.Separable := Algebra.IsSeparable.isSeparable k (β h)
  have hd : β (D u)≠0 := by
    rw [show u=aeval h μ from rfl,Derivation.comp_aeval_eq,smul_eq_mul,map_mul,← aeval_algHom_apply]
    exact mul_ne_zero (hsep.aeval_derivative_ne_zero hμ) hD
  have hs := not_mem_local_square_of_derivation β.toRingHom D u hu hd
  have huV : algebraMap B V u ∈ IsLocalRing.maximalIdeal V :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff V q u).mpr hu
  apply irreducible_iff_prime.mp
  refine ⟨huV,fun a b hab => ?_⟩
  by_contra! ⟨ha : a ∈ IsLocalRing.maximalIdeal V,hb : b ∈ IsLocalRing.maximalIdeal V⟩
  exact hs (by rw [hab,pow_two]; exact Ideal.mul_mem_mul ha hb)

/-- The actual polynomial block coordinate is unramified at its
noncritical finite closed point. The two prime residue fields are finite,
and the minimal-polynomial uniformizer generates the local maximal ideal. -/
theorem isUnramifiedAt_closed_block_of_noncritical {k B : Type*} [Field k] [PerfectField k]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FormallySmooth k B] [Algebra k[X] B]
    [Algebra.FiniteType k[X] B] (β : B →ₐ[k] AlgebraicClosure k) (h : B)
    (hcoord : algebraMap k[X] B=(aeval h).toRingHom)
    [Finite (B ⧸ RingHom.ker β.toRingHom)]
    [IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker β.toRingHom))]
    (hc : ¬ CriticalAt β h) : Algebra.IsUnramifiedAt k[X] (RingHom.ker β.toRingHom) := by
  let q := RingHom.ker β.toRingHom
  let P := q.under k[X]
  let V := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver P q
  let : Finite P.ResidueField := Finite.of_injective (algebraMap P.ResidueField q.ResidueField)
    (algebraMap P.ResidueField q.ResidueField).injective
  let μ := minpoly k (β h)
  have hμ : μ ∈ P := by
    change β (algebraMap k[X] B μ)=0
    rw [hcoord]
    exact (aeval_algHom_apply β h μ).symm.trans (minpoly.aeval _ _)
  have hprime := residue_minpoly_uniformizer β h hc
  apply (Algebra.isUnramifiedAt_iff_map_eq k[X] P q).mpr
  constructor
  · infer_instance
  · apply le_antisymm
    · rw [IsScalarTower.algebraMap_eq k[X] B V,← Ideal.map_map,← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr le_rfl)
    · rw [hprime.irreducible.maximalIdeal_eq,Ideal.span_singleton_le_iff_mem]
      convert Ideal.mem_map_of_mem (algebraMap k[X] V) hμ using 1
      rw [IsScalarTower.algebraMap_apply k[X] B V,hcoord]
      rfl

end HereditaryAtomicity.PrimeCounterexample

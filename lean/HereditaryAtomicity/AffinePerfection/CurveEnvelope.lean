import HereditaryAtomicity.AffinePerfection.RelativeAlgebraicClosure
import HereditaryAtomicity.CharP.FunctionField
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod

/-!
# A finite one-variable field containing ordinary powers of the source

Given a nonzero nonunit in a degree-one subring of a perfected function field,
one of its Frobenius powers is an ordinary transcendental coordinate. The
relative algebraic closure of the field of that coordinate is a finite
extension containing an ordinary Frobenius power of every source element.
The coefficient field of the ambient model need not be a subring of the source.
-/

noncomputable section
open scoped IntermediateField

namespace HereditaryAtomicity.AffinePerfection

/-- An element algebraic over the field of a single coordinate remains
algebraic after embedding in an overfield and enlarging the coefficient field
to any field containing the image of that coordinate. -/
private theorem algebraic_of_coordinate_mem
    {F K B Ω : Type*} [Field F] [Field K] [Field B] [Field Ω]
    [Algebra F K] [Algebra F B] [Algebra F Ω] [Algebra B Ω]
    (i : B →ₐ[F] Ω) (hi : i.toRingHom = algebraMap B Ω)
    (J : K →ₐ[F] Ω) (u x : K) (hu : J u ∈ (algebraMap B Ω).range)
    (hx : IsAlgebraic F⟮u⟯ x) : IsAlgebraic B (J x) := by
  have hle : F⟮u⟯ ≤ i.fieldRange.comap J := by
    apply IntermediateField.adjoin_simple_le_iff.mpr
    obtain ⟨b, hb⟩ := hu
    exact ⟨b, (RingHom.congr_fun hi b).trans hb⟩
  let g : F⟮u⟯ →+* i.fieldRange :=
    (J.toRingHom.comp F⟮u⟯.val.toRingHom).codRestrict i.fieldRange.toSubring
      (fun v => hle v.property)
  let f : F⟮u⟯ →+* B := i.equivFieldRange.symm.toRingHom.comp g
  apply hx.ringHom_of_comp_eq f J f.injective
  ext v
  change algebraMap B Ω (f v) = J v
  rw [← hi]
  exact congrArg Subtype.val (i.equivFieldRange.apply_symm_apply (g v))

local instance envelopePrimeAlgebra (R : Type*) [CommRing R] (p : ℕ) [CharP R p] :
    Algebra (ZMod p) R := ZMod.algebra R p

local instance envelopeFractionChar (R : Type*) [CommRing R] [IsDomain R] (p : ℕ)
    [CharP R p] : CharP (FractionRing R) p := IsFractionRing.charP_of_isFractionRing R p

private def primeAlgHom {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [CharP R p] [CharP S p] (f : R →+* S) : R →ₐ[ZMod p] S :=
  { f with
    commutes' := fun c => RingHom.congr_fun
      (Subsingleton.elim (f.comp (algebraMap (ZMod p) R)) (algebraMap (ZMod p) S)) c }

/-- The field reduction for the degree-one curve. Each element can have its
own ordinary Frobenius level. -/
theorem exists_curveEnvelope (p : ℕ) [Fact p.Prime] (k E Ω : Type*)
    [Field k] [Field E] [Field Ω] [CharP k p] [Algebra k E] [Algebra E Ω]
    [Algebra.IsAlgebraic (ZMod p) k] [Algebra.EssFiniteType k E]
    {D : Type*} [CommRing D] [IsDomain D] [CharP D p]
    (j : D →+* Ω) (hj : Function.Injective j)
    (hD : ∀ x : D, ∃ m : ℕ, ∃ y : E, algebraMap E Ω y = j x ^ p ^ m)
    (htr : Algebra.trdeg (ZMod p) (FractionRing D) = 1)
    (a : D) (ha : a ≠ 0) (hau : ¬ IsUnit a) :
    ∃ n : ℕ, ∃ t : E, algebraMap E Ω t = j a ^ p ^ n ∧ Transcendental k t ∧
      FiniteDimensional k⟮t⟯ (algebraicClosure k⟮t⟯ E) ∧
      ∀ x : D, ∃ m : ℕ, ∃ y : algebraicClosure k⟮t⟯ E,
        algebraMap E Ω (y : E) = j x ^ p ^ m := by
  let : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  let : CharP Ω p := charP_of_injective_algebraMap (algebraMap E Ω).injective p
  let : IsScalarTower (ZMod p) k E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨n, t, ht⟩ := hD a
  let K := FractionRing D
  let J := primeAlgHom (p := p) (IsFractionRing.lift (K := K) hj)
  let u : K := algebraMap D K (a ^ p ^ n)
  have hu : J u = algebraMap E Ω t := by
    change IsFractionRing.lift (K := K) hj (algebraMap D K _) = _
    rw [IsFractionRing.lift_algebraMap, map_pow, ht]
  have hatr : Transcendental (ZMod p) a := fun h => hau (h.isIntegral.isUnit ha)
  have huD := hatr.pow (pow_pos (Fact.out : p.Prime).pos n)
  have huK : Transcendental (ZMod p) u := fun h =>
    huD ((isAlgebraic_algHom_iff (primeAlgHom (p := p) (algebraMap D K))
      (IsFractionRing.injective D K)).mp h)
  have htprime : Transcendental (ZMod p) t := by
    intro h
    have hh := h.algHom (primeAlgHom (p := p) (algebraMap E Ω))
    change IsAlgebraic (ZMod p) (algebraMap E Ω t) at hh
    rw [← hu] at hh
    exact huK ((isAlgebraic_algHom_iff J J.injective).mp hh)
  let B := k⟮t⟯
  let : Algebra.EssFiniteType B E := Algebra.EssFiniteType.of_comp k B E
  refine ⟨n, t, ht, htprime.extendScalars k, finiteDimensional_algebraicClosure B E, ?_⟩
  have hK := CharP.FunctionField.isAlgebraic_adjoin_of_trdeg_one (ZMod p) K htr u huK
  let : Algebra B Ω := ((algebraMap E Ω).comp B.val.toRingHom).toAlgebra
  have huB : J u ∈ (algebraMap B Ω).range := ⟨⟨t, IntermediateField.mem_adjoin_simple_self k t⟩, hu.symm⟩
  intro x
  obtain ⟨m, y, hy⟩ := hD x
  have hx := algebraic_of_coordinate_mem (primeAlgHom (p := p) (algebraMap B Ω)) rfl J u (algebraMap D K (x ^ p ^ m)) huB
    (Algebra.IsAlgebraic.isAlgebraic _)
  change IsAlgebraic B (IsFractionRing.lift (K := K) hj (algebraMap D K _)) at hx
  rw [IsFractionRing.lift_algebraMap, map_pow, ← hy] at hx
  have hyB : IsAlgebraic B y := hx.of_ringHom_of_comp_eq (RingHom.id B) (algebraMap E Ω)
    Function.surjective_id (algebraMap E Ω).injective rfl
  exact ⟨m, ⟨y, mem_algebraicClosure_iff.mpr hyB⟩, hy⟩

end HereditaryAtomicity.AffinePerfection

import HereditaryAtomicity.PrimeCounterexample.MixedInfinityNorm
import HereditaryAtomicity.PrimeCounterexample.MixedNormality
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Quotient

/-! # Polynomial seeds over the growing fields of constants

All coefficient stages use the same independent coordinates in an algebraic closure of the
rational function field over the ambient constants. The hyperplane valuation is preserved
under each change of constants. The fibre at any constant is the entire transverse space.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedGeometricSeed

open AffinePerfection
open scoped WithZero

variable (ι : Type*) {k l : Type*} [Field k] [Field l]

/-- The chosen common overfield for finite covers of the polynomial stages. -/
abbrev Ambient (Ω : Type*) [Field Ω] := AlgebraicClosure (FractionRing (MvPolynomial ι Ω))

/-- Embed each polynomial stage by changing its coefficients inside the fixed coordinate ring. -/
def seedMap {Ω : Type*} [Field Ω] (c : k →+* Ω) : MvPolynomial ι k →+* Ambient ι Ω :=
  (algebraMap _ (Ambient ι Ω)).comp
    ((algebraMap _ (FractionRing (MvPolynomial ι Ω))).comp (MvPolynomial.map c))

theorem seedMap_injective {Ω : Type*} [Field Ω] (c : k →+* Ω) :
    Function.Injective (seedMap ι c) :=
  (algebraMap (FractionRing (MvPolynomial ι Ω)) (Ambient ι Ω)).injective.comp
    ((IsFractionRing.injective (MvPolynomial ι Ω) (FractionRing (MvPolynomial ι Ω))).comp
      (MvPolynomial.map_injective c c.injective))

/-- Identify the literal stage subring of the common overfield with its polynomial model. -/
def seedEquiv {Ω : Type*} [Field Ω] (c : k →+* Ω) :
    MvPolynomial ι k ≃+* (seedMap ι c).range :=
  RingEquiv.ofBijective (seedMap ι c).rangeRestrict ⟨fun _ _ h => seedMap_injective ι c (congrArg Subtype.val h),
    (seedMap ι c).rangeRestrict_surjective⟩

/-- The boundary valuation on the fraction field of the actual subring in the common overfield. -/
def embeddedInfinity {Ω : Type*} [Field Ω] (c : k →+* Ω) :
    Valuation (FractionRing (seedMap ι c).range) ℤᵐ⁰ :=
  (degreeInfinity ι k (K := FractionRing (MvPolynomial ι k))).comap
    (IsFractionRing.ringEquivOfRingEquiv (seedEquiv ι c).symm).toRingHom

/-- Computing on an actual stage element recovers the given total-degree normalization. -/
theorem embeddedInfinity_polynomial {Ω : Type*} [Field Ω] (c : k →+* Ω)
    (f : MvPolynomial ι k) (hf : f ≠ 0) :
    embeddedInfinity ι c (algebraMap _ _ (seedEquiv ι c f)) = WithZero.exp (f.totalDegree : ℤ) := by
  change degreeInfinity ι k ((IsFractionRing.ringEquivOfRingEquiv (K := FractionRing _)
    (L := FractionRing (MvPolynomial ι k)) (seedEquiv ι c).symm)
    (algebraMap _ _ (seedEquiv ι c f))) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, RingEquiv.symm_apply_apply, degreeInfinity,
    Valuation.extendToLocalization_apply_map_apply, polynomialDegreeValuation_apply_of_ne_zero _ _ hf]

/-- Horizontal maps agree on arbitrary polynomials, including all protected tags. -/
theorem seedMap_change {Ω : Type*} [Field Ω] (c : k →+* l) (d : l →+* Ω)
    (f : MvPolynomial ι k) : seedMap ι d (MvPolynomial.map c f) = seedMap ι (d.comp c) f := by
  simp only [seedMap, RingHom.comp_apply, MvPolynomial.map_map]

theorem seedRange_mono {Ω : Type*} [Field Ω] (c : k →+* l) (d : l →+* Ω) :
    (seedMap ι (d.comp c)).range ≤ (seedMap ι d).range := by
  rintro _ ⟨f, rfl⟩
  exact ⟨_, seedMap_change ι c d f⟩

/-- Embed all the coefficient fields of a schedule in one field and obtain nested subrings. -/
def rings {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (C : ℕ →o IntermediateField k Ω) :
    ℕ →o Subring (Ambient ι Ω) where
  toFun n := (seedMap ι (C n).val.toRingHom).range
  monotone' _i j h := seedRange_mono ι (IntermediateField.inclusion (C.monotone h)).toRingHom
    (C j).val.toRingHom

/-- The union over growing arithmetic constants is exactly the polynomial seed over their
union, inside the same chosen overfield. -/
theorem iSup_rings {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (C : ℕ →o IntermediateField k Ω) :
    (⨆ n, rings ι C n) = (seedMap ι (⨆ n, C n).val.toRingHom).range := by
  let E : IntermediateField k Ω := ⨆ n, C n
  let S := ⨆ n, rings ι C n
  apply le_antisymm
  · apply iSup_le
    intro n
    exact seedRange_mono ι (IntermediateField.inclusion (le_iSup C n)).toRingHom E.val.toRingHom
  · rintro _ ⟨f, rfl⟩
    change seedMap ι E.val.toRingHom f ∈ S
    induction f using MvPolynomial.induction_on with
    | C a =>
      have ha : (a : Ω) ∈ ⋃ n, (C n : Set Ω) := by
        rw [← IntermediateField.coe_iSup_of_directed C.monotone.directed_le]
        exact a.property
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
      apply le_iSup (rings ι C) n
      exact ⟨MvPolynomial.C (⟨a, hn⟩ : C n), by simp [seedMap]⟩
    | add f g hf hg => simpa only [map_add] using S.add_mem hf hg
    | mul_X f j hf =>
      rw [map_mul]
      apply S.mul_mem hf
      apply le_iSup (rings ι C) 0
      exact ⟨MvPolynomial.X j, by simp [seedMap]⟩

/-- The total-degree boundary size is unchanged even by an infinite coefficient extension. -/
theorem totalDegree_change (c : k →+* l) (f : MvPolynomial ι k) :
    (MvPolynomial.map c f).totalDegree = f.totalDegree := by
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective f c.injective]

/-- The induced embedding of the rational function fields. -/
def fractionChange (c : k →+* l) :
    FractionRing (MvPolynomial ι k) →+* FractionRing (MvPolynomial ι l) :=
  IsFractionRing.lift (g := (algebraMap _ (FractionRing (MvPolynomial ι l))).comp
    (MvPolynomial.map c)) ((IsFractionRing.injective (MvPolynomial ι l) (FractionRing (MvPolynomial ι l))).comp
      (MvPolynomial.map_injective c c.injective))

/-- Constant extensions preserve the normalized infinity valuation on all rational functions,
including functions with both numerator and denominator of positive degree. -/
theorem degreeInfinity_change (c : k →+* l) (x : FractionRing (MvPolynomial ι k)) :
    degreeInfinity ι l (fractionChange ι c x) = degreeInfinity ι k x := by
  have h (f : MvPolynomial ι k) :
      polynomialDegreeValuation ι l (MvPolynomial.map c f) = polynomialDegreeValuation ι k f := by
    by_cases hf : f = 0
    · simp [hf]
    · rw [polynomialDegreeValuation_apply_of_ne_zero _ _
          ((map_ne_zero_iff _ (MvPolynomial.map_injective c c.injective)).mpr hf),
        polynomialDegreeValuation_apply_of_ne_zero _ _ hf, totalDegree_change]
  obtain ⟨f, g, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) x
  simp only [fractionChange, map_div₀, IsFractionRing.lift_algebraMap, RingHom.comp_apply,
    degreeInfinity, Valuation.extendToLocalization_apply_map_apply, h]

/-- The actual normalized adic order of the hyperplane acts as total degree on the seed. -/
theorem hyperplane_size [Nonempty ι] (f : MvPolynomial ι k) (hf : f ≠ 0) :
    let F := FractionRing (MvPolynomial ι k)
    let V := MixedInfinityNorm.BoundaryBase ι k (K := F)
    8 * ((IsDiscreteValuationRing.maximalIdeal V).valuation F (algebraMap _ F f)).log =
      8 * (f.totalDegree : ℤ) := by
  dsimp only
  rw [MixedInfinityNorm.boundary_valuation_eq_degreeInfinity, degreeInfinity,
    Valuation.extendToLocalization_apply_map_apply, polynomialDegreeValuation_apply_of_ne_zero ι k hf,
    WithZero.log_exp]

/-- Every translated coordinate starts with pole size eight. This includes both coloured
endpoints and each transverse coordinate. -/
theorem hyperplane_coordinate_size [Nonempty ι] (j : ι) (a : k) :
    let F := FractionRing (MvPolynomial ι k)
    let V := MixedInfinityNorm.BoundaryBase ι k (K := F)
    8 * ((IsDiscreteValuationRing.maximalIdeal V).valuation F
      (algebraMap _ F (MvPolynomial.X j - MvPolynomial.C a))).log = 8 := by
  have hd : (MvPolynomial.X j - MvPolynomial.C a).totalDegree = 1 := by
    rw [sub_eq_add_neg, ← map_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
    · exact MvPolynomial.totalDegree_X _
    · simp
  have hn : MvPolynomial.X j - MvPolynomial.C a ≠ 0 := fun h => by simp [h] at hd
  simpa [hd] using hyperplane_size ι _ hn

/-- Constants in the function field are precisely the ground field, after any choice of ground
field. Normality first places an algebraic function in the polynomial ring. -/
theorem full_constants {F : Type*} [Field F] [Algebra k F] [Algebra (MvPolynomial ι k) F]
    [IsFractionRing (MvPolynomial ι k) F] [IsScalarTower k (MvPolynomial ι k) F]
    (x : F) : IsAlgebraic k x ↔ x ∈ (algebraMap k F).range := by
  constructor
  · intro h
    obtain ⟨f, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (h.isIntegral.tower_top
      (A := MvPolynomial ι k))
    have hf : IsIntegral k f := (isIntegral_algHom_iff (IsScalarTower.toAlgHom k (MvPolynomial ι k) F)
      (IsFractionRing.injective (MvPolynomial ι k) F)).mp h.isIntegral
    by_cases hz : f = 0
    · simp [hz]
    obtain ⟨a, _, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (hf.isUnit hz)
    exact ⟨a, (IsScalarTower.algebraMap_apply k (MvPolynomial ι k) F a)⟩
  · rintro ⟨a, rfl⟩
    exact (isIntegral_algebraMap : IsIntegral k (algebraMap k F a)).isAlgebraic

section Fibre

variable (s : ℕ) (a : k)

abbrev Seed := MvPolynomial (Fin (s+1)) k
abbrev Transverse := MvPolynomial (Fin s) k

/-- Specialize the endpoint to a constant while retaining every transverse coordinate. -/
def fibre : Seed (k := k) s →+* Transverse (k := k) s :=
  (Polynomial.evalRingHom (MvPolynomial.C a)).comp (MvPolynomial.finSuccEquiv k s).toRingHom

@[simp] theorem fibre_endpoint : fibre s a (MvPolynomial.X 0) = MvPolynomial.C a := by
  simp [fibre, MvPolynomial.finSuccEquiv_X_zero]

@[simp] theorem fibre_transverse (j : Fin s) :
    fibre s a (MvPolynomial.X j.succ) = MvPolynomial.X j := by
  simp [fibre, MvPolynomial.finSuccEquiv_X_succ]

theorem fibre_surjective : Function.Surjective (fibre s a) := by
  intro y
  refine ⟨(MvPolynomial.finSuccEquiv k s).symm (Polynomial.C y), ?_⟩
  simp [fibre]

/-- The scheme-theoretic fibre has exactly the single equation z = a. -/
theorem fibre_ker : RingHom.ker (fibre s a) =
    Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a} := by
  let e := MvPolynomial.finSuccEquiv k s
  apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
  change Ideal.map e.toRingHom _ = Ideal.map e.toRingHom _
  rw [fibre, ← RingHom.comap_ker, Ideal.map_comap_of_surjective e.toRingHom e.surjective,
    Polynomial.ker_evalRingHom, Ideal.map_span, Set.image_singleton]
  dsimp only [e]
  simp [MvPolynomial.finSuccEquiv_apply, map_sub]

/-- In particular the fibres z=0 and z=1 are geometrically prime and reduced. -/
theorem fibre_prime :
    (Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a} : Ideal (Seed (k := k) s)).IsPrime :=
  fibre_ker s a ▸ RingHom.ker_isPrime _

/-- The full transverse polynomial algebra descends to the fibre, also after arbitrary
ground-field extension. -/
def fibreEquiv : (Seed (k := k) s ⧸ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a}) ≃+*
    Transverse (k := k) s :=
  (Ideal.quotEquivOfEq (fibre_ker s a).symm).trans
    (RingHom.quotientKerEquivOfSurjective (fibre_surjective s a))

end Fibre

end HereditaryAtomicity.PrimeCounterexample.MixedGeometricSeed

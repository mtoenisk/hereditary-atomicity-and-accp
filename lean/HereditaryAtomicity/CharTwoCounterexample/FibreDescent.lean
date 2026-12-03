import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Nakayama

/-!
# Descent from the exceptional fibres of a weighted block

At an exceptional maximal ideal in the curve-recovery construction a later block gives a finite algebra
whose residue fibre consists of one reduced rational point. Nakayama supplies
one denominator regular at that ideal for the entire finite algebra. The
denominators at distinct exceptional points may come from different subrings.
-/

namespace HereditaryAtomicity.CharTwoCounterexample

open scoped Pointwise

/-- A fibre ideal supported at a single maximal ideal of a curve is that
maximal ideal if one of its functions has nonzero cotangent class there. -/
theorem eq_maximal_of_single_point_tangent {B : Type*} [CommRing B] [IsDomain B]
    (I q : Ideal B) [q.IsMaximal] [IsDiscreteValuationRing (Localization.AtPrime q)]
    (hIq : I ≤ q) (hpoint : ∀ p : Ideal B, p.IsMaximal → I ≤ p → p = q)
    (u : B) (hu : u ∈ I)
    (htangent : algebraMap B (Localization.AtPrime q) u ∉
      IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2) : I = q := by
  let L := Localization.AtPrime q
  have hum : algebraMap B L u ∈ IsLocalRing.maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (hIq hu)
  have hirr : Irreducible (algebraMap B L u) := by
    refine ⟨hum, fun a b hab ↦ ?_⟩
    by_contra! ⟨ha : a ∈ IsLocalRing.maximalIdeal L, hb : b ∈ IsLocalRing.maximalIdeal L⟩
    apply htangent
    rw [hab, pow_two]
    exact Ideal.mul_mem_mul ha hb
  refine hIq.antisymm (Ideal.le_of_localization_maximal fun p hp ↦ ?_)
  by_cases hIp : I ≤ p
  · obtain rfl := hpoint p hp hIp
    rw [Localization.AtPrime.map_eq_maximalIdeal, hirr.maximalIdeal_eq]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hu)
  · simp [IsLocalization.AtPrime.map_eq_top_of_not_le _ hIp]

/-- The closed points of a finite algebra over algebraically closed constants
are detected by evaluations into those constants. -/
theorem subsingleton_maximalSpectrum_of_geometric_points (K A : Type*) [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Module.Finite K A]
    (h : Subsingleton (A →ₐ[K] K)) : Subsingleton (MaximalSpectrum A) := by
  classical
  let eval (M : MaximalSpectrum A) : (A ⧸ M.asIdeal) ≃ₐ[K] K := by
    letI := Ideal.Quotient.field M.asIdeal
    exact (AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ M.asIdeal))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  let f (M : MaximalSpectrum A) := (eval M).toAlgHom.comp (Ideal.Quotient.mkₐ K M.asIdeal)
  refine ⟨fun M N => MaximalSpectrum.ext ?_⟩
  ext x
  have hh : f M x = f N x := DFunLike.congr_fun (h.elim (f M) (f N)) x
  have hz (P : MaximalSpectrum A) : f P x = 0 ↔ x ∈ P.asIdeal := by
    change eval P ((Ideal.Quotient.mk P.asIdeal) x) = 0 ↔ _
    rw [map_eq_zero_iff _ (eval P).injective, Ideal.Quotient.eq_zero_iff_mem]
  rw [← hz M, ← hz N, hh]

private theorem scalars_bijective_of_single_point (K A : Type*) [Field K] [IsAlgClosed K]
    [CommRing A] [Nontrivial A] [Algebra K A] [Module.Finite K A] [IsReduced A]
    [Subsingleton (MaximalSpectrum A)] : Function.Bijective (algebraMap K A) := by
  have : IsArtinianRing A := .of_finite K A
  have : IsLocalRing A := IsLocalRing.of_singleton_maximalSpectrum
  have : IsDomain A := (IsArtinianRing.isField_of_isReduced_of_isLocalRing A).isDomain
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

open TensorProduct in
/-- A nonempty reduced geometric fibre with only one geometric point descends
to the residue field over the original constants. -/
theorem bijective_fiber_of_reduced_geometric_point {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] (p : Ideal R) [p.IsPrime] (K : Type*)
    [Field K] [Algebra p.ResidueField K] [IsAlgClosed K]
    [Nontrivial (K ⊗[p.ResidueField] p.Fiber A)] [IsReduced (K ⊗[p.ResidueField] p.Fiber A)]
    (h : Subsingleton ((K ⊗[p.ResidueField] p.Fiber A) →ₐ[K] K)) :
    Function.Bijective (algebraMap p.ResidueField (p.Fiber A)) := by
  have := subsingleton_maximalSpectrum_of_geometric_points K (K ⊗[p.ResidueField] p.Fiber A) h
  exact Module.FaithfullyFlat.bijective_of_tensorProduct
    (scalars_bijective_of_single_point K (K ⊗[p.ResidueField] p.Fiber A))

/-- Surjectivity of the scalar map onto the actual residue-field tensor fibre
at a maximal ideal gives representatives in the base for all residues. -/
theorem quotient_surjective_of_fiber (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (p : Ideal R) [p.IsMaximal]
    (hf : Function.Surjective (algebraMap p.ResidueField (p.Fiber A))) :
    Function.Surjective ((Ideal.Quotient.mk (p.map (algebraMap R A))).comp (algebraMap R A)) := by
  let e : (R ⧸ p) ≃ₐ[R] p.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom R (R ⧸ p) p.ResidueField)
      p.bijective_algebraMap_quotient_residueField
  let e' : (A ⧸ p.map (algebraMap R A)) ≃ₐ[R] p.Fiber A :=
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor A p).restrictScalars R).trans
      (Algebra.TensorProduct.congr e (AlgEquiv.refl (R := R) (A₁ := A)))
  intro x
  obtain ⟨r, hr⟩ := hf (e' x)
  obtain ⟨y, rfl⟩ := p.algebraMap_residueField_surjective r
  refine ⟨y, e'.injective ?_⟩
  change e' (algebraMap R _ y) = e' x
  rw [e'.commutes, IsScalarTower.algebraMap_apply R p.ResidueField (p.Fiber A)]
  exact hr

/-- If the quotient of a finite algebra by an extended ideal consists of
scalars, one scalar congruent to one modulo the ideal sends the whole algebra
back to the base. -/
theorem exists_denominator_of_surjective_quotient
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Module.Finite R A]
    (p : Ideal R)
    (h : Function.Surjective ((Ideal.Quotient.mk (p.map (algebraMap R A))).comp
      (algebraMap R A))) :
    ∃ d : R, d - 1 ∈ p ∧ ∀ a : A, ∃ r : R, algebraMap R A r = algebraMap R A d * a := by
  let N := LinearMap.range (Algebra.linearMap R A)
  have hcover : (⊤ : Submodule R A) ≤ N ⊔ p • (⊤ : Submodule R A) := by
    intro a _
    obtain ⟨r, hr⟩ := h (Ideal.Quotient.mk _ a)
    change Ideal.Quotient.mk _ (algebraMap R A r) = Ideal.Quotient.mk _ a at hr
    have hdiff := Ideal.Quotient.eq.mp hr.symm
    apply Submodule.mem_sup.mpr
    refine ⟨algebraMap R A r, ⟨r, rfl⟩, a - algebraMap R A r, ?_, by abel⟩
    rwa [Ideal.smul_top_eq_map]
  obtain ⟨d, hd, hdN⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := p) (N := N) (N' := (⊤ : Submodule R A)) Module.Finite.fg_top le_rfl hcover
  refine ⟨d, hd, fun a ↦ ?_⟩
  obtain ⟨r, hr⟩ := hdN (Submodule.smul_mem_pointwise_smul a d ⊤ Submodule.mem_top)
  exact ⟨r, by simpa only [Algebra.linearMap_apply, Algebra.smul_def] using hr⟩

/-- A scalar fibre at a maximal ideal gives a common denominator outside
that ideal for the entire finite algebra. -/
theorem exists_denominator_of_scalar_fiber {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] (p : Ideal R) [p.IsMaximal]
    (hf : Function.Surjective (algebraMap p.ResidueField (p.Fiber A))) :
    ∃ d : p.primeCompl, ∀ a : A, ∃ r : R, algebraMap R A r = algebraMap R A (d : R) * a := by
  obtain ⟨d, hd, hmul⟩ := exists_denominator_of_surjective_quotient p
    (quotient_surjective_of_fiber R A p hf)
  refine ⟨⟨d, fun h ↦ ?_⟩, hmul⟩
  exact (inferInstance : p.IsPrime).ne_top
    ((Ideal.eq_top_iff_one p).mpr (by simpa using p.sub_mem h hd))

/-- In the localized finite module every element comes from the localized
base if the fibre is generated by its scalar image. -/
theorem localized_scalar_range_eq_top {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] (p : Ideal R) [p.IsMaximal]
    (hf : Function.Surjective (algebraMap p.ResidueField (p.Fiber A))) :
    (LinearMap.range (Algebra.linearMap R A)).localized p.primeCompl = ⊤ := by
  obtain ⟨d, hd⟩ := exists_denominator_of_scalar_fiber p hf
  have hle : d • (⊤ : Submodule R A) ≤ LinearMap.range (Algebra.linearMap R A) := by
    rintro _ ⟨a, _, rfl⟩
    obtain ⟨r, hr⟩ := hd a
    refine ⟨r, ?_⟩
    change algebraMap R A r = (d : R) • a
    simpa only [Algebra.smul_def] using hr
  have hloc := Submodule.localized'_le_localized'_of_smul_le (Localization.AtPrime p)
    p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl A) d hle
  simpa only [Submodule.localized'_top, top_le_iff] using hloc

/-- The exceptional-point Nakayama step for actual subrings in one ambient
ring. Every element of the finite stage has a common denominator in the
four-block algebra, regular at the specified maximal ideal. -/
theorem exists_denominator_of_exceptional_fiber
    {U : Type*} [CommRing U] {S R : Subring U} (hRS : R ≤ S)
    (A : Subalgebra R U) [Module.Finite R A]
    (m : Ideal S) (p : Ideal R) (hp : p = m.comap (Subring.inclusion hRS)) [p.IsMaximal]
    (hf : Function.Surjective (algebraMap p.ResidueField (p.Fiber A))) :
    ∃ d : S, d ∉ m ∧ ∀ x ∈ A, (d : U) * x ∈ S := by
  obtain ⟨d, hmul⟩ := exists_denominator_of_scalar_fiber p hf
  refine ⟨Subring.inclusion hRS (d : R), ?_, ?_⟩
  · change (d : R) ∉ m.comap (Subring.inclusion hRS)
    exact hp ▸ d.property
  · intro x hx
    obtain ⟨r, hr⟩ := hmul ⟨x, hx⟩
    have hrU : (r : U) = ((d : R) : U) * x := congrArg Subtype.val hr
    exact hrU ▸ hRS r.property

/-- One denominator off the exceptional divisor and denominators regular at
all its maximal ideals suffice for membership in a submodule. -/
theorem mem_of_conductor_and_exceptional_denominators
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) (x : M) (g : R) (hg : g • x ∈ N)
    (h : ∀ p : Ideal R, p.IsMaximal → g ∈ p → ∃ d : R, d ∉ p ∧ d • x ∈ N) :
    x ∈ N := by
  by_contra hx
  have hproper : N.colon {x} ≠ ⊤ := by
    intro htop
    have hone : (1 : R) ∈ N.colon {x} := htop ▸ Submodule.mem_top
    exact hx (by simpa using Submodule.mem_colon_singleton.mp hone)
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hproper
  obtain ⟨d, hdp, hd⟩ := h p hp (hle (Submodule.mem_colon_singleton.mpr hg))
  exact hdp (hle (Submodule.mem_colon_singleton.mpr hd))

/-- The conductor can fail at arbitrarily many maximal ideals. Each may
choose its own smaller block algebra and finite stage with scalar fibre.
Every such stage is required to contain the element to be recovered. -/
theorem mem_of_conductor_and_scalar_fibers {U : Type*} [CommRing U]
    (S : Subring U) (x : U) (g : S) (hg : (g : U) * x ∈ S)
    (h : ∀ m : Ideal S, m.IsMaximal → g ∈ m →
      ∃ (R : Subring U) (hRS : R ≤ S) (A : Subalgebra R U), x ∈ A ∧ Module.Finite R A ∧
        ∃ hp : (m.comap (Subring.inclusion hRS)).IsMaximal,
          letI := hp
          let p := m.comap (Subring.inclusion hRS)
          Function.Surjective (algebraMap p.ResidueField (p.Fiber A))) :
    x ∈ S := by
  let N := LinearMap.range (Algebra.linearMap S U)
  have hN : ∀ y : U, y ∈ N ↔ y ∈ S := fun y ↦
    ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.property, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  apply (hN x).mp
  refine mem_of_conductor_and_exceptional_denominators N x g ((hN _).mpr hg) ?_
  intro m hm hgm
  obtain ⟨R, hRS, A, hx, hfin, hp, hf⟩ := h m hm hgm
  let := hfin
  let := hp
  obtain ⟨d, hd, hmul⟩ := exists_denominator_of_exceptional_fiber hRS A m _ rfl hf
  exact ⟨d, hd, (hN _).mpr (hmul x hx)⟩

end HereditaryAtomicity.CharTwoCounterexample

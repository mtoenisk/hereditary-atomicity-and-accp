import HereditaryAtomicity.AffinePerfection.BertiniFlat
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Spreading isomorphisms of affine generic fibres

For two finite-type algebras over a domain, a prescribed isomorphism over its
fraction field descends to a principal open. Generic flatness puts both models
inside their generic algebras. Inverting the denominators of the images of
finitely many generators in each direction identifies their localized images.
This also gives isomorphic fibres after every specialization on that open.
-/

namespace HereditaryAtomicity.AffinePerfection

open scoped TensorProduct

private theorem exists_flat_baseChange_of_isUnit {R : Type*} [CommRing R] [IsDomain R]
    (B : Type*) [CommRing B] [Algebra R B] [Algebra.FiniteType R B] :
    ∃ a : R, a ≠ 0 ∧ ∀ {S : Type*} [CommRing S] [Algebra R S], IsUnit (algebraMap R S a) →
      Module.Flat S (S ⊗[R] B) := by
  obtain ⟨a, ha, hflat⟩ := exists_flat_baseChange_away (R := R) B
  refine ⟨a, ha, fun {S} _ _ hu ↦ ?_⟩
  let D := Localization.Away a
  let g := IsLocalization.Away.lift (S := D) (g := algebraMap R S) a hu
  let : Algebra D S := g.toAlgebra
  have : IsScalarTower R D S :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp (S := D) a hu).symm
  have : Module.Flat D (D ⊗[R] B) := hflat
  have := Module.Flat.baseChange D S (D ⊗[R] B)
  exact (Module.Flat.equiv_iff
    (Algebra.TensorProduct.cancelBaseChange R D S S B).toLinearEquiv).mp this

private def chartToGeneric {R : Type*} [CommRing R] (S F B : Type*) [CommRing S] [CommRing F]
    [CommRing B] [Algebra R S] [Algebra R F] [Algebra S F] [IsScalarTower R S F] [Algebra R B] :
    S ⊗[R] B →ₐ[S] F ⊗[R] B :=
  Algebra.TensorProduct.map (Algebra.ofId S F) (AlgHom.id R B)

private theorem chartToGeneric_injective {R S F B : Type*} [CommRing R] [CommRing S] [CommRing F]
    [CommRing B] [Algebra R S] [Algebra R F] [Algebra S F] [IsScalarTower R S F] [Algebra R B]
    [Module.Flat S (S ⊗[R] B)] (hi : Function.Injective (algebraMap S F)) :
    Function.Injective (chartToGeneric (R := R) S F B) := by
  let i : S ⊗[R] B →ₐ[S] F ⊗[S] (S ⊗[R] B) := Algebra.TensorProduct.includeRight
  let e := Algebra.TensorProduct.cancelBaseChange R S F F B
  have he : (e.toAlgHom.restrictScalars S).comp i = chartToGeneric (R := R) S F B := by
    ext s
    simp [e, i, chartToGeneric, Algebra.smul_def]
  rw [← he]
  exact e.injective.comp (Algebra.TensorProduct.includeRight_injective hi)

private theorem exists_denominators_tensor {R F B ι : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [CommRing B] [Algebra R B]
    [Fintype ι] (z : ι → F ⊗[R] B) :
    ∃ d : R, d ≠ 0 ∧ ∀ {S : Type*} [CommRing S] [Algebra R S] [Algebra S F]
      [IsScalarTower R S F], IsUnit (algebraMap R S d) →
      ∀ i, z i ∈ (chartToGeneric (R := R) S F B).range := by
  classical
  choose w hw using fun i ↦ IsLocalizedModule.surj (nonZeroDivisors R)
    (TensorProduct.mk R F B 1) (z i)
  let d := ∏ i, (w i).2.1
  refine ⟨d, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ mem_nonZeroDivisors_iff_ne_zero.mp (w i).2.2),
    fun {S} _ _ _ _ hd i ↦ ?_⟩
  let f := chartToGeneric (R := R) S F B
  have hu : IsUnit (algebraMap R S (w i).2.1) :=
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun j ↦ (w j).2.1) (Finset.mem_univ i))) hd
  apply (f.range.toSubmodule.smul_mem_iff_of_isUnit hu).mp
  change algebraMap R S (w i).2.1 • z i ∈ f.range
  rw [algebraMap_smul]
  change (w i).2 • z i ∈ f.range
  rw [hw i]
  exact ⟨(1 : S) ⊗ₜ[R] (w i).1, by simp [f, chartToGeneric]⟩

private theorem exists_principalOpen_genericHom_preserves_models
    {R F B C : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B] [CommRing C] [Algebra R C]
    (e : F ⊗[R] B →ₐ[F] F ⊗[R] C) :
    ∃ d : R, d ≠ 0 ∧ ∀ {S : Type*} [CommRing S] [Algebra R S] [Algebra S F]
      [IsScalarTower R S F], IsUnit (algebraMap R S d) →
      ∀ z : S ⊗[R] B, e (chartToGeneric S F B z) ∈ (chartToGeneric (R := R) S F C).range := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType R B).out
  let β : B →ₐ[R] F ⊗[R] C := (e.restrictScalars R).comp Algebra.TensorProduct.includeRight
  obtain ⟨d, hd, hgood⟩ := exists_denominators_tensor (fun b : s ↦ β b)
  refine ⟨d, hd, fun {S} _ _ _ _ hu z ↦ ?_⟩
  let T := (chartToGeneric (R := R) S F C).range
  have hcov : ⊤ ≤ (T.restrictScalars R).comap β := by
    rw [← hs, Algebra.adjoin_le_iff]
    exact fun b hb ↦ hgood hu (⟨b, hb⟩ : s)
  have hb (b : B) : β b ∈ T := hcov (Algebra.mem_top : b ∈ (⊤ : Subalgebra R B))
  let g := (e.restrictScalars S).comp (chartToGeneric (R := R) S F B)
  change g z ∈ T
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact (map_add g x y) ▸ T.add_mem hx hy
  | tmul x y =>
    have heq : x ⊗ₜ[R] y = x • ((1 : S) ⊗ₜ[R] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [heq, map_smul]
    simpa [g, β, chartToGeneric] using T.smul_mem (hb y) x

/-- Canonical specialization from a principal chart of the parameter ring to its
fraction field. -/
noncomputable def principalChartToFraction {R : Type*} [CommRing R] [IsDomain R]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F] (a : R) (ha : a ≠ 0) :
    Localization.Away a →ₐ[R] F where
  __ := IsLocalization.Away.lift (S := Localization.Away a) (g := algebraMap R F) a
    (isUnit_iff_ne_zero.mpr <| fun h ↦ ha <| IsFractionRing.injective R F
      (h.trans (map_zero _).symm))
  commutes' r := IsLocalization.Away.lift_eq _ _ r

/-- An isomorphism of the generic fibres of two finite-type affine algebras descends
over one nonempty principal open, with the same prescribed generic identification. -/
theorem exists_principalOpen_algEquiv_of_generic_algEquiv
    {R F B C : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B]
    [CommRing C] [Algebra R C] [Algebra.FiniteType R C] (e : F ⊗[R] B ≃ₐ[F] F ⊗[R] C) :
    ∃ (a : R) (ha : a ≠ 0) (e' : Localization.Away a ⊗[R] B ≃ₐ[Localization.Away a] Localization.Away a ⊗[R] C),
      ∀ z, Algebra.TensorProduct.map (principalChartToFraction F a ha) (AlgHom.id R C) (e' z) =
        e (Algebra.TensorProduct.map (principalChartToFraction F a ha) (AlgHom.id R B) z) := by
  classical
  obtain ⟨b, hb, fb⟩ := exists_flat_baseChange_of_isUnit (R := R) B
  obtain ⟨c, hc, fc⟩ := exists_flat_baseChange_of_isUnit (R := R) C
  obtain ⟨d, hd, hfor⟩ := exists_principalOpen_genericHom_preserves_models e.toAlgHom
  obtain ⟨t, ht, hback⟩ := exists_principalOpen_genericHom_preserves_models e.symm.toAlgHom
  let a := b * c * (d * t)
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero hb hc) (mul_ne_zero hd ht)
  let S := Localization.Away a
  let j := principalChartToFraction F a ha
  let : Algebra S F := j.toRingHom.toAlgebra
  have : IsScalarTower R S F := IsScalarTower.of_algebraMap_eq fun r ↦ (j.commutes r).symm
  have hS : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr ha))
  have hj : Function.Injective (algebraMap S F) := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (.powers a) _).mpr
    intro x y
    simp only [← IsScalarTower.algebraMap_apply, hS.eq_iff, (IsFractionRing.injective R F).eq_iff]
  have hunit : IsUnit (algebraMap R S a) := IsLocalization.Away.algebraMap_isUnit a
  simp only [a, map_mul, IsUnit.mul_iff] at hunit
  have := fb (S := S) hunit.1.1
  have := fc (S := S) hunit.1.2
  let u := chartToGeneric (R := R) S F B
  let v := chartToGeneric (R := R) S F C
  have hfu := chartToGeneric_injective (R := R) (B := B) hj
  have hfv := chartToGeneric_injective (R := R) (B := C) hj
  let w := (e.toAlgHom.restrictScalars S).comp u
  have heq : w.range = v.range := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      exact hfor hunit.2.1 z
    · rintro _ ⟨z, rfl⟩
      obtain ⟨y, hy⟩ := hback hunit.2.2 z
      exact ⟨y, by change e (u y) = v z; simpa using congrArg e hy⟩
  let e₁ := AlgEquiv.ofInjective w (e.injective.comp hfu)
  let e₂ := AlgEquiv.ofInjective v hfv
  let e₀ := e₁.trans (Subalgebra.equivOfEq _ _ heq)
  refine ⟨a, ha, e₀.trans e₂.symm, fun z ↦ ?_⟩
  exact congrArg Subtype.val (e₂.apply_symm_apply (e₀ z))

/-- A prescribed generic-fibre isomorphism implies isomorphic fibres after every
specialization and field extension on a nonempty principal open. -/
theorem exists_principalOpen_isomorphic_fibers
    {R F B C : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B]
    [CommRing C] [Algebra R C] [Algebra.FiniteType R C] (e : F ⊗[R] B ≃ₐ[F] F ⊗[R] C) :
    ∃ a : R, a ≠ 0 ∧ ∀ {E : Type*} [CommRing E] [Algebra R E], IsUnit (algebraMap R E a) →
      Nonempty (E ⊗[R] B ≃ₐ[E] E ⊗[R] C) := by
  obtain ⟨a, ha, e', _⟩ := exists_principalOpen_algEquiv_of_generic_algEquiv e
  refine ⟨a, ha, fun {E} _ _ hu ↦ ?_⟩
  let S := Localization.Away a
  let ψ := IsLocalization.Away.lift (S := S) (g := algebraMap R E) a hu
  let : Algebra S E := ψ.toAlgebra
  have : IsScalarTower R S E :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp (S := S) a hu).symm
  exact ⟨(Algebra.TensorProduct.cancelBaseChange R S E E B).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e').trans
      (Algebra.TensorProduct.cancelBaseChange R S E E C))⟩

/-- Regularity in the generic fibre of an affine algebra spreads to a nonempty
principal open, including all further base changes. -/
theorem exists_principalOpen_isLeftRegular_of_generic_fiber
    {R F B : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B] (h : B)
    (hh : IsLeftRegular ((1 : F) ⊗ₜ[R] h)) :
    ∃ a : R, a ≠ 0 ∧ ∀ {E : Type*} [CommRing E] [Algebra R E], IsUnit (algebraMap R E a) →
      IsLeftRegular ((1 : E) ⊗ₜ[R] h) := by
  let I : Ideal B := Ideal.span {h}
  obtain ⟨b, hb, fb⟩ := exists_flat_baseChange_of_isUnit (R := R) B
  obtain ⟨c, hc, fc⟩ := exists_flat_baseChange_of_isUnit (R := R) (B ⧸ I)
  let a := b * c
  have ha : a ≠ 0 := mul_ne_zero hb hc
  refine ⟨a, ha, ?_⟩
  let S := Localization.Away a
  let j := principalChartToFraction F a ha
  let : Algebra S F := j.toRingHom.toAlgebra
  have : IsScalarTower R S F := IsScalarTower.of_algebraMap_eq fun r ↦ (j.commutes r).symm
  have hS : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr ha))
  have hj : Function.Injective (algebraMap S F) := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (.powers a) _).mpr
    intro x y
    simp only [← IsScalarTower.algebraMap_apply, hS.eq_iff, (IsFractionRing.injective R F).eq_iff]
  have hu : IsUnit (algebraMap R S a) := IsLocalization.Away.algebraMap_isUnit a
  simp only [a, map_mul, IsUnit.mul_iff] at hu
  have := fb (S := S) hu.1
  have hflat := fc (S := S) hu.2
  let C' := S ⊗[R] B
  let h' : C' := (1 : S) ⊗ₜ[R] h
  let i := chartToGeneric (R := R) S F B
  have hi := chartToGeneric_injective (R := R) (B := B) hj
  have hreg : IsLeftRegular h' := by
    intro x y heq
    apply hi
    apply hh
    have eq := congrArg i heq
    change i (h' * x) = i (h' * y) at eq
    simpa [i, h', chartToGeneric] using eq
  let inc : B →ₐ[R] C' := Algebra.TensorProduct.includeRight
  have he : I.map inc.toRingHom = Ideal.span {h'} := by
    rw [show I = Ideal.span {h} from rfl, Ideal.map_span, Set.image_singleton]
    rfl
  have : Module.Flat S (C' ⧸ Ideal.span {h'}) := by
    rw [← he]
    exact (Module.Flat.equiv_iff
      (Algebra.TensorProduct.tensorQuotientEquiv (R := R) S B S I).toLinearEquiv).mp hflat
  intro E _ _ hE
  let ψ := IsLocalization.Away.lift (S := S) (g := algebraMap R E) a hE
  let : Algebra S E := ψ.toAlgebra
  have : IsScalarTower R S E :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp (S := S) a hE).symm
  have hr := isLeftRegular_tensor_of_flat_quotient (A := S) h' hreg E
  let e := Algebra.TensorProduct.cancelBaseChange R S E E B
  have em : e ((1 : E) ⊗ₜ[S] h') = 1 ⊗ₜ[R] h := by simp [e, h']
  intro x y hxy
  apply e.symm.injective
  apply hr
  apply e.injective
  change e (((1 : E) ⊗ₜ[S] h') * e.symm x) = e (((1 : E) ⊗ₜ[S] h') * e.symm y)
  simpa only [map_mul, em, AlgEquiv.apply_symm_apply] using hxy

end HereditaryAtomicity.AffinePerfection

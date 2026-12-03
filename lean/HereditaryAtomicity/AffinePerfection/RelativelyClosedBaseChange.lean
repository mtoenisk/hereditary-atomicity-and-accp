import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Adjoin.FGBaseChange
import Mathlib.RingTheory.Polynomial.IsIntegral

noncomputable section

open Polynomial Algebra
open scoped Polynomial TensorProduct

namespace HereditaryAtomicity.AffinePerfection

/-- Monic irreducibles stay irreducible after extending the field of
coefficients to a field in which the original field is relatively algebraically closed. -/
theorem irreducible_map_of_relatively_algebraically_closed
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hclosed : ∀ x : L, IsAlgebraic F x → x ∈ Set.range (algebraMap F L))
    {f : F[X]} (hf : f.Monic) (hirr : Irreducible f) :
    Irreducible (f.map (algebraMap F L)) := by
  let i := algebraMap F L
  have hinj := Polynomial.map_injective i i.injective
  have hf1 := hirr.ne_one
  have hfm : f.map i ≠ 1 := by
    exact fun h => hf1 (hinj (h.trans (Polynomial.map_one i).symm))
  apply ((hf.map i).irreducible_iff_lt_natDegree_lt hfm).2
  intro q hq hdeg hd
  have hq' : q ∈ Polynomial.lifts i := q.lifts_iff_coeff_lifts.2 fun j =>
    hclosed _ (Polynomial.isIntegral_coeff_of_dvd _ _ hf hq hd j).isAlgebraic
  obtain ⟨p, hp, hpd, hpm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hq' hq
  apply (hf.irreducible_iff_lt_natDegree_lt hf1).1 hirr p hpm
  · simpa only [hpd, hf.natDegree_map i] using hdeg
  · exact (Polynomial.map_dvd_map i i.injective hpm).mp (hp ▸ hd)

private theorem prime_of_prime_map_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (q : R[X]) (hq : Prime (q.map e.toRingHom)) : Prime q :=
  (MulEquiv.prime_iff (Polynomial.mapEquiv e) (p := q)).1 hq

/-- A finite simple algebraic extension tensors to a domain. -/
theorem isDomain_tensorProduct_of_relativelyClosed_powerBasis
    {F L E : Type*} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    (hclosed : ∀ x : L, IsAlgebraic F x → x ∈ Set.range (algebraMap F L))
    (b : PowerBasis F E) : IsDomain (L ⊗[F] E) := by
  let p := minpoly F b.gen
  let e : AdjoinRoot p ≃ₐ[F] E := AdjoinRoot.equiv' p b
    (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) (minpoly.aeval _ _)
  let τ : F →ₐ[F] L ⊗[F] F := Algebra.TensorProduct.includeRight
  let ρ := Algebra.TensorProduct.rid F L L
  let q := p.map τ.toRingHom
  have hρ : ρ.toRingHom.comp τ.toRingHom = algebraMap F L := by
    ext x
    change x • (1 : L) = _
    simp [Algebra.smul_def]
  have hp := irreducible_map_of_relatively_algebraically_closed hclosed
    (minpoly.monic b.isIntegral_gen) (minpoly.irreducible b.isIntegral_gen)
  have hq : Prime q := by
    apply prime_of_prime_map_equiv ρ.toRingEquiv
    change Prime ((p.map τ.toRingHom).map ρ.toRingHom)
    rw [Polynomial.map_map, hρ]
    exact hp.prime
  have := AdjoinRoot.isDomain_of_prime hq
  let e' := Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) e.symm
  let e'' : L ⊗[F] AdjoinRoot p ≃ₐ[L] AdjoinRoot q := AdjoinRoot.tensorAlgEquiv p q rfl
  exact (e'.trans e'').injective.isDomain

/-- A separable algebraic extension of the constants gives a field after
tensoring with a relatively algebraically closed extension. -/
theorem isField_tensorProduct_of_relativelyClosed_of_isSeparable
    {F L E : Type*} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    [Algebra.IsSeparable F E]
    (hclosed : ∀ x : L, IsAlgebraic F x → x ∈ Set.range (algebraMap F L)) :
    IsField (L ⊗[F] E) := by
  refine ⟨exists_pair_ne _, mul_comm, ?_⟩
  intro z hz
  obtain ⟨D, hfg, y, rfl⟩ := exists_fg_and_mem_baseChange z
  have : Algebra.IsIntegral F D := ⟨fun d =>
    (isIntegral_algHom_iff D.val Subtype.val_injective).mp (Algebra.IsSeparable.isIntegral F (d : E))⟩
  have : Algebra.FiniteType F D := D.fg_iff_finiteType.mp hfg
  have : Module.Finite F D := Algebra.IsIntegral.finite
  let : Field D := (isField_of_isIntegral_of_isField' (R := F) (S := D) (Field.toIsField _)).toField
  have : Algebra.IsSeparable F D := Algebra.isSeparable_tower_bot_of_isSeparable F D E
  have := isDomain_tensorProduct_of_relativelyClosed_powerBasis hclosed
    (Field.powerBasisOfFiniteOfSeparable F D)
  let f := Algebra.TensorProduct.map (AlgHom.id L L) D.val
  have h := Algebra.TensorProduct.isField_of_isAlgebraic F L D (.inr inferInstance)
  obtain ⟨v, hv⟩ := h.mul_inv_cancel (show y ≠ 0 from fun hy => hz (by simp [hy]))
  exact ⟨f v, by change f y * f v = 1; rw [← map_mul, hv, map_one]⟩

/-- A reduced purely inseparable scalar extension of a field is a field. -/
theorem isField_tensorProduct_of_purelyInseparable_of_reduced
    {S E R : Type*} [Field S] [Field E] [Algebra S E] [IsPurelyInseparable S E]
    [CommRing R] [Algebra S R] (hR : IsField R) [IsReduced (R ⊗[S] E)] :
    IsField (R ⊗[S] E) := by
  have := hR.nontrivial
  refine ⟨exists_pair_ne _, mul_comm, ?_⟩
  intro x hx
  obtain ⟨n, hn, a, ha⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct x
  have han : a ≠ 0 := fun h => hx (IsNilpotent.eq_zero ⟨n, by simp [← ha, h]⟩)
  obtain ⟨b, hab⟩ := hR.mul_inv_cancel han
  have hu : IsUnit (x ^ n) := by
    rw [← ha]
    exact (IsUnit.of_mul_eq_one _ hab).map _
  exact isUnit_iff_exists_inv.mp ((isUnit_pow_iff hn.ne').mp hu)

private theorem isField_tensorProduct_tower_of_reduced
    {F L S E : Type*} [Field F] [Field L] [Field S] [Field E] [Algebra F L] [Algebra F S]
    [Algebra F E] [Algebra S E] [IsScalarTower F S E] [Algebra.IsSeparable F S]
    [IsPurelyInseparable S E] [IsReduced (E ⊗[F] L)]
    (hclosed : ∀ x : L, IsAlgebraic F x → x ∈ Set.range (algebraMap F L)) :
    IsField (E ⊗[F] L) := by
  have hR : IsField (S ⊗[F] L) := (Algebra.TensorProduct.comm F S L).toMulEquiv.isField
    (isField_tensorProduct_of_relativelyClosed_of_isSeparable hclosed)
  let e := (Algebra.TensorProduct.comm S (S ⊗[F] L) E).trans
    (Algebra.TensorProduct.cancelBaseChange F S S E L)
  have : IsReduced ((S ⊗[F] L) ⊗[S] E) := isReduced_of_injective _ e.injective
  exact e.symm.toMulEquiv.isField
    (isField_tensorProduct_of_purelyInseparable_of_reduced (S := S) (E := E) hR)

/-- Over a relatively algebraically closed extension, a reduced algebraic
change of constants gives a field. The separable subextension is handled
by monic factor descent and the purely inseparable part by taking powers. -/
theorem isField_tensorProduct_of_relativelyClosed_of_reduced
    {F L E : Type*} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    [Algebra.IsAlgebraic F E] [IsReduced (E ⊗[F] L)]
    (hclosed : ∀ x : L, IsAlgebraic F x → x ∈ Set.range (algebraMap F L)) :
    IsField (E ⊗[F] L) :=
  isField_tensorProduct_tower_of_reduced (S := separableClosure F E) hclosed

end HereditaryAtomicity.AffinePerfection

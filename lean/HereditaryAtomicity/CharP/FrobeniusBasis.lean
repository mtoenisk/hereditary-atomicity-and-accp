import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Perfect
import HereditaryAtomicity.CharP.FunctionField

/-!
# Frobenius coordinates of function fields

For a one-variable finitely generated field over perfect constants, an auxiliary
separating coordinate gives degree at most p over its actual subfield of p-th
powers. Every element outside that subfield then generates the extension, whose
degree is exactly p. The auxiliary separating coordinate is constructed without
using the chosen element, so the argument does not assume its separability.
These are the finite-field algebra steps for the Frobenius basis.
-/

namespace HereditaryAtomicity.CharP

variable (F : Type*) [Field F] (p : ℕ) [ExpChar F p]

/-- The subfield of p-th powers in F. -/
def pthPowers : Subfield F := (frobenius F p).fieldRange

@[simp] theorem mem_pthPowers (x : F) : x ∈ pthPowers F p ↔ ∃ y : F, y ^ p = x := Iff.rfl

theorem pow_mem_pthPowers (x : F) : x ^ p ∈ pthPowers F p := ⟨x, rfl⟩

noncomputable def pthPowersEquiv : F ≃+* pthPowers F p :=
  (frobenius F p).rangeRestrictFieldEquiv

@[simp] theorem pthPowersEquiv_apply (x : F) : (pthPowersEquiv F p x : F) = x ^ p := rfl

instance : ExpChar (pthPowers F p) p := inferInstance

instance pthPowers_purelyInseparable : IsPurelyInseparable (pthPowers F p) F := by
  rw [isPurelyInseparable_iff_pow_mem _ p]
  intro x
  exact ⟨1, ⟨x ^ p, pow_mem_pthPowers F p x⟩, by simp only [pow_one]; rfl⟩

variable {F p}

theorem finrank_adjoin_pthPowers_of_not_mem (hp : p.Prime) {x : F}
    (hx : x ∉ pthPowers F p) :
    Module.finrank (pthPowers F p) (IntermediateField.adjoin (pthPowers F p) {x}) = p := by
  let a : pthPowers F p := ⟨x ^ p, pow_mem_pthPowers F p x⟩
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C a) := by
    apply X_pow_sub_C_irreducible_of_prime hp
    intro b hb
    apply hx
    have h : (b : F) ^ p = x ^ p := congrArg Subtype.val hb
    exact (frobenius F p).injective h ▸ b.property
  have heval : Polynomial.aeval x (Polynomial.X ^ p - Polynomial.C a) = 0 := by
    simp only [Polynomial.aeval_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change x ^ p - x ^ p = 0
    exact sub_self _
  have hi : IsIntegral (pthPowers F p) x :=
    ⟨_, Polynomial.monic_X_pow_sub_C _ hp.ne_zero, heval⟩
  rw [IntermediateField.adjoin.finrank hi]
  rw [← minpoly.eq_of_irreducible_of_monic hirr heval (Polynomial.monic_X_pow_sub_C _ hp.ne_zero)]
  simp


theorem finiteDimensional_pthPowers_of_adjoin_eq_top {t : F}
    (ht : IntermediateField.adjoin (pthPowers F p) {t} = ⊤) :
    FiniteDimensional (pthPowers F p) F := by
  have hi : IsIntegral (pthPowers F p) t := IsPurelyInseparable.isIntegral' _ t
  have hd := IntermediateField.adjoin.finiteDimensional hi
  rw [ht] at hd
  exact Module.Finite.equiv (IntermediateField.topEquiv.toLinearEquiv)

theorem finrank_pthPowers_le_of_adjoin_eq_top (hp : p ≠ 0) {t : F}
    (ht : IntermediateField.adjoin (pthPowers F p) {t} = ⊤) :
    Module.finrank (pthPowers F p) F ≤ p := by
  let a : pthPowers F p := ⟨t ^ p, pow_mem_pthPowers F p t⟩
  have heval : Polynomial.aeval t (Polynomial.X ^ p - Polynomial.C a) = 0 := by
    simp only [Polynomial.aeval_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change t ^ p - t ^ p = 0
    exact sub_self _
  have hi : IsIntegral (pthPowers F p) t := IsPurelyInseparable.isIntegral' _ t
  rw [← IntermediateField.finrank_top' (F := pthPowers F p) (E := F), ← ht,
    IntermediateField.adjoin.finrank hi]
  simpa using Polynomial.natDegree_le_natDegree
    (minpoly.min (pthPowers F p) t (Polynomial.monic_X_pow_sub_C a hp) heval)

theorem adjoin_pthPowers_eq_top_of_finrank_le (hp : p.Prime) {t : F}
    [FiniteDimensional (pthPowers F p) F]
    (hd : Module.finrank (pthPowers F p) F ≤ p) (ht : t ∉ pthPowers F p) :
    IntermediateField.adjoin (pthPowers F p) {t} = ⊤ := by
  apply IntermediateField.eq_of_le_of_finrank_le le_top
  rw [IntermediateField.finrank_top', finrank_adjoin_pthPowers_of_not_mem hp ht]
  exact hd

/-- The actual power basis associated to a Frobenius coordinate. -/
noncomputable def frobeniusPowerBasis (t : F)
    (hgen : IntermediateField.adjoin (pthPowers F p) {t} = ⊤) :
    PowerBasis (pthPowers F p) F :=
  PowerBasis.ofAdjoinSimpleEqTop (IsPurelyInseparable.isIntegral' _ t) hgen

@[simp] theorem frobeniusPowerBasis_gen (t : F)
    (hgen : IntermediateField.adjoin (pthPowers F p) {t} = ⊤) :
    (frobeniusPowerBasis t hgen).gen = t := by simp [frobeniusPowerBasis]

theorem frobeniusPowerBasis_dim (hp : p.Prime) {t : F} (ht : t ∉ pthPowers F p)
    (hgen : IntermediateField.adjoin (pthPowers F p) {t} = ⊤) :
    (frobeniusPowerBasis t hgen).dim = p := by
  rw [← (frobeniusPowerBasis t hgen).finrank]
  have h := finrank_adjoin_pthPowers_of_not_mem hp ht
  rwa [hgen, IntermediateField.finrank_top'] at h


variable (k : Type*) [Field k] [Algebra k F] [ExpChar k p] [PerfectField k]

theorem algebraMap_mem_pthPowers (a : k) : algebraMap k F a ∈ pthPowers F p := by
  refine ⟨algebraMap k F ((frobeniusEquiv k p).symm a), ?_⟩
  change algebraMap k F ((frobeniusEquiv k p).symm a) ^ p = _
  rw [← map_pow]
  congr 1
  exact (frobeniusEquiv k p).apply_symm_apply a

theorem adjoin_pthPowers_eq_top_of_separable (t : F)
    [Algebra.IsSeparable (IntermediateField.adjoin k {t}) F] :
    IntermediateField.adjoin (pthPowers F p) {t} = ⊤ := by
  let S := IntermediateField.adjoin k {t}
  let T := IntermediateField.adjoin (pthPowers F p) {t}
  have hST : S.toSubfield ≤ T.toSubfield := by
    refine IntermediateField.adjoin_le_subfield (F := k) (S := {t}) ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact T.algebraMap_mem ⟨_, algebraMap_mem_pthPowers k a⟩
    · intro x hx
      exact IntermediateField.subset_adjoin _ _ hx
  let i : S →+* T := Subsemiring.inclusion hST
  let : Algebra S T := i.toAlgebra
  have : IsScalarTower S T F := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  have : Algebra.IsSeparable T F := Algebra.isSeparable_tower_top_of_isSeparable S T F
  have : IsPurelyInseparable T F := IsPurelyInseparable.tower_top (pthPowers F p) T F
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable T F x
  exact y.property

/-- A one-variable finitely generated field over perfect constants has p-degree at most p. -/
theorem finiteFunctionField_pthPowers_bound [Algebra.EssFiniteType k F]
    (hp : p.Prime) (htr : Algebra.trdeg k F = 1) :
    FiniteDimensional (pthPowers F p) F ∧ Module.finrank (pthPowers F p) F ≤ p := by
  obtain ⟨t, _, _, hsep⟩ := FunctionField.exists_separating_coordinate k F htr
  let := hsep
  have ht := adjoin_pthPowers_eq_top_of_separable (F := F) (p := p) k t
  exact ⟨finiteDimensional_pthPowers_of_adjoin_eq_top ht,
    finrank_pthPowers_le_of_adjoin_eq_top hp.ne_zero ht⟩

/-- Any element outside p-th powers is a Frobenius coordinate of a one-variable function field. -/
theorem finiteFunctionField_frobeniusBasis [Algebra.EssFiniteType k F]
    (hp : p.Prime) (htr : Algebra.trdeg k F = 1) {t : F}
    (ht : t ∉ pthPowers F p) :
    IntermediateField.adjoin (pthPowers F p) {t} = ⊤ ∧
      Module.finrank (pthPowers F p) F = p := by
  obtain ⟨hfin, hle⟩ := finiteFunctionField_pthPowers_bound (F := F) (p := p) k hp htr
  let := hfin
  have hgen := adjoin_pthPowers_eq_top_of_finrank_le hp hle ht
  refine ⟨hgen, ?_⟩
  rw [← IntermediateField.finrank_top' (F := pthPowers F p) (E := F), ← hgen]
  exact finrank_adjoin_pthPowers_of_not_mem hp ht

lemma transcendental_of_not_mem_pthPowers (k : Type*) [Field k] [Algebra k F]
    [PerfectField k] [ExpChar k p] {x : F} (hx : x ∉ pthPowers F p) :
    Transcendental k x := by
  intro halg
  let L := IntermediateField.adjoin k {x}
  have : Algebra.IsAlgebraic k L := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have : PerfectField L := Algebra.IsAlgebraic.perfectField k
  let xL : L := ⟨x, IntermediateField.subset_adjoin k {x} (Set.mem_singleton x)⟩
  let y : L := (frobeniusEquiv L p).symm xL
  have hy : y ^ p = xL := (frobeniusEquiv L p).apply_symm_apply xL
  apply hx
  refine ⟨(y : F), ?_⟩
  exact congrArg Subtype.val hy

end HereditaryAtomicity.CharP

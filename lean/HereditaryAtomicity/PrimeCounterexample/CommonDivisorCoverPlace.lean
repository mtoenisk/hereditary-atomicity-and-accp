import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverProduct
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange

/-! # Uniform conductors at height-one places of an affine curve -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain IsLocalRing HereditaryAtomicity.CharP
open scoped WithZero

section OldPlace

variable {k A K : Type*} [Field k] [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [Algebra k K] [Algebra.EssFiniteType k K]

/-- A uniformizer has order one in the completed field as well. Since the old
curve has p-rank one, completion reflects p-th powers even at critical points. -/
theorem mem_pthPowers_adicCompletion_iff [PerfectField k] {p : ℕ} [hp : Fact p.Prime]
    [ExpChar k p] [CharP K p] (v : HeightOneSpectrum A) (hdim : Algebra.trdeg k K = 1)
    (x : K) : (∃ b : v.adicCompletion K, b^p = algebraMap K (v.adicCompletion K) x) ↔
      x ∈ pthPowers K p := by
  let F := v.adicCompletion K
  let : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  obtain ⟨t,ht⟩ := v.valuation_surjective K (WithZero.exp (-1))
  apply BalancedCover.curve_mem_pthPowers_iff_of_coordinate (k := k) p
    (algebraMap K F) hp.out hdim t
  rintro ⟨b,hb⟩
  have hvt : Valued.v (algebraMap K F t) = WithZero.exp (-1) := by
    change Valued.v (t : v.adicCompletion K) = _
    exact (v.valuedAdicCompletion_eq_valuation' t).trans ht
  have hlog := congrArg (fun z : F => WithZero.log (Valued.v z)) hb
  change WithZero.log (Valued.v (b^p)) = WithZero.log (Valued.v (algebraMap K F t)) at hlog
  rw [map_pow,WithZero.log_pow,Int.nsmul_eq_mul,hvt,WithZero.log_exp] at hlog
  have hd : (p : ℤ) ∣ -1 := ⟨_,hlog.symm⟩
  exact hp.out.not_dvd_one (by simpa using Int.natAbs_dvd_natAbs.mpr hd)

/-- The old localized order maps to the actual integer ring of the completed field. -/
noncomputable def completedPlaceInclusion (v : HeightOneSpectrum A) :
    v.valuationSubringAtPrime K →+* v.adicCompletionIntegers K :=
  ((algebraMap K (v.adicCompletion K)).comp (v.valuationSubringAtPrime K).subtype).codRestrict
    (v.adicCompletionIntegers K).toSubring fun x => by
      change Valued.v ((x : K) : v.adicCompletion K) ≤ 1
      rw [v.valuedAdicCompletion_eq_valuation']
      exact v.valuationSubringAtPrime_le_valuation x.2

/-- Faithfully flat descent applies to the valuation completion of a localized
affine curve order. Flatness follows from torsion freeness over the local
Dedekind domain, and the equality of valuations reflects units. -/
theorem faithfullyFlat_completedPlace (v : HeightOneSpectrum A) :
    let := (completedPlaceInclusion (K := K) v).toAlgebra
    Module.FaithfullyFlat (v.valuationSubringAtPrime K) (v.adicCompletionIntegers K) := by
  let O := ↥(v.valuationSubringAtPrime K)
  let V := ↥(v.adicCompletionIntegers K)
  let := (completedPlaceInclusion (K := K) v).toAlgebra
  have : Module.IsTorsionFree O V := Module.isTorsionFree_iff_algebraMap_injective.mpr <| by
    intro x y h
    exact Subtype.ext <| (algebraMap K (v.adicCompletion K)).injective (congrArg Subtype.val h)
  have : IsLocalHom (algebraMap O V) := ⟨by
    intro x hx
    have h := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hx
    change Valued.v ((x : K) : v.adicCompletion K) = 1 at h
    rw [v.valuedAdicCompletion_eq_valuation'] at h
    have hx₀ : (x : K) ≠ 0 := by
      intro hz
      rw [hz,map_zero] at h
      exact zero_ne_one h
    have hi : (x : K)⁻¹ ∈ v.valuationSubringAtPrime K := by
      apply Eq.mpr (congrArg (fun W : ValuationSubring K => (x : K)⁻¹ ∈ W)
        (v.valuationSubringAtPrime_eq_valuationSubring (K := K)))
      change v.valuation K (x : K)⁻¹ ≤ 1
      rw [map_inv₀,h,inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨_,hi⟩,Subtype.ext (mul_inv_cancel₀ hx₀)⟩⟩
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

@[instance_reducible] private noncomputable def adicRankOne (v : HeightOneSpectrum A) :
    (Valued.v (R := v.adicCompletion K) (Γ₀ := ℤᵐ⁰)).RankOne where
  hom' := (WithZeroMulInt.toNNReal (by norm_num : (2 : NNReal) ≠ 0)).comp
    MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := (WithZeroMulInt.toNNReal_strictMono (by norm_num : 1 < (2 : NNReal))).comp
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    obtain ⟨x,hx⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (1:ℤ))
    refine ⟨x,by rw [hx]; exact WithZero.exp_ne_zero,?_⟩
    rw [hx]
    exact (WithZero.one_lt_exp_iff.mpr (by decide)).ne'

set_option maxHeartbeats 900000 in
/-- One power of an old element vanishing at the chosen place clears every
integral element into the raw completed cover, uniformly in the scheduled
exponents. All residue and nonpower conditions are on the original affine curve. -/
theorem exists_uniform_raw_place_conductor [IsAlgClosed k] [Algebra k A] [IsScalarTower k A K]
    {p : ℕ} [Fact p.Prime] [CharP k p] [CharP K p] (v : HeightOneSpectrum A)
    (hdim : Algebra.trdeg k K = 1) {g : K} (hg : g ∉ pthPowers K p) {s : ℕ} (hs : 0 < s)
    (d : ℕ) (T H π : A) (hπ : π ∈ v.asIdeal) (hT : T ∈ v.asIdeal)
    (hT0 : T ≠ 0) (hH : H-1 ∈ v.asIdeal) (he : algebraMap A K H = 1+g^(p^s)-g) :
    let V := ↥(v.adicCompletionIntegers K)
    let F := v.adicCompletion K
    ∃ b M : ℕ, ∀ m ≥ M, 0 < m → ¬p ∣ m → ∀ N, ¬p ∣ N →
      ∀ {R B : Type*} [CommRing R] [Algebra V R] [CommRing B] [Algebra V B] [Algebra F B]
        [IsScalarTower V F B] [Algebra.Etale F B] (j : R →ₐ[V] B) (x y : R),
      x*y = algebraMap V R (algebraMap A V T) → x^m+y^(p^d*N) = algebraMap V R (algebraMap A V H) →
      Algebra.adjoin F ({j x,j y} : Set B) = ⊤ →
      ∀ w : B, IsIntegral V w → algebraMap V B ((algebraMap A V π)^b) * w ∈ j.toRingHom.range := by
  let V := ↥(v.adicCompletionIntegers K)
  let F := v.adicCompletion K
  let := adicRankOne (K := K) v
  let : NontriviallyNormedField F := Valued.toNontriviallyNormedField F ℤᵐ⁰
  let Ω := AlgebraicClosure F
  let : NormedField Ω := spectralNorm.normedField F Ω
  let : NormedAlgebra F Ω := spectralNorm.normedAlgebra F Ω
  let : IsUltrametricDist Ω := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := F) (L := Ω))
  let : Algebra k V := ((algebraMap A V).comp (algebraMap k A)).toAlgebra
  let : IsScalarTower k V F := .of_algebraMap_eq fun z => by
    change algebraMap k F z = algebraMap V F (algebraMap A V (algebraMap k A z))
    rw [← IsScalarTower.algebraMap_apply A V F, ← IsScalarTower.algebraMap_apply k A F]
  let : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  let : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  let : CharP (ResidueField V) p := charP_of_injective_algebraMap (algebraMap k (ResidueField V)).injective p
  have hi := HeightOneSpectrum.adicCompletionIntegers.integers K v
  have hval (z : F) : z ∈ (algebraMap V F).range ↔ ‖z‖ ≤ 1 := by
    rw [Valued.toNormedField.norm_le_one_iff]
    exact ⟨fun ⟨a,ha⟩ => ha ▸ hi.map_le_one a,fun hz => hi.exists_of_le_one hz⟩
  have hred (a : V) : residue V a = 0 ↔ ‖algebraMap V F a‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff]
    apply not_iff_not.mp
    change residue V a ≠ 0 ↔ ¬ Valued.v (algebraMap V F a) < 1
    rw [residue_ne_zero_iff_isUnit a,hi.isUnit_iff_valuation_eq_one,not_lt]
    exact ⟨fun h => h.ge,fun h => le_antisymm (hi.map_le_one a) h⟩
  have hr (a : A) (ha : a ∈ v.asIdeal) : residue V (algebraMap A V a) = 0 := by
    rw [hred,Valued.toNormedField.norm_lt_one_iff]
    change Valued.v (algebraMap A F a) < 1
    rw [v.valuedAdicCompletion_eq_valuation]
    exact (v.valuation_lt_one_iff_mem (K := K) a).mpr ha
  apply exists_uniform_raw_complete_conductor (k := k) (Ω := Ω) d hval hred
      (algebraMap A V T) (algebraMap A V H) (algebraMap A V π) (hr _ hπ) (hr _ hT)
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A V)).mpr hT0)
  · simpa only [map_sub,map_one,sub_eq_zero] using hr _ hH
  · rintro ⟨b,hb⟩
    apply translated_nonpower hg hs
    apply (mem_pthPowers_adicCompletion_iff (k := k) v hdim _).mp
    refine ⟨b,?_⟩
    change b^p = algebraMap V F (algebraMap A V H) at hb
    rwa [← IsScalarTower.algebraMap_apply A V F,IsScalarTower.algebraMap_apply A K F,he] at hb

end OldPlace

open scoped TensorProduct nonZeroDivisors

section GenericFibre

variable {O V K F E : Type*} [CommRing O] [CommRing V] [Field K] [Field F] [Field E]
    [Algebra O K] [IsFractionRing O K] [Algebra O V] [Algebra O F] [Algebra V F]
    [Algebra K F] [IsScalarTower O K F] [IsScalarTower O V F]
    [Algebra K E] [Algebra O E] [IsScalarTower O K E]

/-- The map of the raw local order into the completed generic fibre is
obtained by base change over the localized old order. -/
noncomputable def rawGenericFibreMap (R : Subalgebra O E) :
    V ⊗[O] R →ₐ[V] F ⊗[K] E :=
  Algebra.TensorProduct.lift (Algebra.ofId V (F ⊗[K] E))
    (((Algebra.TensorProduct.includeRight : E →ₐ[K] F ⊗[K] E).restrictScalars O).comp R.val)
    (fun _ _ => Commute.all ..)

omit [IsFractionRing O K] in
@[simp] theorem rawGenericFibreMap_tmul (R : Subalgebra O E) (a : V) (r : R) :
    rawGenericFibreMap (K := K) (F := F) R (a ⊗ₜ[O] r) = algebraMap V F a ⊗ₜ[K] (r : E) := by
  simp only [rawGenericFibreMap,Algebra.TensorProduct.lift_tmul,Algebra.ofId_apply,
    AlgHom.comp_apply,AlgHom.restrictScalars_apply,Subalgebra.val_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

/-- Membership in the range of the raw order in the finite separable tensor
fibre descends to the original raw order at the place. -/
theorem mem_of_rawGenericFibreMap [Module.FaithfullyFlat O V] [Module.Flat O E]
    (hV : Function.Injective (algebraMap V F)) (R : Subalgebra O E) (w : E)
    (hw : (1 : F) ⊗ₜ[K] w ∈ (rawGenericFibreMap (V := V) (K := K) (F := F) R).range) : w ∈ R := by
  obtain ⟨q,hq⟩ := hw
  let e := IsLocalization.algebraTensorEquiv O⁰ K F E
  have he (q : V ⊗[O] R) :
      e (rawGenericFibreMap (K := K) (F := F) R q) =
        ((IsScalarTower.toAlgHom O V F).toLinearMap.rTensor E) (R.toSubmodule.subtype.baseChange V q) := by
    induction q using TensorProduct.inductionOn with
    | tmul a r =>
      rw [rawGenericFibreMap_tmul,LinearMap.baseChange_tmul,LinearMap.rTensor_tmul]
      rfl
    | add a b ha hb =>
      rw [map_add,map_add,map_add,map_add,ha,hb]
  apply mem_of_complete_generic_fibre hV R.toSubmodule w
  refine ⟨q,?_⟩
  change rawGenericFibreMap (K := K) (F := F) R q=(1 : F) ⊗ₜ[K] w at hq
  rw [← he,hq]
  rfl

end GenericFibre

/-- Local conductor bound on the original affine curve. A finite separable
root field with the two signed equations and the given generators is sufficient.
The resulting containment is in the raw order localized at the old place. -/
theorem exists_uniform_localized_raw_conductor {k A K : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra k K] [Algebra.EssFiniteType k K] [Algebra k A] [IsScalarTower k A K]
    {p : ℕ} [Fact p.Prime] [CharP k p] [CharP K p] (v : HeightOneSpectrum A)
    (hdim : Algebra.trdeg k K = 1) {g : K} (hg : g ∉ pthPowers K p) {s : ℕ} (hs : 0 < s)
    (d : ℕ) (T H π : A) (hπ : π ∈ v.asIdeal) (hT : T ∈ v.asIdeal)
    (hT0 : T ≠ 0) (hH : H-1 ∈ v.asIdeal) (he : algebraMap A K H = 1+g^(p^s)-g) :
    let O := ↥(v.valuationSubringAtPrime K)
    ∃ b M : ℕ, ∀ m ≥ M, 0 < m → ¬p ∣ m → ∀ N, ¬p ∣ N →
      ∀ {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
        [Algebra O E] [IsScalarTower O K E] (R : Subalgebra O E) (x y : R),
      x*y = algebraMap O R (algebraMap A O T) → x^m+y^(p^d*N) = algebraMap O R (algebraMap A O H) →
      Algebra.adjoin K ({(x : E),(y : E)} : Set E) = ⊤ →
      ∀ w : E, IsIntegral O w → algebraMap O E ((algebraMap A O π)^b) * w ∈ R := by
  let O := ↥(v.valuationSubringAtPrime K)
  let V := ↥(v.adicCompletionIntegers K)
  let F := v.adicCompletion K
  let := (completedPlaceInclusion (K := K) v).toAlgebra
  let : Module.FaithfullyFlat O V := faithfullyFlat_completedPlace v
  let : IsScalarTower O V F := .of_algebraMap_eq fun _ => rfl
  have hAV (a : A) : algebraMap O V (algebraMap A O a) = algebraMap A V a := rfl
  obtain ⟨b,M,hclear⟩ := exists_uniform_raw_place_conductor v hdim hg hs d T H π hπ hT hT0 hH he
  refine ⟨b,M,?_⟩
  intro m hm hm₀ hpm N hN E _ _ _ _ _ _ R x y hxy hsum hgen w hw
  let B := F ⊗[K] E
  let R' := V ⊗[O] R
  let : Algebra.Etale K E := ⟨Algebra.FormallyEtale.of_isSeparable K E,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let : Module.IsTorsionFree O E := Module.isTorsionFree_iff_algebraMap_injective.mpr <| by
    rw [IsScalarTower.algebraMap_eq O K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective O K)
  let j := rawGenericFibreMap (V := V) (K := K) (F := F) R
  let i : R →ₐ[O] R' := Algebra.TensorProduct.includeRight
  let q : E →ₐ[K] B := Algebra.TensorProduct.includeRight
  have hij (r : R) : j (i r) = q (r : E) := by
    change rawGenericFibreMap (K := K) (F := F) R ((1 : V) ⊗ₜ[O] r) = (1 : F) ⊗ₜ[K] (r : E)
    rw [rawGenericFibreMap_tmul,map_one]
  have hconst (a : A) : i (algebraMap O R (algebraMap A O a)) = algebraMap V R' (algebraMap A V a) := by
    rw [i.commutes,IsScalarTower.algebraMap_apply O V R',hAV]
  have hgen' : Algebra.adjoin F ({j (i x),j (i y)} : Set B) = ⊤ := by
    rw [hij,hij]
    change Algebra.adjoin F ({(1:F) ⊗ₜ[K] (x:E),(1:F) ⊗ₜ[K] (y:E)} : Set (F ⊗[K] E)) = ⊤
    simpa only [Set.image_insert_eq,Set.image_singleton] using
      Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := F) _ hgen
  have hc := hclear m hm hm₀ hpm N hN j (i x) (i y)
    (by rw [← map_mul,hxy,hconst]) (by rw [← map_pow,← map_pow,← map_add,hsum,hconst]) hgen'
    (q w) ((hw.map (q.restrictScalars O)).tower_top)
  have hconst' (a : O) : q (algebraMap O E a) = algebraMap V B (algebraMap O V a) := by
    rw [IsScalarTower.algebraMap_apply O K E,q.commutes,← IsScalarTower.algebraMap_apply O K B,
      IsScalarTower.algebraMap_apply O V B]
  apply mem_of_rawGenericFibreMap (K := K) (V := V) (F := F) (IsFractionRing.injective V F) R
  change q _ ∈ j.range
  rw [map_mul,hconst',map_pow,hAV]
  exact hc

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

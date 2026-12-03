import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverBranch
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IsLocalRing OrdinaryPresentation
open scoped IntermediateField

/-- Either signed coordinate generates the entire generic algebra, including
after the base field is completed and the generic algebra splits. -/
theorem cover_generators_surjective_aeval {F B : Type*} [Field F] [CommRing B] [Algebra F B]
    {T H : F} {x y : B} {m n : ℕ} (hT : T ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (hxy : x*y = algebraMap F B T) (hs : x^m+y^n = algebraMap F B H)
    (hgen : Algebra.adjoin F ({x,y} : Set B) = ⊤) :
    Function.Surjective (aeval x : F[X] →ₐ[F] B) ∧ Function.Surjective (aeval y : F[X] →ₐ[F] B) := by
  have generate (a b : B) (i j : ℕ) (hi : 0 < i) (hab : a*b = algebraMap F B T)
      (hr : a^i+b^j = algebraMap F B H) (hg : Algebra.adjoin F ({a,b} : Set B) = ⊤) :
      Function.Surjective (aeval b : F[X] →ₐ[F] B) := by
    have ham : a * algebraMap F B (T^(i-1)) = (algebraMap F B H - b^j)*b^(i-1) := by
      rw [map_pow, ← hab, mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hi, ← hr, add_sub_cancel_right]
    have hb : b ∈ (aeval b : F[X] →ₐ[F] B).range := ⟨X,aeval_X b⟩
    have ha : a ∈ (aeval b : F[X] →ₐ[F] B).range := by
      refine ⟨(C H-X^j)*X^(i-1)*C ((T^(i-1))⁻¹),?_⟩
      change aeval b ((C H-X^j)*X^(i-1)*C ((T^(i-1))⁻¹)) = a
      simp only [map_mul,map_pow,map_sub,aeval_X,aeval_C]
      rw [← ham,mul_assoc,← map_mul,mul_inv_cancel₀ (pow_ne_zero _ hT),map_one,mul_one]
    have hle : Algebra.adjoin F ({a,b} : Set B) ≤ (aeval b : F[X] →ₐ[F] B).range :=
      Algebra.adjoin_le (by simp only [Set.insert_subset_iff,Set.singleton_subset_iff]; exact ⟨ha,hb⟩)
    rw [hg] at hle
    exact fun z => hle (show z ∈ (⊤ : Subalgebra F B) from trivial)
  exact ⟨generate y x n m hn ((mul_comm ..).trans hxy) ((add_comm ..).trans hs)
    (by rwa [Set.pair_comm]), generate x y m n hm hxy hs hgen⟩

private theorem eval_mem_field_of_generator {F Ω B : Type*} [Field F] [Field Ω] [CommRing B]
    [Algebra F Ω] [Algebra F B] (φ : B →ₐ[F] Ω) (v : B)
    (hgen : Function.Surjective (aeval v : F[X] →ₐ[F] B)) (w : B) : φ w ∈ F⟮φ v⟯ := by
  obtain ⟨P,rfl⟩ := hgen w
  rw [← aeval_algHom_apply]
  have := (Algebra.adjoin_le (S := F⟮φ v⟯.toSubalgebra) (Set.singleton_subset_iff.mpr
    (IntermediateField.mem_adjoin_simple_self F (φ v))))
  exact this (aeval_mem_adjoin_singleton F (φ v))

section LocalProduct

variable {k V F Ω : Type*}
    [Field k] [IsAlgClosed k] [CommRing V] [IsDomain V] [IsIntegrallyClosed V] [IsLocalRing V]
    [Algebra k V] [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
    [Algebra V F] [IsFractionRing V F] [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
    [NormedAlgebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra V Ω] [IsScalarTower V F Ω]
    [Algebra k Ω] [IsScalarTower k V Ω]

omit [IsAlgClosed k] [IsUltrametricDist Ω] [IsAlgClosed Ω] in
private theorem distinct_full_coordinates {B : Type*} [CommRing B] [Algebra F B]
    (hred : ∀ t : V, residue V t = 0 ↔ ‖algebraMap V F t‖ < 1)
    (v : B) (hgen : Function.Surjective (aeval v : F[X] →ₐ[F] B))
    (φ ψ : B →ₐ[F] Ω) (hker : RingHom.ker φ.toRingHom ≠ RingHom.ker ψ.toRingHom)
    {a b : k} (ha : ‖φ v - algebraMap k Ω a‖ < 1) (hb : ‖ψ v - algebraMap k Ω b‖ < 1)
    {f : V[X]} (hf : f.Monic) (hr₁ : aeval (φ v) f = 0) (hr₂ : aeval (ψ v) f = 0)
    {q : ℕ} (hq : 0 < q)
    (hφ : q ≤ Module.finrank F F⟮φ v⟯) (hψ : q ≤ Module.finrank F F⟮ψ v⟯)
    (hmul : (f.map (residue V)).rootMultiplicity (residue V (algebraMap k V a)) ≤ q) :
    residue V (algebraMap k V a) ≠ residue V (algebraMap k V b) := by
  intro he
  have hab : a = b := ((residue V).comp (algebraMap k V)).injective he
  subst b
  refine hker (ker_eq_of_generator_minpoly_eq v hgen φ ψ ?_)
  refine minpoly_eq_of_same_full_branch hred hf (algebraMap k V a) ?_ ?_ hr₁ hr₂ hq ?_ ?_ hmul
  · simpa only [← IsScalarTower.algebraMap_apply k V Ω] using ha
  · simpa only [← IsScalarTower.algebraMap_apply k V Ω] using hb
  · simpa only [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (φ v))] using hφ
  · simpa only [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (ψ v))] using hψ

omit [IsAlgClosed k] [IsDomain V] [IsIntegrallyClosed V] in
private theorem cover_reduction_multiplicity {p : ℕ} [Fact p.Prime] [CharP (ResidueField V) p]
    {T H : V} (hT : residue V T = 0) (hH : residue V H = 1)
    (d m N : ℕ) (hm : 0 < m) (hN : ¬ p ∣ N) (a : k) (ha : a ≠ 0) :
    ((ratioEliminant T H 0 m (p^d*N)).map (residue V)).rootMultiplicity
      (residue V (algebraMap k V a)) ≤ p^d := by
  have he : (ratioEliminant T H 0 m (p^d*N)).map (residue V) = X^m*(X^(p^d*N)-1) := by
    simp [ratioEliminant, hH, hT, hm.ne',pow_add]
    ring
  rw [he]
  exact unit_sheet_rootMultiplicity_le d m N hN ((map_ne_zero ((residue V).comp (algebraMap k V))).mpr ha)

include k in
/-- The fixed power clears every integral element directly into the raw order
over the complete valuation ring, simultaneously across all geometric factors. -/
theorem exists_uniform_raw_complete_conductor {p : ℕ} [Fact p.Prime] [CharP F p] [CharP Ω p]
    [CharP (ResidueField V) p] (d : ℕ)
    (hval : ∀ t : F, t ∈ (algebraMap V F).range ↔ ‖t‖ ≤ 1)
    (hred : ∀ t : V, residue V t = 0 ↔ ‖algebraMap V F t‖ < 1)
    (T H π : V) (hπ : residue V π = 0) (hT : residue V T = 0) (hT0 : T ≠ 0) (hH : residue V H = 1)
    (hnp : algebraMap V F H ∉ HereditaryAtomicity.CharP.pthPowers F p) :
    ∃ b M : ℕ, ∀ m ≥ M, 0 < m → ¬p ∣ m → ∀ N, ¬p ∣ N →
      ∀ {R B : Type*} [CommRing R] [Algebra V R] [CommRing B] [Algebra V B] [Algebra F B]
        [IsScalarTower V F B] [Algebra.Etale F B] (j : R →ₐ[V] B) (x y : R),
      x*y = algebraMap V R T → x^m+y^(p^d*N) = algebraMap V R H →
      Algebra.adjoin F ({j x,j y} : Set B) = ⊤ →
      ∀ w : B, IsIntegral V w → algebraMap V B (π^b) * w ∈ j.toRingHom.range := by
  have hV (t : V) : ‖algebraMap V F t‖ ≤ 1 := (hval _).mp ⟨t,rfl⟩
  have hH₁ : ‖algebraMap V Ω H-1‖ < 1 := by
    have h := (hred (H-1)).mp (show residue V (H-1) = 0 by simp [hH])
    rw [IsScalarTower.algebraMap_apply V F Ω, ← map_one (algebraMap F Ω), ← map_sub, norm_algebraMap']
    simpa using h
  have hHnorm : ‖algebraMap V Ω H‖ = 1 := by
    have h := IsUltrametricDist.norm_eq_of_add_norm_lt_max
      (x := algebraMap V Ω H) (y := -(1:Ω)) (by
        simpa only [norm_neg,norm_one,← sub_eq_add_neg] using hH₁.trans_le (le_max_right _ _))
    simpa using h
  have hTo : ‖algebraMap V Ω T‖ < 1 := by
    rw [IsScalarTower.algebraMap_apply V F Ω,norm_algebraMap']
    exact (hred T).mp hT
  obtain ⟨b,M,hbranch⟩ := exists_uniform_geometric_branch_conductor (k := k) (Ω := Ω)
    d hred T H (algebraMap V F π) ((hred π).mp hπ) hT hH hnp
  refine ⟨b,M,?_⟩
  intro m hM hm hpm N hpN R B _ _ _ _ _ _ _ j x y hxy hs hgen w hw
  have hN : N ≠ 0 := by rintro rfl; exact hpN (dvd_zero _)
  have hQ : 0 < p^d := pow_pos (Fact.out : p.Prime).pos _
  have hn := Nat.mul_pos hQ (Nat.pos_of_ne_zero hN)
  have htgen : algebraMap V F T ≠ 0 := fun h => hT0 ((IsFractionRing.injective V F)
    (h.trans (map_zero (algebraMap V F)).symm))
  obtain ⟨hgenX,hgenY⟩ := cover_generators_surjective_aeval (B := B) (H := algebraMap V F H) htgen hm hn
    (by rw [← IsScalarTower.algebraMap_apply V F B T, ← j.commutes T, ← hxy, map_mul])
    (by rw [← IsScalarTower.algebraMap_apply V F B H, ← j.commutes H, ← hs, map_add, map_pow, map_pow]) hgen
  obtain ⟨ι,_,φ,hinj,hker⟩ := exists_separating_geometric_factors (F := F) (Ω := Ω) (B := B)
  let ψ (i : ι) := ((φ i).restrictScalars V).comp j
  have hxy' (i : ι) : ψ i x * ψ i y = algebraMap V Ω T := by
    rw [← map_mul,hxy,AlgHom.commutes]
  have hs' (i : ι) : (ψ i x)^m + (ψ i y)^(p^d*N) = algebraMap V Ω H := by
    rw [← map_pow,← map_pow,← map_add,hs,AlgHom.commutes]
  have hcases (i : ι) := complete_cover_unit_sheet_cases hV hTo hHnorm hm hn (hxy' i) (hs' i)
  have wild (i : ι) (hy : ‖ψ i y‖ = 1) :=
    hbranch m hM hm N hpN _ _ (hxy' i) (hs' i) hy
  have ylabel (i : ι) (hy : ‖ψ i y‖ = 1) := exists_unit_sheet_constant (k := k)
    d m N hm hN hTo hH₁ (hxy' i) hy (hs' i)
  have xlabel (i : ι) (hx : ‖ψ i x‖ = 1) := exists_unit_sheet_constant (k := k)
    (p := p) 0 (p^d*N) m hn hm.ne' hTo hH₁ ((mul_comm ..).trans (hxy' i)) hx
    (by simpa [add_comm] using hs' i)
  let fy := ratioEliminant T H 0 m (p^d*N)
  let fx := ratioEliminant T H 0 (p^d*N) m
  have fyM : fy.Monic := (isMonicOfDegree_ratioEliminant T H 0 (by simpa using hn)).monic
  have fxM : fx.Monic := (isMonicOfDegree_ratioEliminant T H 0 (by simpa using hm)).monic
  have fy0 : aeval y fy = 0 := aeval_ratioEliminant T H 0 hxy (by simpa using hs)
  have fx0 : aeval x fx = 0 := aeval_ratioEliminant T H 0 ((mul_comm ..).trans hxy) (by simpa [add_comm] using hs)
  have yi : IsIntegral V y := ⟨fy,fyM,fy0⟩
  have xi : IsIntegral V x := ⟨fx,fxM,fx0⟩
  have hsep : ∀ i l, i ≠ l → ∃ (v : R) (a b : V), IsIntegral V v ∧ residue V a ≠ residue V b ∧
      ‖ψ i v-algebraMap V Ω a‖ < 1 ∧ ‖ψ l v-algebraMap V Ω b‖ < 1 := by
    intro i l hil
    rcases hcases i with ⟨hix,hiy⟩ | ⟨hix,hiy⟩ <;>
      rcases hcases l with ⟨hlx,hly⟩ | ⟨hlx,hly⟩
    · obtain ⟨a,ha,hca⟩ := xlabel i hix
      obtain ⟨b,hb,hcb⟩ := xlabel l hlx
      have ha0 : a ≠ 0 := by rintro rfl; simp [hm.ne'] at ha
      refine ⟨x,algebraMap k V a,algebraMap k V b,xi,?_,?_,?_⟩
      · refine distinct_full_coordinates hred (j x) hgenX (φ i) (φ l) (hker.ne hil)
          hca hcb fxM ?_ ?_ (q := 1) (by decide) ?_ ?_ ?_
        · change aeval (ψ i x) fx = 0
          rw [aeval_algHom_apply,fx0,map_zero]
        · change aeval (ψ l x) fx = 0
          rw [aeval_algHom_apply,fx0,map_zero]
        · exact Nat.one_le_iff_ne_zero.mpr (by
            rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
            exact (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _)).ne')
        · exact Nat.one_le_iff_ne_zero.mpr (by
            rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
            exact (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _)).ne')
        · simpa [fx] using cover_reduction_multiplicity hT hH 0 (p^d*N) m hn hpm a ha0
      · simpa only [← IsScalarTower.algebraMap_apply k V Ω] using hca
      · simpa only [← IsScalarTower.algebraMap_apply k V Ω] using hcb
    · obtain ⟨a,ha,hca⟩ := xlabel i hix
      have ha0 : a ≠ 0 := by rintro rfl; simp [hm.ne'] at ha
      refine ⟨x,algebraMap k V a,0,xi,?_,?_,?_⟩
      · simpa only [map_zero,RingHom.comp_apply] using (map_ne_zero ((residue V).comp (algebraMap k V))).mpr ha0
      · simpa only [← IsScalarTower.algebraMap_apply k V Ω] using hca
      · simpa only [map_zero,sub_zero] using hlx
    · obtain ⟨b,hb,hcb⟩ := xlabel l hlx
      have hb0 : b ≠ 0 := by rintro rfl; simp [hm.ne'] at hb
      refine ⟨x,0,algebraMap k V b,xi,?_,?_,?_⟩
      · simpa only [map_zero,RingHom.comp_apply] using ((map_ne_zero ((residue V).comp (algebraMap k V))).mpr hb0).symm
      · simpa only [map_zero,sub_zero] using hix
      · simpa only [← IsScalarTower.algebraMap_apply k V Ω] using hcb
    · obtain ⟨a,ha,hca⟩ := ylabel i hiy
      obtain ⟨b,hb,hcb⟩ := ylabel l hly
      have ha0 : a ≠ 0 := by rintro rfl; simp [hN] at ha
      refine ⟨y,algebraMap k V a,algebraMap k V b,yi,?_,?_,?_⟩
      · refine distinct_full_coordinates hred (j y) hgenY (φ i) (φ l) (hker.ne hil)
          hca hcb fyM ?_ ?_ hQ (wild i hiy).1.ge (wild l hly).1.ge (cover_reduction_multiplicity hT hH d m N hm hpN a ha0)
        · change aeval (ψ i y) fy = 0
          rw [aeval_algHom_apply,fy0,map_zero]
        · change aeval (ψ l y) fy = 0
          rw [aeval_algHom_apply,fy0,map_zero]
      · simpa only [← IsScalarTower.algebraMap_apply k V Ω] using hca
      · simpa only [← IsScalarTower.algebraMap_apply k V Ω] using hcb
  have hπle : ‖algebraMap V Ω (π^b)‖ ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply V F Ω,norm_algebraMap']; exact hV _
  let target := algebraMap V B (π^b)*w
  have hv (i) : φ i target ∈ (ψ i).toRingHom.range := by
    change (φ i).restrictScalars V (algebraMap V B (π^b)*w) ∈ _
    rw [map_mul,AlgHom.commutes]
    have hiw := norm_le_one_of_integral_at_complete_place (Ω := Ω) hV (hw.map ((φ i).restrictScalars V))
    have hsub := eval_mem_field_of_generator (φ i) (j y) hgenY w
    rcases hcases i with ⟨hix,_⟩ | ⟨_,hiy⟩
    · obtain ⟨a,ha,hca⟩ := xlabel i hix
      obtain ⟨_,c,_,hc⟩ := base_coordinates_of_tame_sheet hred m (p^d*N) hn hpm T H
        (algebraMap k V a) hT hH (by
          exact (map_ne_zero ((residue V).comp (algebraMap k V))).mpr (by
            intro h; subst a; simp [hm.ne'] at ha))
        _ _ (by intro h; simp [h] at hix) (hxy' i) (hs' i)
        (by simpa only [← IsScalarTower.algebraMap_apply k V Ω] using hca)
      have hybot : F⟮ψ i y⟯ = ⊥ := bot_unique
        (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_bot.mpr ⟨c,hc⟩))
      change φ i w ∈ F⟮ψ i y⟯ at hsub
      have hwbase := IntermediateField.mem_bot.mp (hybot ▸ hsub)
      apply mem_branch_range_of_base_value (fun t => (hval t).mpr) (ψ i)
      · apply (algebraMap F Ω).range.mul_mem _ hwbase
        exact ⟨_,(IsScalarTower.algebraMap_apply V F Ω _).symm⟩
      · exact (norm_mul _ _).le.trans ((mul_le_of_le_one_left (norm_nonneg _) hπle).trans hiw)
    · have hh := (wild i hiy).2.2 ⟨φ i w,hsub⟩ hiw
      apply valuationOrder_le_branch_range (fun t => (hval t).mpr) (ψ i) y N
      simpa only [AlgHom.restrictScalars_apply,← map_pow,← IsScalarTower.algebraMap_apply V F Ω] using hh
  obtain ⟨r,hr⟩ := simultaneous_geometric_branch_values hred ψ hsep (fun i => φ i target) hv
  exact ⟨r,hinj (funext hr)⟩

end LocalProduct

open scoped TensorProduct

/-- Descent from a completed generic fibre avoids any explicit description
of the completed normalization. A flat ambient module embeds after passing
from the complete valuation ring to its fraction field, and faithful flatness
reflects membership in the original raw lattice. -/
theorem mem_of_complete_generic_fibre {A V F E : Type*} [CommRing A] [CommRing V] [CommRing F]
    [Algebra A V] [Algebra A F] [Algebra V F] [IsScalarTower A V F]
    [Module.FaithfullyFlat A V] [AddCommGroup E] [Module A E] [Module.Flat A E]
    (hV : Function.Injective (algebraMap V F)) (R : Submodule A E) (w : E)
    (h : ∃ r : V ⊗[A] R,
      ((IsScalarTower.toAlgHom A V F).toLinearMap.rTensor E) (R.subtype.baseChange V r) =
        (1 : F) ⊗ₜ[A] w) : w ∈ R := by
  let j := (IsScalarTower.toAlgHom A V F).toLinearMap.rTensor E
  have hj : Function.Injective j := Module.Flat.rTensor_preserves_injective_linearMap
    (M := E) (IsScalarTower.toAlgHom A V F).toLinearMap hV
  obtain ⟨r,hr⟩ := h
  have he : R.subtype.baseChange V r = (1:V) ⊗ₜ[A] w := hj (by
    simpa only [j,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,map_one] using hr)
  have hzero : (R.mkQ.baseChange V).comp (R.subtype.baseChange V) = 0 := by
    ext v
    simp [Submodule.mkQ_apply]
  have ht := congrArg (R.mkQ.baseChange V) he
  rw [← LinearMap.comp_apply,hzero,LinearMap.zero_apply,LinearMap.baseChange_tmul] at ht
  have ht' := ht.symm
  rw [Module.FaithfullyFlat.one_tmul_eq_zero_iff] at ht'
  exact (Submodule.Quotient.mk_eq_zero R).mp ht'

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

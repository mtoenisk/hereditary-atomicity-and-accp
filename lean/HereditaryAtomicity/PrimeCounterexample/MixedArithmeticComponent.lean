import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedOrdinary
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricImage
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointProtected
import HereditaryAtomicity.PrimeCounterexample.MixedIncidenceCharts

/-! # An unconditional finite arithmetic component for the protection schedule

First adjoin the selected finite extension of constants inside the common overfield. The
ordinary algebra is finite free over this domain. Lifting its generic point into the common
algebraically closed field supplies a dominating component and two nonzero coordinates.
-/

noncomputable section
open scoped Polynomial TensorProduct
namespace HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedStage

open Polynomial OrdinaryPresentation TwoEndpointProjection

variable {k Ω U : Type*} [Field k] [Field Ω] [Field U] [Algebra k Ω] [Algebra Ω U] [IsAlgClosed U]

set_option maxHeartbeats 2000000 in
/-- A finite extension of constants and the whole tagged polynomial determine a finite next
subring in the prescribed field without assuming geometric irreducibility or normality. -/
theorem exists_tagged_component_generated (K : IntermediateField k Ω) [FiniteDimensional k K]
    (A : Subring U) (hold : ∀ v : k, algebraMap Ω U (algebraMap k Ω v) ∈ A)
    (e w : A) (he : (e : U) ≠ 0) (slots : Finset ℕ) (tags : ℕ → A)
    (c₀ c₁ c₂ c₃ : K) {m n : ℕ} (hm : 0 < m) (hn : 6 < n) (hslot : ∀ j ∈ slots, j < n) :
    let G := oldTagged slots (fun j => (tags j : U))
      ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map ((algebraMap Ω U).comp K.val.toRingHom))
    ∃ B : Subring U, ∃ inc : A ≤ B, (Subring.inclusion inc).Finite ∧
      (∀ v : K, algebraMap Ω U (v : Ω) ∈ B) ∧ ∃ x y : B, (x : U) ≠ 0 ∧ (y : U) ≠ 0 ∧
      (x : U)*(y : U) = e ∧ (x : U)^m+(y : U)^n+G.eval (y : U) = w ∧
      B = Subring.closure (((A : Set U) ∪ Set.range ((algebraMap Ω U).comp K.val.toRingHom)) ∪
        ({(x : U),(y : U)} : Set U)) := by
  let i₀ := (algebraMap Ω U).comp (algebraMap k Ω)
  let i₁ := (algebraMap Ω U).comp K.val.toRingHom
  let : Algebra k U := i₀.toAlgebra
  let : Algebra A U := A.subtype.toAlgebra
  let : Algebra k A := (i₀.codRestrict A hold).toAlgebra
  let : IsScalarTower k A U := IsScalarTower.of_algebraMap_eq' rfl
  let qK : K →ₐ[k] U := ⟨i₁, fun _ => rfl⟩
  let T := A ⊗[k] K
  let ψ : T →ₐ[A] U := Algebra.TensorProduct.lift (Algebra.ofId A U) qK
    (fun _ _ => Commute.all _ _)
  let S := ψ.range
  have hψ (a : A) (v : K) : ψ (a ⊗ₜ[k] v) = (a : U) * i₁ v := rfl
  have hkS (v : K) : i₁ v ∈ S := ⟨1 ⊗ₜ[k] v, (hψ 1 v).trans (one_mul _)⟩
  let kS := i₁.codRestrict S.toSubring hkS
  let : Algebra K S := kS.toAlgebra
  let i := algebraMap A S
  let es := i e
  let ws := i w
  let F := oldTagged slots (fun j => i (tags j)) ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map kS)
  have hF : F.natDegree < n := by
    let cs : Fin 4 → K := ![c₀,c₁,c₂,c₃]
    have h := MixedIncidence.taggedTail_natDegree_lt (fun j : slots => i (tags j))
      (fun j : slots => (j : ℕ)) cs hn (fun j => hslot _ j.property)
    change (oldTagged slots (fun j => i (tags j))
      ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map (algebraMap K S))).natDegree < n
    rw [← taggedTail_eq_oldTagged (k := K) slots (fun j => i (tags j)) c₀ c₁ c₂ c₃]
    exact h
  let R := Ring es ws F m n
  have hes : es ≠ 0 := fun h => he (congrArg Subtype.val h)
  let b := signedBasis es ws F hes hm hF
  let : Nontrivial R := ⟨⟨b (.inl 0), 0, b.ne_zero _⟩⟩
  let : Module.Free S R := Module.Free.of_basis b
  let : Module.Finite S R := finite es ws F hm hF
  let : Module.Finite A S := Module.Finite.of_surjective ψ.rangeRestrict.toLinearMap ψ.rangeRestrict_surjective
  obtain ⟨g,hg⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral
    (algebraMap S R) (FaithfulSMul.algebraMap_injective S R) (algebraMap_isIntegral_iff.mpr inferInstance)
    S.val.toRingHom
  let B := g.range
  have hS (a : S) : (a : U) ∈ B := ⟨_, RingHom.congr_fun hg a⟩
  have inc : A ≤ B := fun a ha => hS (i ⟨a,ha⟩)
  let j := (algebraMap S R).comp i
  have hfin : j.Finite := (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite S R)).comp
    (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite A S))
  have hinc : (Subring.inclusion inc).Finite := by
    have eq : Subring.inclusion inc = g.rangeRestrict.comp j := by
      ext a
      exact (RingHom.congr_fun hg (i a)).symm
    rw [eq]
    exact (RingHom.Finite.of_surjective _ g.rangeRestrict_surjective).comp hfin
  let x := endpoint es ws F m n
  let y := ratio es ws F m n
  have hxy : g x * g y = (e : U) := by
    rw [← map_mul, mul_coordinates]
    exact RingHom.congr_fun hg es
  have hG : F.map S.val.toRingHom = oldTagged slots (fun j => (tags j : U))
      ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map i₁) := by
    simp only [F, oldTagged, Polynomial.map_add, Polynomial.map_X, Polynomial.map_pow,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
    rfl
  have hrel := congrArg g (coordinate_equation es ws F m n)
  simp only [map_add, map_pow, aeval_def, hom_eval₂] at hrel
  change _ + _ + F.eval₂ (g.comp (algebraMap S R)) _ = (g.comp (algebraMap S R)) ws at hrel
  rw [hg, ← eval_map, hG] at hrel
  let J := Subring.closure (((A : Set U) ∪ Set.range i₁) ∪ ({g x, g y} : Set U))
  have holdJ (a : A) : (a : U) ∈ J := Subring.subset_closure (Or.inl (Or.inl a.property))
  have hconstJ (v : K) : i₁ v ∈ J := Subring.subset_closure (Or.inl (Or.inr ⟨v,rfl⟩))
  have hTJ : ψ.toRingHom.range ≤ J :=
    MixedGeometricImage.tensor_range_le_subring ψ.toRingHom J
      (fun a v => (hψ a v).symm ▸ J.mul_mem (holdJ a) (hconstJ v))
  have hscalarJ (s : S) : (s : U) ∈ J := hTJ s.property
  have hgen : B = J := by
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      have hz : z ∈ Algebra.adjoin S ({x,y} : Set R) := by
        rw [show Algebra.adjoin S ({x,y} : Set R) = ⊤ from adjoin_coordinates ..]
        trivial
      apply Algebra.adjoin_induction (p := fun u _ => g u ∈ J) _ _ _ _ hz
      · rintro _ (rfl | h)
        · exact Subring.subset_closure (Or.inr (Set.mem_insert _ _))
        · obtain rfl := Set.mem_singleton_iff.mp h
          exact Subring.subset_closure (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · intro v
        change (g.comp (algebraMap S R)) v ∈ J
        rw [hg]
        exact hscalarJ v
      · intro a b _ _ ha hb
        rw [map_add]
        exact J.add_mem ha hb
      · intro a b _ _ ha hb
        rw [map_mul]
        exact J.mul_mem ha hb
    · apply Subring.closure_le.mpr
      rintro u ((hu | ⟨v,rfl⟩) | hpair)
      · exact inc hu
      · exact hS (kS v)
      · rcases hpair with rfl | h
        · exact ⟨x,rfl⟩
        · exact Set.mem_singleton_iff.mp h ▸ (show g y ∈ B from ⟨y,rfl⟩)
  exact ⟨B, inc, hinc, fun v => hS (kS v), g.rangeRestrict x, g.rangeRestrict y,
    left_ne_zero_of_mul (hxy.trans_ne he), right_ne_zero_of_mul (hxy.trans_ne he), hxy, hrel, hgen⟩

/-- Scheduler-facing form retaining the two nonzero endpoints and finite arithmetic inclusion. -/
theorem exists_tagged_component (K : IntermediateField k Ω) [FiniteDimensional k K]
    (A : Subring U) (hold : ∀ v : k, algebraMap Ω U (algebraMap k Ω v) ∈ A)
    (e w : A) (he : (e : U) ≠ 0) (slots : Finset ℕ) (tags : ℕ → A)
    (c₀ c₁ c₂ c₃ : K) {m n : ℕ} (hm : 0 < m) (hn : 6 < n) (hslot : ∀ j ∈ slots, j < n) :
    let G := oldTagged slots (fun j => (tags j : U))
      ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map ((algebraMap Ω U).comp K.val.toRingHom))
    ∃ B : Subring U, ∃ inc : A ≤ B, (Subring.inclusion inc).Finite ∧
      (∀ v : K, algebraMap Ω U (v : Ω) ∈ B) ∧ ∃ x y : B, (x : U) ≠ 0 ∧ (y : U) ≠ 0 ∧
      (x : U)*(y : U) = e ∧ (x : U)^m+(y : U)^n+G.eval (y : U) = w := by
  obtain ⟨B, inc, hfin, hK, x, y, hx, hy, hxy, hrel, -⟩ :=
    exists_tagged_component_generated K A hold e w he slots tags c₀ c₁ c₂ c₃ hm hn hslot
  exact ⟨B, inc, hfin, hK, x, y, hx, hy, hxy, hrel⟩

end HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedStage
